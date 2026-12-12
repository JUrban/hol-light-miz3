(* ========================================================================= *)
(* Godel's theorem in its true form.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Classes of formulas, via auxiliary "shared" inductive definition.         *)
(* ------------------------------------------------------------------------- *)

let sigmapi_RULES,sigmapi_INDUCT,sigmapi_CASES = new_inductive_definition
  `(!b n. sigmapi b n False) /\
   (!b n. sigmapi b n True) /\
   (!b n s t. sigmapi b n (s === t)) /\
   (!b n s t. sigmapi b n (s << t)) /\
   (!b n s t. sigmapi b n (s <<= t)) /\
   (!b n p. sigmapi (~b) n p ==> sigmapi b n (Not p)) /\
   (!b n p q. sigmapi b n p /\ sigmapi b n q ==> sigmapi b n (p && q)) /\
   (!b n p q. sigmapi b n p /\ sigmapi b n q ==> sigmapi b n (p || q)) /\
   (!b n p q. sigmapi (~b) n p /\ sigmapi b n q ==> sigmapi b n (p --> q)) /\
   (!b n p q. (!b. sigmapi b n p) /\ (!b. sigmapi b n q)
            ==> sigmapi b n (p <-> q)) /\
   (!n x p. sigmapi T n p /\ ~(n = 0) ==> sigmapi T n (??x p)) /\
   (!n x p. sigmapi F n p /\ ~(n = 0) ==> sigmapi F n (!!x p)) /\
   (!b n x p t. sigmapi b n p /\ ~(x IN FVT t)
            ==> sigmapi b n (??x (V x << t && p))) /\
   (!b n x p t. sigmapi b n p /\ ~(x IN FVT t)
            ==> sigmapi b n (??x (V x <<= t && p))) /\
   (!b n x p t. sigmapi b n p /\ ~(x IN FVT t)
            ==> sigmapi b n (!!x (V x << t --> p))) /\
   (!b n x p t. sigmapi b n p /\ ~(x IN FVT t)
            ==> sigmapi b n (!!x (V x <<= t --> p))) /\
   (!b c n p. sigmapi b n p ==> sigmapi c (n + 1) p)`;;

let SIGMA = new_definition `SIGMA = sigmapi T`;;
let PI = new_definition `PI = sigmapi F`;;
let DELTA = new_definition `DELTA n p <=> SIGMA n p /\ PI n p`;;

let SIGMAPI_PROP = Miz3_inline.prove
 (`(!n b. sigmapi b n False <=> T) /\
   (!n b. sigmapi b n True <=> T) /\
   (!n b s t. sigmapi b n (s === t) <=> T) /\
   (!n b s t. sigmapi b n (s << t) <=> T) /\
   (!n b s t. sigmapi b n (s <<= t) <=> T) /\
   (!n b p. sigmapi b n (Not p) <=> sigmapi (~b) n p) /\
   (!n b p q. sigmapi b n (p && q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p || q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p --> q) <=> sigmapi (~b) n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p <-> q) <=> (sigmapi b n p /\ sigmapi (~b) n p) /\
                                        (sigmapi b n q /\ sigmapi (~b) n q))`,
   ("@binding:Arithmetic/godel.ml:37:4:SIGMAPI_PROP:0", {miz|((((/\) :bool->bool->bool)
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      ((((=) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (False :form))) (T :bool)))))))
 ((((/\) :bool->bool->bool)
   (((!) :(num->bool)->bool)
    (\(n :num).
     (((!) :(bool->bool)->bool)
      (\(b :bool).
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (True :form))) (T :bool)))))))
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(term->bool)->bool)
         (\(s :term).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               ((((===) :term->term->form) (s :term)) (t :term))))
             (T :bool)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(term->bool)->bool)
          (\(s :term).
           (((!) :(term->bool)->bool)
            (\(t :term).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((((<<) :term->term->form) (s :term)) (t :term))))
              (T :bool)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(term->bool)->bool)
           (\(s :term).
            (((!) :(term->bool)->bool)
             (\(t :term).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))
               (T :bool)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(n :num).
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((Not :form->form) (p :form))))
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          (((!) :(bool->bool)->bool)
           (\(b :bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((=) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num))
                   ((((&&) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (p :form)))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (q :form)))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           (((!) :(bool->bool)->bool)
            (\(b :bool).
             (((!) :(form->bool)->bool)
              (\(p :form).
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((=) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num))
                    ((((||) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (p :form)))
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (q :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            (((!) :(bool->bool)->bool)
             (\(b :bool).
              (((!) :(form->bool)->bool)
               (\(p :form).
                (((!) :(form->bool)->bool)
                 (\(q :form).
                  ((((=) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num))
                     ((((-->) :form->form->form) (p :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool)
                        (((~) :bool->bool) (b :bool))) (n :num))
                      (p :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (q :form)))))))))))))
         (((!) :(num->bool)->bool)
          (\(n :num).
           (((!) :(bool->bool)->bool)
            (\(b :bool).
             (((!) :(form->bool)->bool)
              (\(p :form).
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((=) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num))
                    ((((<->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num)) (p :form)))
                     ((((sigmapi :bool->num->form->bool)
                        (((~) :bool->bool) (b :bool))) (n :num))
                      (p :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num)) (q :form)))
                    ((((sigmapi :bool->num->form->bool)
                       (((~) :bool->bool) (b :bool))) (n :num))
                     (q :form)))))))))))))))))))))) [1]
proof
  !(b:bool) (p:form).
      (sigmapi:bool->num->form->bool) (b:bool) 0
      ((Not:form->form) (p:form)) =
      (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p:form) [2]
  proof
    let b be bool;
    let p be form;
    ((sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p:form) \/
     (?(b:bool) (n:num).
          0 = (n:num) + 1 /\
          (sigmapi:bool->num->form->bool) (b:bool) (n:num)
          ((Not:form->form) (p:form)))) =
    (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p:form) [3]
      by REWRITE_TAC [ARITH_RULE (parse_term "~(0 = n + 1)")];
    ((?(p':form).
          (p:form) = (p':form) /\
          (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p':form)) \/
     (?(b:bool) (n:num).
          0 = (n:num) + 1 /\
          (sigmapi:bool->num->form->bool) (b:bool) (n:num)
          ((Not:form->form) (p:form)))) =
    (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p:form) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),3;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :form->form->bool) ((Not :form->form) (p :form)))
         (False :form)))
       ((((\/) :bool->bool->bool)
         ((((=) :form->form->bool) ((Not :form->form) (p :form)))
          (True :form)))
        ((((\/) :bool->bool->bool)
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((=) :form->form->bool) ((Not :form->form) (p :form)))
               ((((===) :term->term->form) (s :term)) (t :term))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((=) :form->form->bool) ((Not :form->form) (p :form)))
                ((((<<) :term->term->form) (s :term)) (t :term))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((Not :form->form) (p :form)))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((Not :form->form) (p :form)))
                  ((Not :form->form) (p' :form))))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p' :form))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((Not :form->form) (p :form)))
                     ((((&&) :form->form->form) (p' :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(form->bool)->bool)
                  (\(q :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((Not :form->form) (p :form)))
                      ((((||) :form->form->form) (p' :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((Not :form->form) (p :form)))
                       ((((-->) :form->form->form) (p' :form))
                        (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((Not :form->form) (p :form)))
                        ((((<->) :form->form->form) (p' :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(bool->bool)->bool)
                         (\(b :bool).
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))))
                       (((!) :(bool->bool)->bool)
                        (\(b :bool).
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool) (b :bool)) (T :bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((Not :form->form) (p :form)))
                          (((?? :num->form->form) (x :num)) (p' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (T :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) (_0 :num))))))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool) (b :bool))
                          (F :bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            ((Not :form->form) (p :form)))
                           (((!! :num->form->form) (x :num))
                            (p' :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (F :bool))
                             ((NUMERAL :num->num) (_0 :num)))
                            (p' :form)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num)))
                            ((NUMERAL :num->num) (_0 :num))))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((Not :form->form) (p :form)))
                             (((?? :num->form->form) (x :num))
                              ((((&&) :form->form->form)
                                ((((<<) :term->term->form)
                                  ((V :num->term) (x :num))) (t :term)))
                               (p' :form)))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool))
                               ((NUMERAL :num->num) (_0 :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (t :term)))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         (((?) :(term->bool)->bool)
                          (\(t :term).
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               ((Not :form->form) (p :form)))
                              (((?? :num->form->form) (x :num))
                               ((((&&) :form->form->form)
                                 ((((<<=) :term->term->form)
                                   ((V :num->term) (x :num)))
                                  (t :term))) (p' :form)))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool))
                                ((NUMERAL :num->num) (_0 :num)))
                               (p' :form)))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((Not :form->form) (p :form)))
                               (((!! :num->form->form) (x :num))
                                ((((-->) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((NUMERAL :num->num) (_0 :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((Not :form->form) (p :form)))
                                (((!! :num->form->form) (x :num))
                                 ((((-->) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((NUMERAL :num->num) (_0 :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      (((?) :(bool->bool)->bool)
                       (\(b :bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) (n :num))
                            ((Not :form->form) (p :form)))))))))))))))))))))))))
     ((((sigmapi :bool->num->form->bool) (((~) :bool->bool) (b :bool)))
       ((NUMERAL :num->num) (_0 :num))) (p :form))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),5;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        ((((=) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num)))
           ((((&&) :form->form->form) (p :form)) (q :form))))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((NUMERAL :num->num) (_0 :num))) (p :form)))
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))) [6]
  proof
    let p q be form;
    let b be bool;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num))) (p :form)))
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (q :form))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((&&) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [7]
      from REWRITE_TAC [ARITH_RULE (parse_term "~(0 = n + 1)")];
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(p' :form).
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form)) (p' :form)))
               ((((=) :form->form->bool) (q :form)) (q' :form))))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((NUMERAL :num->num) (_0 :num))) (p' :form)))
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((&&) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),7;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :form->form->bool)
          ((((&&) :form->form->form) (p :form)) (q :form)))
         (False :form)))
       ((((\/) :bool->bool->bool)
         ((((=) :form->form->bool)
           ((((&&) :form->form->form) (p :form)) (q :form)))
          (True :form)))
        ((((\/) :bool->bool->bool)
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((=) :form->form->bool)
                ((((&&) :form->form->form) (p :form)) (q :form)))
               ((((===) :term->term->form) (s :term)) (t :term))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((=) :form->form->bool)
                 ((((&&) :form->form->form) (p :form)) (q :form)))
                ((((<<) :term->term->form) (s :term)) (t :term))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((&&) :form->form->form) (p :form)) (q :form)))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((&&) :form->form->form) (p :form)) (q :form)))
                  ((Not :form->form) (p' :form))))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p' :form))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(form->bool)->bool)
                 (\(q' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((((&&) :form->form->form) (p :form)) (q :form)))
                     ((((&&) :form->form->form) (p' :form)) (q' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(form->bool)->bool)
                  (\(q' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((&&) :form->form->form) (p :form)) (q :form)))
                      ((((||) :form->form->form) (p' :form))
                       (q' :form))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (p :form))
                         (q :form)))
                       ((((-->) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (p :form))
                          (q :form)))
                        ((((<->) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(bool->bool)->bool)
                         (\(b :bool).
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))))
                       (((!) :(bool->bool)->bool)
                        (\(b :bool).
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool) (b :bool)) (T :bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((&&) :form->form->form) (p :form))
                            (q :form)))
                          (((?? :num->form->form) (x :num)) (p' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (T :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) (_0 :num))))))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool) (b :bool))
                          (F :bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            ((((&&) :form->form->form) (p :form))
                             (q :form)))
                           (((!! :num->form->form) (x :num))
                            (p' :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (F :bool))
                             ((NUMERAL :num->num) (_0 :num)))
                            (p' :form)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num)))
                            ((NUMERAL :num->num) (_0 :num))))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((&&) :form->form->form) (p :form))
                               (q :form)))
                             (((?? :num->form->form) (x :num))
                              ((((&&) :form->form->form)
                                ((((<<) :term->term->form)
                                  ((V :num->term) (x :num))) (t :term)))
                               (p' :form)))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool))
                               ((NUMERAL :num->num) (_0 :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (t :term)))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         (((?) :(term->bool)->bool)
                          (\(t :term).
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               ((((&&) :form->form->form) (p :form))
                                (q :form)))
                              (((?? :num->form->form) (x :num))
                               ((((&&) :form->form->form)
                                 ((((<<=) :term->term->form)
                                   ((V :num->term) (x :num)))
                                  (t :term))) (p' :form)))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool))
                                ((NUMERAL :num->num) (_0 :num)))
                               (p' :form)))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((&&) :form->form->form) (p :form))
                                 (q :form)))
                               (((!! :num->form->form) (x :num))
                                ((((-->) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((NUMERAL :num->num) (_0 :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((&&) :form->form->form) (p :form))
                                  (q :form)))
                                (((!! :num->form->form) (x :num))
                                 ((((-->) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((NUMERAL :num->num) (_0 :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      (((?) :(bool->bool)->bool)
                       (\(b :bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) (n :num))
                            ((((&&) :form->form->form) (p :form))
                             (q :form)))))))))))))))))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),9;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        ((((=) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num)))
           ((((||) :form->form->form) (p :form)) (q :form))))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((NUMERAL :num->num) (_0 :num))) (p :form)))
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))) [10]
  proof
    let p q be form;
    let b be bool;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num))) (p :form)))
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (q :form))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((||) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [11]
      from REWRITE_TAC [ARITH_RULE (parse_term "~(0 = n + 1)")];
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(p' :form).
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form)) (p' :form)))
               ((((=) :form->form->bool) (q :form)) (q' :form))))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((NUMERAL :num->num) (_0 :num))) (p' :form)))
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((||) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),11;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :form->form->bool)
          ((((||) :form->form->form) (p :form)) (q :form)))
         (False :form)))
       ((((\/) :bool->bool->bool)
         ((((=) :form->form->bool)
           ((((||) :form->form->form) (p :form)) (q :form)))
          (True :form)))
        ((((\/) :bool->bool->bool)
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((=) :form->form->bool)
                ((((||) :form->form->form) (p :form)) (q :form)))
               ((((===) :term->term->form) (s :term)) (t :term))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((=) :form->form->bool)
                 ((((||) :form->form->form) (p :form)) (q :form)))
                ((((<<) :term->term->form) (s :term)) (t :term))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((||) :form->form->form) (p :form)) (q :form)))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (p :form)) (q :form)))
                  ((Not :form->form) (p' :form))))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p' :form))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(form->bool)->bool)
                 (\(q' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((((||) :form->form->form) (p :form)) (q :form)))
                     ((((&&) :form->form->form) (p' :form)) (q' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(form->bool)->bool)
                  (\(q' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((||) :form->form->form) (p :form)) (q :form)))
                      ((((||) :form->form->form) (p' :form))
                       (q' :form))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (p :form))
                         (q :form)))
                       ((((-->) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (p :form))
                          (q :form)))
                        ((((<->) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(bool->bool)->bool)
                         (\(b :bool).
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))))
                       (((!) :(bool->bool)->bool)
                        (\(b :bool).
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool) (b :bool)) (T :bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((||) :form->form->form) (p :form))
                            (q :form)))
                          (((?? :num->form->form) (x :num)) (p' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (T :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) (_0 :num))))))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool) (b :bool))
                          (F :bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            ((((||) :form->form->form) (p :form))
                             (q :form)))
                           (((!! :num->form->form) (x :num))
                            (p' :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (F :bool))
                             ((NUMERAL :num->num) (_0 :num)))
                            (p' :form)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num)))
                            ((NUMERAL :num->num) (_0 :num))))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((||) :form->form->form) (p :form))
                               (q :form)))
                             (((?? :num->form->form) (x :num))
                              ((((&&) :form->form->form)
                                ((((<<) :term->term->form)
                                  ((V :num->term) (x :num))) (t :term)))
                               (p' :form)))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool))
                               ((NUMERAL :num->num) (_0 :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (t :term)))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         (((?) :(term->bool)->bool)
                          (\(t :term).
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               ((((||) :form->form->form) (p :form))
                                (q :form)))
                              (((?? :num->form->form) (x :num))
                               ((((&&) :form->form->form)
                                 ((((<<=) :term->term->form)
                                   ((V :num->term) (x :num)))
                                  (t :term))) (p' :form)))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool))
                                ((NUMERAL :num->num) (_0 :num)))
                               (p' :form)))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((||) :form->form->form) (p :form))
                                 (q :form)))
                               (((!! :num->form->form) (x :num))
                                ((((-->) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((NUMERAL :num->num) (_0 :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((||) :form->form->form) (p :form))
                                  (q :form)))
                                (((!! :num->form->form) (x :num))
                                 ((((-->) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((NUMERAL :num->num) (_0 :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      (((?) :(bool->bool)->bool)
                       (\(b :bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) (n :num))
                            ((((||) :form->form->form) (p :form))
                             (q :form)))))))))))))))))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),13;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        ((((=) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num)))
           ((((-->) :form->form->form) (p :form)) (q :form))))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool)
              (((~) :bool->bool) (b :bool)))
             ((NUMERAL :num->num) (_0 :num))) (p :form)))
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))) [14]
  proof
    let p q be form;
    let b be bool;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool)))
            ((NUMERAL :num->num) (_0 :num))) (p :form)))
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (q :form))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((-->) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [15]
      from REWRITE_TAC [ARITH_RULE (parse_term "~(0 = n + 1)")];
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(p' :form).
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form)) (p' :form)))
               ((((=) :form->form->bool) (q :form)) (q' :form))))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool)
                  (((~) :bool->bool) (b :bool)))
                 ((NUMERAL :num->num) (_0 :num))) (p' :form)))
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((-->) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),15;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :form->form->bool)
          ((((-->) :form->form->form) (p :form)) (q :form)))
         (False :form)))
       ((((\/) :bool->bool->bool)
         ((((=) :form->form->bool)
           ((((-->) :form->form->form) (p :form)) (q :form)))
          (True :form)))
        ((((\/) :bool->bool->bool)
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((=) :form->form->bool)
                ((((-->) :form->form->form) (p :form)) (q :form)))
               ((((===) :term->term->form) (s :term)) (t :term))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((=) :form->form->bool)
                 ((((-->) :form->form->form) (p :form)) (q :form)))
                ((((<<) :term->term->form) (s :term)) (t :term))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((-->) :form->form->form) (p :form)) (q :form)))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form) (p :form)) (q :form)))
                  ((Not :form->form) (p' :form))))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p' :form))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(form->bool)->bool)
                 (\(q' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((((-->) :form->form->form) (p :form)) (q :form)))
                     ((((&&) :form->form->form) (p' :form)) (q' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(form->bool)->bool)
                  (\(q' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((-->) :form->form->form) (p :form))
                        (q :form)))
                      ((((||) :form->form->form) (p' :form))
                       (q' :form))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (p :form))
                         (q :form)))
                       ((((-->) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (p :form))
                          (q :form)))
                        ((((<->) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(bool->bool)->bool)
                         (\(b :bool).
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))))
                       (((!) :(bool->bool)->bool)
                        (\(b :bool).
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool) (b :bool)) (T :bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((-->) :form->form->form) (p :form))
                            (q :form)))
                          (((?? :num->form->form) (x :num)) (p' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (T :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) (_0 :num))))))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool) (b :bool))
                          (F :bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            ((((-->) :form->form->form) (p :form))
                             (q :form)))
                           (((!! :num->form->form) (x :num))
                            (p' :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (F :bool))
                             ((NUMERAL :num->num) (_0 :num)))
                            (p' :form)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num)))
                            ((NUMERAL :num->num) (_0 :num))))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((-->) :form->form->form) (p :form))
                               (q :form)))
                             (((?? :num->form->form) (x :num))
                              ((((&&) :form->form->form)
                                ((((<<) :term->term->form)
                                  ((V :num->term) (x :num))) (t :term)))
                               (p' :form)))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool))
                               ((NUMERAL :num->num) (_0 :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (t :term)))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         (((?) :(term->bool)->bool)
                          (\(t :term).
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               ((((-->) :form->form->form) (p :form))
                                (q :form)))
                              (((?? :num->form->form) (x :num))
                               ((((&&) :form->form->form)
                                 ((((<<=) :term->term->form)
                                   ((V :num->term) (x :num)))
                                  (t :term))) (p' :form)))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool))
                                ((NUMERAL :num->num) (_0 :num)))
                               (p' :form)))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((-->) :form->form->form) (p :form))
                                 (q :form)))
                               (((!! :num->form->form) (x :num))
                                ((((-->) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((NUMERAL :num->num) (_0 :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((-->) :form->form->form) (p :form))
                                  (q :form)))
                                (((!! :num->form->form) (x :num))
                                 ((((-->) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((NUMERAL :num->num) (_0 :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      (((?) :(bool->bool)->bool)
                       (\(b :bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) (n :num))
                            ((((-->) :form->form->form) (p :form))
                             (q :form)))))))))))))))))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((sigmapi :bool->num->form->bool) (b :bool))
        ((NUMERAL :num->num) (_0 :num))) (q :form)))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),17;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        ((((=) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num)))
           ((((<->) :form->form->form) (p :form)) (q :form))))
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((NUMERAL :num->num) (_0 :num))) (p :form)))
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (b :bool)))
              ((NUMERAL :num->num) (_0 :num))) (p :form))))
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((NUMERAL :num->num) (_0 :num))) (q :form)))
           ((((sigmapi :bool->num->form->bool)
              (((~) :bool->bool) (b :bool)))
             ((NUMERAL :num->num) (_0 :num))) (q :form))))))))))) [18]
  proof
    let p q be form;
    let b be bool;
    ((sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form)) =
    ((sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (~(T:bool)) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (~(T:bool)) 0 (q:form)) [19]
      from ASM_REWRITE_TAC [ADD1];
    ((sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form)) =
    ((sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form)) [20]
      from REWRITE_TAC [CONJ_ACI];
    ((sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form)) =
    ((sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (~(F:bool)) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (~(F:bool)) 0 (q:form)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [ADD1]),20;
    ((sigmapi:bool->num->form->bool) (T:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (T:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (F:bool) 0 (q:form)) =
    ((sigmapi:bool->num->form->bool) (b:bool) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) 0 (q:form) /\
     (sigmapi:bool->num->form->bool) (~(b:bool)) 0 (q:form)) [22]
      by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),19,21;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (T :bool))
            ((NUMERAL :num->num) (_0 :num))) (p :form)))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (F :bool))
             ((NUMERAL :num->num) (_0 :num))) (p :form)))
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (T :bool))
              ((NUMERAL :num->num) (_0 :num))) (q :form)))
           ((((sigmapi :bool->num->form->bool) (F :bool))
             ((NUMERAL :num->num) (_0 :num))) (q :form))))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((<->) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((sigmapi :bool->num->form->bool) (b :bool))
         ((NUMERAL :num->num) (_0 :num))) (p :form)))
      ((((/\) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((NUMERAL :num->num) (_0 :num))) (p :form)))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (q :form)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((NUMERAL :num->num) (_0 :num))) (q :form)))))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(0 = n + 1)")]),22;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(p' :form).
          (((?) :(form->bool)->bool)
           (\(q' :form).
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form)) (p' :form)))
               ((((=) :form->form->bool) (q :form)) (q' :form))))
             ((((/\) :bool->bool->bool)
               (((!) :(bool->bool)->bool)
                (\(b :bool).
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((NUMERAL :num->num) (_0 :num))) (p' :form)))))
              (((!) :(bool->bool)->bool)
               (\(b :bool).
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))))
       (((?) :(bool->bool)->bool)
        (\(b :bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((<->) :form->form->form) (p :form)) (q :form))))))))))
     ((((/\) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((NUMERAL :num->num) (_0 :num))) (p :form))))
      ((((/\) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((NUMERAL :num->num) (_0 :num))) (q :form)))
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((NUMERAL :num->num) (_0 :num))) (q :form))))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),23;
    ((((=) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((((=) :form->form->bool)
          ((((<->) :form->form->form) (p :form)) (q :form)))
         (False :form)))
       ((((\/) :bool->bool->bool)
         ((((=) :form->form->bool)
           ((((<->) :form->form->form) (p :form)) (q :form)))
          (True :form)))
        ((((\/) :bool->bool->bool)
          (((?) :(term->bool)->bool)
           (\(s :term).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((=) :form->form->bool)
                ((((<->) :form->form->form) (p :form)) (q :form)))
               ((((===) :term->term->form) (s :term)) (t :term))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(term->bool)->bool)
            (\(s :term).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((=) :form->form->bool)
                 ((((<->) :form->form->form) (p :form)) (q :form)))
                ((((<<) :term->term->form) (s :term)) (t :term))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((<->) :form->form->form) (p :form)) (q :form)))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form) (p :form)) (q :form)))
                  ((Not :form->form) (p' :form))))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p' :form))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(form->bool)->bool)
                 (\(q' :form).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      ((((<->) :form->form->form) (p :form)) (q :form)))
                     ((((&&) :form->form->form) (p' :form)) (q' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(form->bool)->bool)
                  (\(q' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       ((((<->) :form->form->form) (p :form))
                        (q :form)))
                      ((((||) :form->form->form) (p' :form))
                       (q' :form))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (p :form))
                         (q :form)))
                       ((((-->) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((NUMERAL :num->num) (_0 :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (p :form))
                          (q :form)))
                        ((((<->) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(bool->bool)->bool)
                         (\(b :bool).
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))))
                       (((!) :(bool->bool)->bool)
                        (\(b :bool).
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           ((NUMERAL :num->num) (_0 :num))) (q' :form)))))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(x :num).
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :bool->bool->bool) (b :bool)) (T :bool)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((<->) :form->form->form) (p :form))
                            (q :form)))
                          (((?? :num->form->form) (x :num)) (p' :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (T :bool))
                            ((NUMERAL :num->num) (_0 :num)))
                           (p' :form)))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) (_0 :num))))))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(num->bool)->bool)
                    (\(x :num).
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :bool->bool->bool) (b :bool))
                          (F :bool)))
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            ((((<->) :form->form->form) (p :form))
                             (q :form)))
                           (((!! :num->form->form) (x :num))
                            (p' :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (F :bool))
                             ((NUMERAL :num->num) (_0 :num)))
                            (p' :form)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((NUMERAL :num->num) (_0 :num)))
                            ((NUMERAL :num->num) (_0 :num))))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        (((?) :(term->bool)->bool)
                         (\(t :term).
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((<->) :form->form->form) (p :form))
                               (q :form)))
                             (((?? :num->form->form) (x :num))
                              ((((&&) :form->form->form)
                                ((((<<) :term->term->form)
                                  ((V :num->term) (x :num))) (t :term)))
                               (p' :form)))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool))
                               ((NUMERAL :num->num) (_0 :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (t :term)))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         (((?) :(term->bool)->bool)
                          (\(t :term).
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               ((((<->) :form->form->form) (p :form))
                                (q :form)))
                              (((?? :num->form->form) (x :num))
                               ((((&&) :form->form->form)
                                 ((((<<=) :term->term->form)
                                   ((V :num->term) (x :num)))
                                  (t :term))) (p' :form)))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool))
                                ((NUMERAL :num->num) (_0 :num)))
                               (p' :form)))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((<->) :form->form->form) (p :form))
                                 (q :form)))
                               (((!! :num->form->form) (x :num))
                                ((((-->) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((NUMERAL :num->num) (_0 :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((<->) :form->form->form) (p :form))
                                  (q :form)))
                                (((!! :num->form->form) (x :num))
                                 ((((-->) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((NUMERAL :num->num) (_0 :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      (((?) :(bool->bool)->bool)
                       (\(b :bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((/\) :bool->bool->bool)
                            ((((=) :num->num->bool)
                              ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) (n :num))
                            ((((<->) :form->form->form) (p :form))
                             (q :form)))))))))))))))))))))))))
     ((((/\) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((NUMERAL :num->num) (_0 :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((NUMERAL :num->num) (_0 :num))) (p :form))))
      ((((/\) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((NUMERAL :num->num) (_0 :num))) (q :form)))
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((NUMERAL :num->num) (_0 :num))) (q :form))))) [25]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),25;
  ((((/\) :bool->bool->bool)
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((=) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((NUMERAL :num->num) (_0 :num)))
           ((Not :form->form) (p :form))))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((NUMERAL :num->num) (_0 :num))) (p :form))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(bool->bool)->bool)
      (\(b :bool).
       (((!) :(form->bool)->bool)
        (\(p :form).
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((=) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((NUMERAL :num->num) (_0 :num)))
              ((((&&) :form->form->form) (p :form)) (q :form))))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num))) (p :form)))
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num)))
               ((((||) :form->form->form) (p :form)) (q :form))))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((NUMERAL :num->num) (_0 :num))) (p :form)))
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((NUMERAL :num->num) (_0 :num)))
                ((((-->) :form->form->form) (p :form)) (q :form))))
              ((((/\) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p :form)))
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((NUMERAL :num->num) (_0 :num))) (q :form)))))))))))
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          (((!) :(form->bool)->bool)
           (\(q :form).
            ((((=) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((NUMERAL :num->num) (_0 :num)))
               ((((<->) :form->form->form) (p :form)) (q :form))))
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((NUMERAL :num->num) (_0 :num))) (p :form)))
                ((((sigmapi :bool->num->form->bool)
                   (((~) :bool->bool) (b :bool)))
                  ((NUMERAL :num->num) (_0 :num))) (p :form))))
              ((((/\) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((NUMERAL :num->num) (_0 :num))) (q :form)))
               ((((sigmapi :bool->num->form->bool)
                  (((~) :bool->bool) (b :bool)))
                 ((NUMERAL :num->num) (_0 :num))) (q :form))))))))))))))) [26]
    by MIZ3_HOL_BRANCHES [] 5 (REPEAT STRIP_TAC),2,6,10,14,18;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((=) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               ((Not :form->form) (p :form))))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num))
                  ((((&&) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (p :form)))
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num)) (q :form)))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(bool->bool)->bool)
           (\(b :bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((=) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num))
                   ((((||) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (p :form)))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (q :form)))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(bool->bool)->bool)
            (\(b :bool).
             (((!) :(form->bool)->bool)
              (\(p :form).
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((=) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num))
                    ((((-->) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool)
                       (((~) :bool->bool) (b :bool))) (n :num))
                     (p :form)))
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (q :form)))))))))))
          (((!) :(bool->bool)->bool)
           (\(b :bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((=) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num))
                   ((((<->) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num)) (p :form)))
                    ((((sigmapi :bool->num->form->bool)
                       (((~) :bool->bool) (b :bool))) (n :num))
                     (p :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (q :form)))
                   ((((sigmapi :bool->num->form->bool)
                      (((~) :bool->bool) (b :bool))) (n :num))
                    (q :form))))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(form->bool)->bool)
          (\(p :form).
           ((((=) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((SUC :num->num) (n :num)))
              ((Not :form->form) (p :form))))
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (b :bool)))
              ((SUC :num->num) (n :num))) (p :form))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num)))
                 ((((&&) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (p :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (q :form)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num)))
                  ((((||) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    ((SUC :num->num) (n :num))) (p :form)))
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (q :form)))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(bool->bool)->bool)
           (\(b :bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((=) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    ((SUC :num->num) (n :num)))
                   ((((-->) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool)
                      (((~) :bool->bool) (b :bool)))
                     ((SUC :num->num) (n :num))) (p :form)))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    ((SUC :num->num) (n :num))) (q :form)))))))))))
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num)))
                  ((((<->) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      ((SUC :num->num) (n :num))) (p :form)))
                   ((((sigmapi :bool->num->form->bool)
                      (((~) :bool->bool) (b :bool)))
                     ((SUC :num->num) (n :num))) (p :form))))
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     ((SUC :num->num) (n :num))) (q :form)))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (q :form)))))))))))))))))) [27]
  proof
    let n be num;
    assume ((((/\) :bool->bool->bool)
             (((!) :(bool->bool)->bool)
              (\(b :bool).
               (((!) :(form->bool)->bool)
                (\(p :form).
                 ((((=) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) ((Not :form->form) (p :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool))) (n :num))
                   (p :form))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(bool->bool)->bool)
               (\(b :bool).
                (((!) :(form->bool)->bool)
                 (\(p :form).
                  (((!) :(form->bool)->bool)
                   (\(q :form).
                    ((((=) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num))
                       ((((&&) :form->form->form) (p :form)) (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (p :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num)) (q :form)))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(bool->bool)->bool)
                (\(b :bool).
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num))
                        ((((||) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num)) (p :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (q :form)))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(bool->bool)->bool)
                 (\(b :bool).
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((((=) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num))
                         ((((-->) :form->form->form) (p :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool))) (n :num))
                          (p :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num)) (q :form)))))))))))
               (((!) :(bool->bool)->bool)
                (\(b :bool).
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((((=) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num))
                        ((((<->) :form->form->form) (p :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool)) (n :num)) (p :form)))
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool))) (n :num))
                          (p :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           (n :num)) (q :form)))
                        ((((sigmapi :bool->num->form->bool)
                           (((~) :bool->bool) (b :bool))) (n :num))
                         (q :form))))))))))))))) [28];
    !(b:bool) (p:form).
        (sigmapi:bool->num->form->bool) (b:bool)
        ((SUC:num->num) (n:num))
        ((Not:form->form) (p:form)) =
        (sigmapi:bool->num->form->bool) (~(b:bool))
        ((SUC:num->num) (n:num))
        (p:form) [29]
    proof
      let b be bool;
      let p be form;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (p:form) [30]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,30;
      ((sigmapi:bool->num->form->bool) (~(T:bool))
       ((SUC:num->num) (n:num))
       (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      (sigmapi:bool->num->form->bool) (~(T:bool))
      ((SUC:num->num) (n:num))
      (p:form) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,31;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form))
      ==> (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (p:form) [33]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,33;
      ((sigmapi:bool->num->form->bool) (~(F:bool))
       ((SUC:num->num) (n:num))
       (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      (sigmapi:bool->num->form->bool) (~(F:bool))
      ((SUC:num->num) (n:num))
      (p:form) [35]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,34;
      ((sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      (sigmapi:bool->num->form->bool) (~(b:bool))
      ((SUC:num->num) (n:num))
      (p:form) [36]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),28,32,35;
      ((sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num)
            ((Not:form->form) (p:form)))) =
      (sigmapi:bool->num->form->bool) (~(b:bool))
      ((SUC:num->num) (n:num))
      (p:form) [37]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),28,36;
      ((sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) \/
       (?(b:bool) (n':num).
            (SUC:num->num) (n:num) = (n':num) + 1 /\
            (sigmapi:bool->num->form->bool) (b:bool) (n':num)
            ((Not:form->form) (p:form)))) =
      (sigmapi:bool->num->form->bool) (~(b:bool))
      ((SUC:num->num) (n:num))
      (p:form) [38]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(SUC m = n + 1) <=> (n = m)"); UNWIND_THM2]),28,37;
      ((?(p':form).
            (p:form) = (p':form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool))
            ((SUC:num->num) (n:num))
            (p':form)) \/
       (?(b:bool) (n':num).
            (SUC:num->num) (n:num) = (n':num) + 1 /\
            (sigmapi:bool->num->form->bool) (b:bool) (n':num)
            ((Not:form->form) (p:form)))) =
      (sigmapi:bool->num->form->bool) (~(b:bool))
      ((SUC:num->num) (n:num))
      (p:form) [39]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),28,38;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((=) :form->form->bool) ((Not :form->form) (p :form)))
           (False :form)))
         ((((\/) :bool->bool->bool)
           ((((=) :form->form->bool) ((Not :form->form) (p :form)))
            (True :form)))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((Not :form->form) (p :form)))
                 ((((===) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((=) :form->form->bool)
                   ((Not :form->form) (p :form)))
                  ((((<<) :term->term->form) (s :term)) (t :term))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    ((Not :form->form) (p :form)))
                   ((((<<=) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((Not :form->form) (p :form)))
                    ((Not :form->form) (p' :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p' :form))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((Not :form->form) (p :form)))
                       ((((&&) :form->form->form) (p' :form))
                        (q :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((SUC :num->num) (n :num))) (q :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((Not :form->form) (p :form)))
                        ((((||) :form->form->form) (p' :form))
                         (q :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (p' :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (q :form)))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((Not :form->form) (p :form)))
                         ((((-->) :form->form->form) (p' :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool)))
                           ((SUC :num->num) (n :num))) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (q :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((Not :form->form) (p :form)))
                          ((((<->) :form->form->form) (p' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(bool->bool)->bool)
                           (\(b :bool).
                            ((((sigmapi :bool->num->form->bool)
                               (b :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))))
                         (((!) :(bool->bool)->bool)
                          (\(b :bool).
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) ((SUC :num->num) (n :num)))
                            (q :form)))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :bool->bool->bool) (b :bool))
                           (T :bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             ((Not :form->form) (p :form)))
                            (((?? :num->form->form) (x :num))
                             (p' :form))))
                          ((((/\) :bool->bool->bool)
                            ((((sigmapi :bool->num->form->bool)
                               (T :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((SUC :num->num) (n :num)))
                             ((NUMERAL :num->num) (_0 :num))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :bool->bool->bool) (b :bool))
                            (F :bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((Not :form->form) (p :form)))
                             (((!! :num->form->form) (x :num))
                              (p' :form))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (F :bool)) ((SUC :num->num) (n :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((SUC :num->num) (n :num)))
                              ((NUMERAL :num->num) (_0 :num))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((Not :form->form) (p :form)))
                               (((?? :num->form->form) (x :num))
                                ((((&&) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((SUC :num->num) (n :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((Not :form->form) (p :form)))
                                (((?? :num->form->form) (x :num))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((SUC :num->num) (n :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  ((Not :form->form) (p :form)))
                                 (((!! :num->form->form) (x :num))
                                  ((((-->) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool))
                                   ((SUC :num->num) (n :num)))
                                  (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   ((Not :form->form) (p :form)))
                                  (((!! :num->form->form) (x :num))
                                   ((((-->) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool))
                                    ((SUC :num->num) (n :num)))
                                   (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        (((?) :(bool->bool)->bool)
                         (\(b :bool).
                          (((?) :(num->bool)->bool)
                           (\(n' :num).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((SUC :num->num) (n :num)))
                               ((((+) :num->num->num) (n' :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n' :num))
                              ((Not :form->form) (p :form)))))))))))))))))))))))))
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
        (p :form))) [40]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),28,39;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),28,40;
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num)))
             ((((&&) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((SUC :num->num) (n :num))) (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (q :form)))))))))) [41]
    proof
      let p q be form;
      let b be bool;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))
      ==> (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (q:form) [42]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [43]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,42;
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [44]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,43;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (q:form) [45]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form)) [46]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,45;
      ((sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [47]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,46;
      ((sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [48]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),28,44,47;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            ((((&&) :form->form->form) (p :form)) (q :form)))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [49]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),28,48;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((&&) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [50]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(SUC m = n + 1) <=> (n = m)"); UNWIND_THM2]),28,49;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(p' :form).
            (((?) :(form->bool)->bool)
             (\(q' :form).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form)) (p' :form)))
                 ((((=) :form->form->bool) (q :form)) (q' :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (p' :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (q' :form)))))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((&&) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [51]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),28,50;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((=) :form->form->bool)
            ((((&&) :form->form->form) (p :form)) (q :form)))
           (False :form)))
         ((((\/) :bool->bool->bool)
           ((((=) :form->form->bool)
             ((((&&) :form->form->form) (p :form)) (q :form)))
            (True :form)))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((&&) :form->form->form) (p :form)) (q :form)))
                 ((((===) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((=) :form->form->bool)
                   ((((&&) :form->form->form) (p :form)) (q :form)))
                  ((((<<) :term->term->form) (s :term)) (t :term))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form) (p :form)) (q :form)))
                   ((((<<=) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((&&) :form->form->form) (p :form)) (q :form)))
                    ((Not :form->form) (p' :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p' :form))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((&&) :form->form->form) (p :form))
                         (q :form)))
                       ((((&&) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((SUC :num->num) (n :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form) (p :form))
                          (q :form)))
                        ((((||) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (p' :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (q' :form)))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((&&) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form) (p' :form))
                          (q' :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool)))
                           ((SUC :num->num) (n :num))) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (q' :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((&&) :form->form->form) (p :form))
                            (q :form)))
                          ((((<->) :form->form->form) (p' :form))
                           (q' :form))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(bool->bool)->bool)
                           (\(b :bool).
                            ((((sigmapi :bool->num->form->bool)
                               (b :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))))
                         (((!) :(bool->bool)->bool)
                          (\(b :bool).
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) ((SUC :num->num) (n :num)))
                            (q' :form)))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :bool->bool->bool) (b :bool))
                           (T :bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             ((((&&) :form->form->form) (p :form))
                              (q :form)))
                            (((?? :num->form->form) (x :num))
                             (p' :form))))
                          ((((/\) :bool->bool->bool)
                            ((((sigmapi :bool->num->form->bool)
                               (T :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((SUC :num->num) (n :num)))
                             ((NUMERAL :num->num) (_0 :num))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :bool->bool->bool) (b :bool))
                            (F :bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((&&) :form->form->form) (p :form))
                               (q :form)))
                             (((!! :num->form->form) (x :num))
                              (p' :form))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (F :bool)) ((SUC :num->num) (n :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((SUC :num->num) (n :num)))
                              ((NUMERAL :num->num) (_0 :num))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((&&) :form->form->form) (p :form))
                                 (q :form)))
                               (((?? :num->form->form) (x :num))
                                ((((&&) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((SUC :num->num) (n :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((&&) :form->form->form) (p :form))
                                  (q :form)))
                                (((?? :num->form->form) (x :num))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((SUC :num->num) (n :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  ((((&&) :form->form->form) (p :form))
                                   (q :form)))
                                 (((!! :num->form->form) (x :num))
                                  ((((-->) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool))
                                   ((SUC :num->num) (n :num)))
                                  (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   ((((&&) :form->form->form)
                                     (p :form)) (q :form)))
                                  (((!! :num->form->form) (x :num))
                                   ((((-->) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool))
                                    ((SUC :num->num) (n :num)))
                                   (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        (((?) :(bool->bool)->bool)
                         (\(b :bool).
                          (((?) :(num->bool)->bool)
                           (\(n' :num).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((SUC :num->num) (n :num)))
                               ((((+) :num->num->num) (n' :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n' :num))
                              ((((&&) :form->form->form) (p :form))
                               (q :form)))))))))))))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [52]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),28,51;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),28,52;
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num)))
             ((((||) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool))
               ((SUC :num->num) (n :num))) (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (q :form)))))))))) [53]
    proof
      let p q be form;
      let b be bool;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))
      ==> (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (q:form) [54]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [55]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,54;
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [56]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,55;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (q:form) [57]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form)) [58]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,57;
      ((sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [59]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,58;
      ((sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [60]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),28,56,59;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            ((((||) :form->form->form) (p :form)) (q :form)))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [61]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),28,60;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((||) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [62]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(SUC m = n + 1) <=> (n = m)"); UNWIND_THM2]),28,61;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(p' :form).
            (((?) :(form->bool)->bool)
             (\(q' :form).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form)) (p' :form)))
                 ((((=) :form->form->bool) (q :form)) (q' :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (p' :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (q' :form)))))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((||) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [63]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),28,62;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((=) :form->form->bool)
            ((((||) :form->form->form) (p :form)) (q :form)))
           (False :form)))
         ((((\/) :bool->bool->bool)
           ((((=) :form->form->bool)
             ((((||) :form->form->form) (p :form)) (q :form)))
            (True :form)))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((||) :form->form->form) (p :form)) (q :form)))
                 ((((===) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (p :form)) (q :form)))
                  ((((<<) :term->term->form) (s :term)) (t :term))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    ((((||) :form->form->form) (p :form)) (q :form)))
                   ((((<<=) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((||) :form->form->form) (p :form)) (q :form)))
                    ((Not :form->form) (p' :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p' :form))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((||) :form->form->form) (p :form))
                         (q :form)))
                       ((((&&) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((SUC :num->num) (n :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((||) :form->form->form) (p :form))
                          (q :form)))
                        ((((||) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (p' :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (q' :form)))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((||) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form) (p' :form))
                          (q' :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool)))
                           ((SUC :num->num) (n :num))) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (q' :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((||) :form->form->form) (p :form))
                            (q :form)))
                          ((((<->) :form->form->form) (p' :form))
                           (q' :form))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(bool->bool)->bool)
                           (\(b :bool).
                            ((((sigmapi :bool->num->form->bool)
                               (b :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))))
                         (((!) :(bool->bool)->bool)
                          (\(b :bool).
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) ((SUC :num->num) (n :num)))
                            (q' :form)))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :bool->bool->bool) (b :bool))
                           (T :bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             ((((||) :form->form->form) (p :form))
                              (q :form)))
                            (((?? :num->form->form) (x :num))
                             (p' :form))))
                          ((((/\) :bool->bool->bool)
                            ((((sigmapi :bool->num->form->bool)
                               (T :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((SUC :num->num) (n :num)))
                             ((NUMERAL :num->num) (_0 :num))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :bool->bool->bool) (b :bool))
                            (F :bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((||) :form->form->form) (p :form))
                               (q :form)))
                             (((!! :num->form->form) (x :num))
                              (p' :form))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (F :bool)) ((SUC :num->num) (n :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((SUC :num->num) (n :num)))
                              ((NUMERAL :num->num) (_0 :num))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((||) :form->form->form) (p :form))
                                 (q :form)))
                               (((?? :num->form->form) (x :num))
                                ((((&&) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((SUC :num->num) (n :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((||) :form->form->form) (p :form))
                                  (q :form)))
                                (((?? :num->form->form) (x :num))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((SUC :num->num) (n :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  ((((||) :form->form->form) (p :form))
                                   (q :form)))
                                 (((!! :num->form->form) (x :num))
                                  ((((-->) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool))
                                   ((SUC :num->num) (n :num)))
                                  (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   ((((||) :form->form->form)
                                     (p :form)) (q :form)))
                                  (((!! :num->form->form) (x :num))
                                   ((((-->) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool))
                                    ((SUC :num->num) (n :num)))
                                   (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        (((?) :(bool->bool)->bool)
                         (\(b :bool).
                          (((?) :(num->bool)->bool)
                           (\(n' :num).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((SUC :num->num) (n :num)))
                               ((((+) :num->num->num) (n' :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n' :num))
                              ((((||) :form->form->form) (p :form))
                               (q :form)))))))))))))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [64]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),28,63;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),28,64;
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num)))
             ((((-->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((SUC :num->num) (n :num))) (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num))) (q :form)))))))))) [65]
    proof
      let p q be form;
      let b be bool;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (q:form) [66]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [67]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,66;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [68]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ACI]),28,67;
      ((sigmapi:bool->num->form->bool) (~(T:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (~(T:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [69]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,68;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (q:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (p:form) [70]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form)) [71]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,70;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form)) [72]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ACI]),28,71;
      ((sigmapi:bool->num->form->bool) (~(F:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (~(F:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [73]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,72;
      ((sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form))) =
      ((sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form)) [74]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),28,69,73;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (b :bool)))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            ((((-->) :form->form->form) (p :form)) (q :form)))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [75]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),28,74;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (b :bool)))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((-->) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [76]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(SUC m = n + 1) <=> (n = m)"); UNWIND_THM2]),28,75;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(p' :form).
            (((?) :(form->bool)->bool)
             (\(q' :form).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form)) (p' :form)))
                 ((((=) :form->form->bool) (q :form)) (q' :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool)
                    (((~) :bool->bool) (b :bool)))
                   ((SUC :num->num) (n :num))) (p' :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (q' :form)))))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((-->) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [77]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),28,76;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((=) :form->form->bool)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           (False :form)))
         ((((\/) :bool->bool->bool)
           ((((=) :form->form->bool)
             ((((-->) :form->form->form) (p :form)) (q :form)))
            (True :form)))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((-->) :form->form->form) (p :form)) (q :form)))
                 ((((===) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form) (p :form)) (q :form)))
                  ((((<<) :term->term->form) (s :term)) (t :term))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    ((((-->) :form->form->form) (p :form)) (q :form)))
                   ((((<<=) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((-->) :form->form->form) (p :form)) (q :form)))
                    ((Not :form->form) (p' :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p' :form))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((-->) :form->form->form) (p :form))
                         (q :form)))
                       ((((&&) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((SUC :num->num) (n :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((-->) :form->form->form) (p :form))
                          (q :form)))
                        ((((||) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (p' :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (q' :form)))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((-->) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form) (p' :form))
                          (q' :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool)))
                           ((SUC :num->num) (n :num))) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (q' :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((-->) :form->form->form) (p :form))
                            (q :form)))
                          ((((<->) :form->form->form) (p' :form))
                           (q' :form))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(bool->bool)->bool)
                           (\(b :bool).
                            ((((sigmapi :bool->num->form->bool)
                               (b :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))))
                         (((!) :(bool->bool)->bool)
                          (\(b :bool).
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) ((SUC :num->num) (n :num)))
                            (q' :form)))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :bool->bool->bool) (b :bool))
                           (T :bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             ((((-->) :form->form->form) (p :form))
                              (q :form)))
                            (((?? :num->form->form) (x :num))
                             (p' :form))))
                          ((((/\) :bool->bool->bool)
                            ((((sigmapi :bool->num->form->bool)
                               (T :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((SUC :num->num) (n :num)))
                             ((NUMERAL :num->num) (_0 :num))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :bool->bool->bool) (b :bool))
                            (F :bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((-->) :form->form->form) (p :form))
                               (q :form)))
                             (((!! :num->form->form) (x :num))
                              (p' :form))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (F :bool)) ((SUC :num->num) (n :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((SUC :num->num) (n :num)))
                              ((NUMERAL :num->num) (_0 :num))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((-->) :form->form->form) (p :form))
                                 (q :form)))
                               (((?? :num->form->form) (x :num))
                                ((((&&) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((SUC :num->num) (n :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((-->) :form->form->form) (p :form))
                                  (q :form)))
                                (((?? :num->form->form) (x :num))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((SUC :num->num) (n :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  ((((-->) :form->form->form)
                                    (p :form)) (q :form)))
                                 (((!! :num->form->form) (x :num))
                                  ((((-->) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool))
                                   ((SUC :num->num) (n :num)))
                                  (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   ((((-->) :form->form->form)
                                     (p :form)) (q :form)))
                                  (((!! :num->form->form) (x :num))
                                   ((((-->) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool))
                                    ((SUC :num->num) (n :num)))
                                   (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        (((?) :(bool->bool)->bool)
                         (\(b :bool).
                          (((?) :(num->bool)->bool)
                           (\(n' :num).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((SUC :num->num) (n :num)))
                               ((((+) :num->num->num) (n' :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n' :num))
                              ((((-->) :form->form->form) (p :form))
                               (q :form)))))))))))))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (p :form)))
        ((((sigmapi :bool->num->form->bool) (b :bool))
          ((SUC :num->num) (n :num))) (q :form)))) [78]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),28,77;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),28,78;
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num)))
             ((((<->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((SUC :num->num) (n :num))) (p :form)))
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool)))
                ((SUC :num->num) (n :num))) (p :form))))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool))
                ((SUC :num->num) (n :num))) (q :form)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((SUC :num->num) (n :num))) (q :form))))))))))) [79]
    proof
      let p q be form;
      let b be bool;
      (?(b:bool).
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) /\
           (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (q:form))
      ==> (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1)
          (q:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (p:form) /\
          (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1)
          (q:form) [80]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [sigmapi_RULES]),28;
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (p:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [81]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b <=> a) <=> (b ==> a)")]),28,80;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
             (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
             (p:form)) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form)) [82]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ACI]),28,81;
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
             (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
             (p:form)) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (~(T:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (~(T:bool))
       ((SUC:num->num) (n:num))
       (q:form)) [83]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,82;
      ((sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) \/
       (?(b:bool).
            ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
             (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
             (p:form)) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool) ((n:num) + 1) (q:form) /\
       (sigmapi:bool->num->form->bool) (T:bool) ((n:num) + 1) (q:form)) [84]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CONJ_ACI]),28,81;
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
             (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
             (p:form)) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (~(F:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (~(F:bool))
       ((SUC:num->num) (n:num))
       (q:form)) [85]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ADD1]),28,84;
      ((sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (T:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (F:bool)
       ((SUC:num->num) (n:num))
       (q:form) \/
       (?(b:bool).
            ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
             (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
             (p:form)) /\
            (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
            (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num)
            (q:form))) =
      ((sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (p:form) /\
       (sigmapi:bool->num->form->bool) (b:bool)
       ((SUC:num->num) (n:num))
       (q:form) /\
       (sigmapi:bool->num->form->bool) (~(b:bool))
       ((SUC:num->num) (n:num))
       (q:form)) [86]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),28,83,85;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (T :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (F :bool))
               ((SUC :num->num) (n :num))) (p :form)))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (T :bool))
                ((SUC :num->num) (n :num))) (q :form)))
             ((((sigmapi :bool->num->form->bool) (F :bool))
               ((SUC :num->num) (n :num))) (q :form))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            ((((<->) :form->form->form) (p :form)) (q :form)))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form)))
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (q :form)))))) [87]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),28,86;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (T :bool))
              ((SUC :num->num) (n :num))) (p :form)))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (F :bool))
               ((SUC :num->num) (n :num))) (p :form)))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (T :bool))
                ((SUC :num->num) (n :num))) (q :form)))
             ((((sigmapi :bool->num->form->bool) (F :bool))
               ((SUC :num->num) (n :num))) (q :form))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((<->) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool))
           ((SUC :num->num) (n :num))) (p :form)))
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (q :form)))
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (q :form)))))) [88]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(SUC m = n + 1) <=> (n = m)"); UNWIND_THM2]),28,87;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(p' :form).
            (((?) :(form->bool)->bool)
             (\(q' :form).
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form)) (p' :form)))
                 ((((=) :form->form->bool) (q :form)) (q' :form))))
               ((((/\) :bool->bool->bool)
                 (((!) :(bool->bool)->bool)
                  (\(b :bool).
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     ((SUC :num->num) (n :num))) (p' :form)))))
                (((!) :(bool->bool)->bool)
                 (\(b :bool).
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    ((SUC :num->num) (n :num))) (q' :form)))))))))))
         (((?) :(bool->bool)->bool)
          (\(b :bool).
           (((?) :(num->bool)->bool)
            (\(n' :num).
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool) ((SUC :num->num) (n :num)))
                ((((+) :num->num->num) (n' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n' :num))
               ((((<->) :form->form->form) (p :form)) (q :form))))))))))
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (p :form)))
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (p :form))))
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((SUC :num->num) (n :num))) (q :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (q :form))))) [89]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1; FORALL_BOOL_THM]),28,88;
      ((((=) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((=) :form->form->bool)
            ((((<->) :form->form->form) (p :form)) (q :form)))
           (False :form)))
         ((((\/) :bool->bool->bool)
           ((((=) :form->form->bool)
             ((((<->) :form->form->form) (p :form)) (q :form)))
            (True :form)))
          ((((\/) :bool->bool->bool)
            (((?) :(term->bool)->bool)
             (\(s :term).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((=) :form->form->bool)
                  ((((<->) :form->form->form) (p :form)) (q :form)))
                 ((((===) :term->term->form) (s :term)) (t :term))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(term->bool)->bool)
              (\(s :term).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form) (p :form)) (q :form)))
                  ((((<<) :term->term->form) (s :term)) (t :term))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    ((((<->) :form->form->form) (p :form)) (q :form)))
                   ((((<<=) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((<->) :form->form->form) (p :form)) (q :form)))
                    ((Not :form->form) (p' :form))))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p' :form))))))
              ((((\/) :bool->bool->bool)
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(form->bool)->bool)
                   (\(q' :form).
                    ((((/\) :bool->bool->bool)
                      ((((=) :form->form->bool)
                        ((((<->) :form->form->form) (p :form))
                         (q :form)))
                       ((((&&) :form->form->form) (p' :form))
                        (q' :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (p' :form)))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        ((SUC :num->num) (n :num))) (q' :form)))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   (((?) :(form->bool)->bool)
                    (\(q' :form).
                     ((((/\) :bool->bool->bool)
                       ((((=) :form->form->bool)
                         ((((<->) :form->form->form) (p :form))
                          (q :form)))
                        ((((||) :form->form->form) (p' :form))
                         (q' :form))))
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (p' :form)))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         ((SUC :num->num) (n :num))) (q' :form)))))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q' :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          ((((<->) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form) (p' :form))
                          (q' :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool)
                            (((~) :bool->bool) (b :bool)))
                           ((SUC :num->num) (n :num))) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          ((SUC :num->num) (n :num))) (q' :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q' :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           ((((<->) :form->form->form) (p :form))
                            (q :form)))
                          ((((<->) :form->form->form) (p' :form))
                           (q' :form))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(bool->bool)->bool)
                           (\(b :bool).
                            ((((sigmapi :bool->num->form->bool)
                               (b :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))))
                         (((!) :(bool->bool)->bool)
                          (\(b :bool).
                           ((((sigmapi :bool->num->form->bool)
                              (b :bool)) ((SUC :num->num) (n :num)))
                            (q' :form)))))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(num->bool)->bool)
                     (\(x :num).
                      (((?) :(form->bool)->bool)
                       (\(p' :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :bool->bool->bool) (b :bool))
                           (T :bool)))
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             ((((<->) :form->form->form) (p :form))
                              (q :form)))
                            (((?? :num->form->form) (x :num))
                             (p' :form))))
                          ((((/\) :bool->bool->bool)
                            ((((sigmapi :bool->num->form->bool)
                               (T :bool)) ((SUC :num->num) (n :num)))
                             (p' :form)))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((SUC :num->num) (n :num)))
                             ((NUMERAL :num->num) (_0 :num))))))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(num->bool)->bool)
                      (\(x :num).
                       (((?) :(form->bool)->bool)
                        (\(p' :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :bool->bool->bool) (b :bool))
                            (F :bool)))
                          ((((/\) :bool->bool->bool)
                            ((((=) :form->form->bool)
                              ((((<->) :form->form->form) (p :form))
                               (q :form)))
                             (((!! :num->form->form) (x :num))
                              (p' :form))))
                           ((((/\) :bool->bool->bool)
                             ((((sigmapi :bool->num->form->bool)
                                (F :bool)) ((SUC :num->num) (n :num)))
                              (p' :form)))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((SUC :num->num) (n :num)))
                              ((NUMERAL :num->num) (_0 :num))))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                ((((<->) :form->form->form) (p :form))
                                 (q :form)))
                               (((?? :num->form->form) (x :num))
                                ((((&&) :form->form->form)
                                  ((((<<) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (p' :form)))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool))
                                 ((SUC :num->num) (n :num)))
                                (p' :form)))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((=) :form->form->bool)
                                 ((((<->) :form->form->form) (p :form))
                                  (q :form)))
                                (((?? :num->form->form) (x :num))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (p' :form)))))
                              ((((/\) :bool->bool->bool)
                                ((((sigmapi :bool->num->form->bool)
                                   (b :bool))
                                  ((SUC :num->num) (n :num)))
                                 (p' :form)))
                               (((~) :bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (t :term)))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  ((((<->) :form->form->form)
                                    (p :form)) (q :form)))
                                 (((!! :num->form->form) (x :num))
                                  ((((-->) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool))
                                   ((SUC :num->num) (n :num)))
                                  (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   ((((<->) :form->form->form)
                                     (p :form)) (q :form)))
                                  (((!! :num->form->form) (x :num))
                                   ((((-->) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool))
                                    ((SUC :num->num) (n :num)))
                                   (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        (((?) :(bool->bool)->bool)
                         (\(b :bool).
                          (((?) :(num->bool)->bool)
                           (\(n' :num).
                            ((((/\) :bool->bool->bool)
                              ((((=) :num->num->bool)
                                ((SUC :num->num) (n :num)))
                               ((((+) :num->num->num) (n' :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n' :num))
                              ((((<->) :form->form->form) (p :form))
                               (q :form)))))))))))))))))))))))))
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool))
             ((SUC :num->num) (n :num))) (p :form)))
          ((((sigmapi :bool->num->form->bool)
             (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
           (p :form))))
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (b :bool))
            ((SUC :num->num) (n :num))) (q :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool))) ((SUC :num->num) (n :num)))
          (q :form))))) [90]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),28,89;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),28,90;
    ((((/\) :bool->bool->bool)
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool))
              ((SUC :num->num) (n :num)))
             ((Not :form->form) (p :form))))
           ((((sigmapi :bool->num->form->bool)
              (((~) :bool->bool) (b :bool)))
             ((SUC :num->num) (n :num))) (p :form))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((SUC :num->num) (n :num)))
                ((((&&) :form->form->form) (p :form)) (q :form))))
              ((((/\) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (p :form)))
               ((((sigmapi :bool->num->form->bool) (b :bool))
                 ((SUC :num->num) (n :num))) (q :form)))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num)))
                 ((((||) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (p :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num))) (q :form)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num)))
                  ((((-->) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p :form)))
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   ((SUC :num->num) (n :num))) (q :form)))))))))))
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  ((SUC :num->num) (n :num)))
                 ((((<->) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     ((SUC :num->num) (n :num))) (p :form)))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool)))
                    ((SUC :num->num) (n :num))) (p :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    ((SUC :num->num) (n :num))) (q :form)))
                 ((((sigmapi :bool->num->form->bool)
                    (((~) :bool->bool) (b :bool)))
                   ((SUC :num->num) (n :num))) (q :form))))))))))))))) [91]
      by MIZ3_HOL_BRANCHES [""] 5 (REPEAT STRIP_TAC),28,29,41,53,65,79;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_SUC; SUC_SUB1]),28,91;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((/\) :bool->bool->bool)
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((Not :form->form) (p :form))))
           ((((sigmapi :bool->num->form->bool)
              (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((((&&) :form->form->form) (p :form)) (q :form))))
              ((((/\) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num)) (p :form)))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (q :form)))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((||) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num)) (p :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num)) (q :form)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num))
                  ((((-->) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool))) (n :num))
                   (p :form)))
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num)) (q :form)))))))))))
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((<->) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (p :form)))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool))) (n :num))
                   (p :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (q :form)))
                 ((((sigmapi :bool->num->form->bool)
                    (((~) :bool->bool) (b :bool))) (n :num)) (q :form))))))))))))))))) [92]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),26,27;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((Not :form->form) (p :form))))
           ((((sigmapi :bool->num->form->bool)
              (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((((&&) :form->form->form) (p :form)) (q :form))))
              ((((/\) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num)) (p :form)))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (q :form)))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((||) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num)) (p :form)))
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num)) (q :form)))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(n :num).
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             (((!) :(form->bool)->bool)
              (\(q :form).
               ((((=) :bool->bool->bool)
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num))
                  ((((-->) :form->form->form) (p :form)) (q :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool))) (n :num))
                   (p :form)))
                 ((((sigmapi :bool->num->form->bool) (b :bool))
                   (n :num)) (q :form)))))))))))))
      (((!) :(num->bool)->bool)
       (\(n :num).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(form->bool)->bool)
           (\(p :form).
            (((!) :(form->bool)->bool)
             (\(q :form).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((<->) :form->form->form) (p :form)) (q :form))))
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (p :form)))
                  ((((sigmapi :bool->num->form->bool)
                     (((~) :bool->bool) (b :bool))) (n :num))
                   (p :form))))
                ((((/\) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (q :form)))
                 ((((sigmapi :bool->num->form->bool)
                    (((~) :bool->bool) (b :bool))) (n :num)) (q :form))))))))))))))))) [93]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC DEPTH_CONV [AND_FORALL_THM]),92;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sigmapi_RULES]),93;
|miz}));;

let SIGMAPI_MONO_LEMMA = Miz3_inline.prove
 (`(!b n p. sigmapi b n p ==> sigmapi b (n + 1) p) /\
   (!b n p. ~(n = 0) /\ sigmapi b (n - 1) p ==> sigmapi b n p) /\
   (!b n p. ~(n = 0) /\ sigmapi (~b) (n - 1) p ==> sigmapi b n p)`,
  ("@binding:Arithmetic/godel.ml:64:4:SIGMAPI_MONO_LEMMA:0", {miz|(!(b:bool) (n:num) (p:form).
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)
     ==> (sigmapi:bool->num->form->bool) (b:bool) ((n:num) + 1)
         (p:form)) /\
(!(b:bool) (n:num) (p:form).
     ~((n:num) = 0) /\
     (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1) (p:form)
     ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)) /\
(!(b:bool) (n:num) (p:form).
     ~((n:num) = 0) /\
     (sigmapi:bool->num->form->bool) (~(b:bool)) ((n:num) - 1) (p:form)
     ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)) [1]
proof
  !(b:bool) (n:num) (p:form).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)
      ==> (sigmapi:bool->num->form->bool) (b:bool) ((n:num) + 1)
          (p:form) [2]
  proof
    let b be bool;
    let n be num;
    let p be form;
    assume (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [3];
    (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)
    ==> (sigmapi:bool->num->form->bool) (b:bool) ((n:num) + 1) (p:form) [4]
      from ASM_MESON_TAC [sigmapi_RULES];
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
  !(b:bool) (n:num) (p:form).
      (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1) (p:form)
      ==> ~((n:num) = 0)
      ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [5]
  proof
    let b be bool;
    let n be num;
    let p be form;
    assume (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1)
           (p:form) [6];
    assume ~((n:num) = 0) [7];
    (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1) (p:form)
    ==> (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1 + 1)
        (p:form) [8] from ASM_MESON_TAC [sigmapi_RULES];
    (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1 + 1) (p:form) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> (n = (n - 1) + 1)"))))),7,6,9;
  !(b:bool) (n:num) (p:form).
      (sigmapi:bool->num->form->bool) (~(b:bool)) ((n:num) - 1)
      (p:form)
      ==> ~((n:num) = 0)
      ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [10]
  proof
    let b be bool;
    let n be num;
    let p be form;
    assume (sigmapi:bool->num->form->bool) (~(b:bool)) ((n:num) - 1)
           (p:form) [11];
    assume ~((n:num) = 0) [12];
    (sigmapi:bool->num->form->bool) (~(b:bool)) ((n:num) - 1) (p:form)
    ==> (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1 + 1)
        (p:form) [13] from ASM_MESON_TAC [sigmapi_RULES];
    (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1 + 1) (p:form) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),11,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> (n = (n - 1) + 1)"))))),12,11,14;
  (!(b:bool) (n:num) (p:form).
       ~((n:num) = 0) /\
       (sigmapi:bool->num->form->bool) (b:bool) ((n:num) - 1) (p:form)
       ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)) /\
  (!(b:bool) (n:num) (p:form).
       ~((n:num) = 0) /\
       (sigmapi:bool->num->form->bool) (~(b:bool)) ((n:num) - 1)
       (p:form)
       ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form)) [15]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),5,10;
qed by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,15;
|miz}));;

let SIGMAPI_REV_EXISTS = Miz3_inline.prove
 (`!n b x p. sigmapi b n (??x p) ==> sigmapi b n p`,
  ("@binding:Arithmetic/godel.ml:75:4:SIGMAPI_REV_EXISTS:0", {miz|!(n:num) (b:bool) (x:num) (p:form).
    (sigmapi:bool->num->form->bool) (b:bool) (n:num)
    ((?? :num->form->form) (x:num) (p:form))
    ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(b:bool) (x:num) (p:form).
                    (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                    ((?? :num->form->form) (x:num) (p:form))
                    ==> (sigmapi:bool->num->form->bool) (b:bool)
                        (m:num)
                        (p:form)))
      ==> (!(b:bool) (x:num) (p:form).
               (sigmapi:bool->num->form->bool) (b:bool) (n:num)
               ((?? :num->form->form) (x:num) (p:form))
               ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                   (p:form)) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(b:bool) (x:num) (p:form).
                  (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                  ((?? :num->form->form) (x:num) (p:form))
                  ==> (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                      (p:form)))
    ==> (!(b:bool) (x:num) (p:form).
             (sigmapi:bool->num->form->bool) (b:bool) (n:num)
             ((?? :num->form->form) (x:num) (p:form))
             ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p:form)) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(b:bool) (x:num) (p:form).
                          (sigmapi:bool->num->form->bool) (b:bool)
                          (m:num)
                          ((?? :num->form->form) (x:num) (p:form))
                          ==> (sigmapi:bool->num->form->bool) (b:bool)
                              (m:num)
                              (p:form)) [4];
      !(x:num) (b:bool) (p:form).
          (sigmapi:bool->num->form->bool) (b:bool) (n:num)
          ((?? :num->form->form) (x:num) (p:form))
          ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [5]
      proof
        let x be num;
        let b be bool;
        let p be form;
        ~((n:num) = 0)
        ==> (sigmapi:bool->num->form->bool) (T:bool) (n:num) (p:form)
        ==> (b:bool)
        ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [6]
        proof
          assume ~((n:num) = 0) [7];
          assume (sigmapi:bool->num->form->bool) (T:bool) (n:num)
                 (p:form) [8];
          assume (b:bool) [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,9,8,7;
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(form->bool)->bool)
           (\(p' :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))
             ((((==>) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p' :form)))
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((&&) :form->form->form)
                   ((((<<) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (p' :form))))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form))))))))) [10]
        proof
          let t be term;
          let p' be form;
          assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [11];
          assume (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p':form) [12];
          assume ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term)))
                   (p' :form))) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,13,12,11;
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(form->bool)->bool)
           (\(p' :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))
             ((((==>) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p' :form)))
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((&&) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (p' :form))))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form))))))))) [14]
        proof
          let t be term;
          let p' be form;
          assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [15];
          assume (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p':form) [16];
          assume ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term)))
                   (p' :form))) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,17,16,15;
        !(b':bool) (n':num).
            (sigmapi:bool->num->form->bool) (b':bool) (n':num)
            ((?? :num->form->form) (x:num) (p:form))
            ==> (n:num) = (n':num) + 1
            ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                (p:form) [18]
        proof
          let b' be bool;
          let n' be num;
          assume (sigmapi:bool->num->form->bool) (b':bool) (n':num)
                 ((?? :num->form->form) (x:num) (p:form)) [19];
          assume (n:num) = (n':num) + 1 [20];
          (sigmapi:bool->num->form->bool) (b:bool) ((n':num) + 1)
          (p:form) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < n + 1"); sigmapi_RULES]),4,20,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,20,19,21;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (b :bool))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
                (p :form)))
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (p' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (p' :form)))
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (t :term)))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((&&) :form->form->form)
                       ((((<<=) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (p' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num)) (p' :form)))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             (((?) :(bool->bool)->bool)
              (\(b :bool).
               (((?) :(num->bool)->bool)
                (\(n' :num).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((((+) :num->num->num) (n' :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n' :num))
                   (((?? :num->form->form) (x :num)) (p :form))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [22]
          by MIZ3_HOL_BRANCHES [""] 4 (REPEAT STRIP_TAC),4,6,10,14,18;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((?) :(num->bool)->bool)
             (\(x' :num).
              (((?) :(form->bool)->bool)
               (\(p' :form).
                ((((/\) :bool->bool->bool) (b :bool))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (x :num)) (x' :num)))
                    ((((=) :form->form->bool) (p :form)) (p' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (T :bool))
                      (n :num)) (p' :form)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) (_0 :num))))))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(x' :num).
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool) (x :num)) (x' :num)))
                      ((((=) :form->form->bool) (p :form))
                       ((((&&) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term) (x' :num))) (t :term)))
                        (p' :form)))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num)) (p' :form)))
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x' :num))
                       ((FVT :term->num->bool) (t :term)))))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(x' :num).
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool) (x :num)) (x' :num)))
                       ((((=) :form->form->bool) (p :form))
                        ((((&&) :form->form->form)
                          ((((<<=) :term->term->form)
                            ((V :num->term) (x' :num))) (t :term)))
                         (p' :form)))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (p' :form)))
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x' :num))
                        ((FVT :term->num->bool) (t :term)))))))))))))
             (((?) :(bool->bool)->bool)
              (\(b :bool).
               (((?) :(num->bool)->bool)
                (\(n' :num).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((((+) :num->num->num) (n' :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n' :num))
                   (((?? :num->form->form) (x :num)) (p :form))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]),4,22;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((=) :form->form->bool)
              (((?? :num->form->form) (x :num)) (p :form)))
             (False :form)))
           ((((\/) :bool->bool->bool)
             ((((=) :form->form->bool)
               (((?? :num->form->form) (x :num)) (p :form)))
              (True :form)))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    (((?? :num->form->form) (x :num)) (p :form)))
                   ((((===) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(term->bool)->bool)
                (\(s :term).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((=) :form->form->bool)
                     (((?? :num->form->form) (x :num)) (p :form)))
                    ((((<<) :term->term->form) (s :term)) (t :term))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(term->bool)->bool)
                 (\(s :term).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((=) :form->form->bool)
                      (((?? :num->form->form) (x :num)) (p :form)))
                     ((((<<=) :term->term->form) (s :term)) (t :term))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       (((?? :num->form->form) (x :num)) (p :form)))
                      ((Not :form->form) (p' :form))))
                    ((((sigmapi :bool->num->form->bool)
                       (((~) :bool->bool) (b :bool))) (n :num))
                     (p' :form))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((?? :num->form->form) (x :num)) (p :form)))
                         ((((&&) :form->form->form) (p' :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           (n :num)) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num)) (q :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((?? :num->form->form) (x :num)) (p :form)))
                          ((((||) :form->form->form) (p' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool)) (n :num)) (p' :form)))
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           (n :num)) (q :form)))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      (((?) :(form->bool)->bool)
                       (\(q :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((?? :num->form->form) (x :num))
                             (p :form)))
                           ((((-->) :form->form->form) (p' :form))
                            (q :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (((~) :bool->bool) (b :bool))) (n :num))
                            (p' :form)))
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool)) (n :num)) (q :form)))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       (((?) :(form->bool)->bool)
                        (\(q :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             (((?? :num->form->form) (x :num))
                              (p :form)))
                            ((((<->) :form->form->form) (p' :form))
                             (q :form))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(bool->bool)->bool)
                             (\(b :bool).
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool)) (n :num)) (p' :form)))))
                           (((!) :(bool->bool)->bool)
                            (\(b :bool).
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n :num)) (q :form)))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x' :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          ((((/\) :bool->bool->bool)
                            ((((=) :bool->bool->bool) (b :bool))
                             (T :bool)))
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               (((?? :num->form->form) (x :num))
                                (p :form)))
                              (((?? :num->form->form) (x' :num))
                               (p' :form))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (T :bool)) (n :num)) (p' :form)))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (n :num))
                               ((NUMERAL :num->num) (_0 :num))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x' :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :bool->bool->bool) (b :bool))
                              (F :bool)))
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                (((?? :num->form->form) (x :num))
                                 (p :form)))
                               (((!! :num->form->form) (x' :num))
                                (p' :form))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (F :bool)) (n :num)) (p' :form)))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (n :num))
                                ((NUMERAL :num->num) (_0 :num))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x' :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  (((?? :num->form->form) (x :num))
                                   (p :form)))
                                 (((?? :num->form->form) (x' :num))
                                  ((((&&) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x' :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool)) (n :num)) (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x' :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x' :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   (((?? :num->form->form) (x :num))
                                    (p :form)))
                                  (((?? :num->form->form) (x' :num))
                                   ((((&&) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x' :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool)) (n :num)) (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x' :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        ((((\/) :bool->bool->bool)
                          (((?) :(num->bool)->bool)
                           (\(x' :num).
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              (((?) :(term->bool)->bool)
                               (\(t :term).
                                ((((/\) :bool->bool->bool)
                                  ((((=) :form->form->bool)
                                    (((?? :num->form->form) (x :num))
                                     (p :form)))
                                   (((!! :num->form->form) (x' :num))
                                    ((((-->) :form->form->form)
                                      ((((<<) :term->term->form)
                                        ((V :num->term) (x' :num)))
                                       (t :term))) (p' :form)))))
                                 ((((/\) :bool->bool->bool)
                                   ((((sigmapi :bool->num->form->bool)
                                      (b :bool)) (n :num)) (p' :form)))
                                  (((~) :bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (x' :num))
                                    ((FVT :term->num->bool) (t :term)))))))))))))
                         ((((\/) :bool->bool->bool)
                           (((?) :(num->bool)->bool)
                            (\(x' :num).
                             (((?) :(form->bool)->bool)
                              (\(p' :form).
                               (((?) :(term->bool)->bool)
                                (\(t :term).
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :form->form->bool)
                                     (((?? :num->form->form) (x :num))
                                      (p :form)))
                                    (((!! :num->form->form) (x' :num))
                                     ((((-->) :form->form->form)
                                       ((((<<=) :term->term->form)
                                         ((V :num->term) (x' :num)))
                                        (t :term))) (p' :form)))))
                                  ((((/\) :bool->bool->bool)
                                    ((((sigmapi :bool->num->form->bool)
                                       (b :bool)) (n :num)) (p' :form)))
                                   (((~) :bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (x' :num))
                                     ((FVT :term->num->bool) (t :term)))))))))))))
                          (((?) :(bool->bool)->bool)
                           (\(b :bool).
                            (((?) :(num->bool)->bool)
                             (\(n' :num).
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool) (n :num))
                                 ((((+) :num->num->num) (n' :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool)) (n' :num))
                                (((?? :num->form->form) (x :num))
                                 (p :form)))))))))))))))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [24]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),4,23;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),4,24;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let SIGMAPI_REV_FORALL = Miz3_inline.prove
 (`!n b x p. sigmapi b n (!!x p) ==> sigmapi b n p`,
  ("@binding:Arithmetic/godel.ml:84:4:SIGMAPI_REV_FORALL:0", {miz|!(n:num) (b:bool) (x:num) (p:form).
    (sigmapi:bool->num->form->bool) (b:bool) (n:num)
    ((!! :num->form->form) (x:num) (p:form))
    ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(b:bool) (x:num) (p:form).
                    (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                    ((!! :num->form->form) (x:num) (p:form))
                    ==> (sigmapi:bool->num->form->bool) (b:bool)
                        (m:num)
                        (p:form)))
      ==> (!(b:bool) (x:num) (p:form).
               (sigmapi:bool->num->form->bool) (b:bool) (n:num)
               ((!! :num->form->form) (x:num) (p:form))
               ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                   (p:form)) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(b:bool) (x:num) (p:form).
                  (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                  ((!! :num->form->form) (x:num) (p:form))
                  ==> (sigmapi:bool->num->form->bool) (b:bool) (m:num)
                      (p:form)))
    ==> (!(b:bool) (x:num) (p:form).
             (sigmapi:bool->num->form->bool) (b:bool) (n:num)
             ((!! :num->form->form) (x:num) (p:form))
             ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p:form)) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(b:bool) (x:num) (p:form).
                          (sigmapi:bool->num->form->bool) (b:bool)
                          (m:num)
                          ((!! :num->form->form) (x:num) (p:form))
                          ==> (sigmapi:bool->num->form->bool) (b:bool)
                              (m:num)
                              (p:form)) [4];
      !(x:num) (b:bool) (p:form).
          (sigmapi:bool->num->form->bool) (b:bool) (n:num)
          ((!! :num->form->form) (x:num) (p:form))
          ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [5]
      proof
        let x be num;
        let b be bool;
        let p be form;
        ~((n:num) = 0)
        ==> (sigmapi:bool->num->form->bool) (F:bool) (n:num) (p:form)
        ==> ~(b:bool)
        ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) [6]
        proof
          assume ~((n:num) = 0) [7];
          assume (sigmapi:bool->num->form->bool) (F:bool) (n:num)
                 (p:form) [8];
          assume ~(b:bool) [9];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,9,8,7;
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(form->bool)->bool)
           (\(p' :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))
             ((((==>) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p' :form)))
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((-->) :form->form->form)
                   ((((<<) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (p' :form))))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form))))))))) [10]
        proof
          let t be term;
          let p' be form;
          assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [11];
          assume (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p':form) [12];
          assume ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term)))
                   (p' :form))) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,13,12,11;
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(form->bool)->bool)
           (\(p' :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))
             ((((==>) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p' :form)))
              ((((==>) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((-->) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (p' :form))))
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form))))))))) [14]
        proof
          let t be term;
          let p' be form;
          assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [15];
          assume (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                 (p':form) [16];
          assume ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term)))
                   (p' :form))) [17];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,17,16,15;
        !(b':bool) (n':num).
            (sigmapi:bool->num->form->bool) (b':bool) (n':num)
            ((!! :num->form->form) (x:num) (p:form))
            ==> (n:num) = (n':num) + 1
            ==> (sigmapi:bool->num->form->bool) (b:bool) (n:num)
                (p:form) [18]
        proof
          let b' be bool;
          let n' be num;
          assume (sigmapi:bool->num->form->bool) (b':bool) (n':num)
                 ((!! :num->form->form) (x:num) (p:form)) [19];
          assume (n:num) = (n':num) + 1 [20];
          (sigmapi:bool->num->form->bool) (b:bool) ((n':num) + 1)
          (p:form) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < n + 1"); sigmapi_RULES]),4,20,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SIGMAPI_PROP]),4,20,19,21;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
                (p :form)))
              (((~) :bool->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(p' :form).
               (((?) :(term->bool)->bool)
                (\(t :term).
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (p' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (p' :form)))
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (t :term)))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(form->bool)->bool)
               (\(p' :form).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((-->) :form->form->form)
                       ((((<<=) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (p' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num)) (p' :form)))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             (((?) :(bool->bool)->bool)
              (\(b :bool).
               (((?) :(num->bool)->bool)
                (\(n' :num).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((((+) :num->num->num) (n' :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n' :num))
                   (((!! :num->form->form) (x :num)) (p :form))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [22]
          by MIZ3_HOL_BRANCHES [""] 4 (REPEAT STRIP_TAC),4,6,10,14,18;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            (((?) :(num->bool)->bool)
             (\(x' :num).
              (((?) :(form->bool)->bool)
               (\(p' :form).
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool) (b :bool)))
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (x :num)) (x' :num)))
                    ((((=) :form->form->bool) (p :form)) (p' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (F :bool))
                      (n :num)) (p' :form)))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) (_0 :num))))))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(x' :num).
               (((?) :(form->bool)->bool)
                (\(p' :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool) (x :num)) (x' :num)))
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term) (x' :num))) (t :term)))
                        (p' :form)))))
                    ((((/\) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num)) (p' :form)))
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x' :num))
                       ((FVT :term->num->bool) (t :term)))))))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(x' :num).
                (((?) :(form->bool)->bool)
                 (\(p' :form).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool) (x :num)) (x' :num)))
                       ((((=) :form->form->bool) (p :form))
                        ((((-->) :form->form->form)
                          ((((<<=) :term->term->form)
                            ((V :num->term) (x' :num))) (t :term)))
                         (p' :form)))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (p' :form)))
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x' :num))
                        ((FVT :term->num->bool) (t :term)))))))))))))
             (((?) :(bool->bool)->bool)
              (\(b :bool).
               (((?) :(num->bool)->bool)
                (\(n' :num).
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((((+) :num->num->num) (n' :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n' :num))
                   (((!! :num->form->form) (x :num)) (p :form))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]),4,22;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((=) :form->form->bool)
              (((!! :num->form->form) (x :num)) (p :form)))
             (False :form)))
           ((((\/) :bool->bool->bool)
             ((((=) :form->form->bool)
               (((!! :num->form->form) (x :num)) (p :form)))
              (True :form)))
            ((((\/) :bool->bool->bool)
              (((?) :(term->bool)->bool)
               (\(s :term).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((=) :form->form->bool)
                    (((!! :num->form->form) (x :num)) (p :form)))
                   ((((===) :term->term->form) (s :term)) (t :term))))))))
             ((((\/) :bool->bool->bool)
               (((?) :(term->bool)->bool)
                (\(s :term).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((=) :form->form->bool)
                     (((!! :num->form->form) (x :num)) (p :form)))
                    ((((<<) :term->term->form) (s :term)) (t :term))))))))
              ((((\/) :bool->bool->bool)
                (((?) :(term->bool)->bool)
                 (\(s :term).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((=) :form->form->bool)
                      (((!! :num->form->form) (x :num)) (p :form)))
                     ((((<<=) :term->term->form) (s :term)) (t :term))))))))
               ((((\/) :bool->bool->bool)
                 (((?) :(form->bool)->bool)
                  (\(p' :form).
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       (((!! :num->form->form) (x :num)) (p :form)))
                      ((Not :form->form) (p' :form))))
                    ((((sigmapi :bool->num->form->bool)
                       (((~) :bool->bool) (b :bool))) (n :num))
                     (p' :form))))))
                ((((\/) :bool->bool->bool)
                  (((?) :(form->bool)->bool)
                   (\(p' :form).
                    (((?) :(form->bool)->bool)
                     (\(q :form).
                      ((((/\) :bool->bool->bool)
                        ((((=) :form->form->bool)
                          (((!! :num->form->form) (x :num)) (p :form)))
                         ((((&&) :form->form->form) (p' :form))
                          (q :form))))
                       ((((/\) :bool->bool->bool)
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           (n :num)) (p' :form)))
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num)) (q :form)))))))))
                 ((((\/) :bool->bool->bool)
                   (((?) :(form->bool)->bool)
                    (\(p' :form).
                     (((?) :(form->bool)->bool)
                      (\(q :form).
                       ((((/\) :bool->bool->bool)
                         ((((=) :form->form->bool)
                           (((!! :num->form->form) (x :num)) (p :form)))
                          ((((||) :form->form->form) (p' :form))
                           (q :form))))
                        ((((/\) :bool->bool->bool)
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool)) (n :num)) (p' :form)))
                         ((((sigmapi :bool->num->form->bool) (b :bool))
                           (n :num)) (q :form)))))))))
                  ((((\/) :bool->bool->bool)
                    (((?) :(form->bool)->bool)
                     (\(p' :form).
                      (((?) :(form->bool)->bool)
                       (\(q :form).
                        ((((/\) :bool->bool->bool)
                          ((((=) :form->form->bool)
                            (((!! :num->form->form) (x :num))
                             (p :form)))
                           ((((-->) :form->form->form) (p' :form))
                            (q :form))))
                         ((((/\) :bool->bool->bool)
                           ((((sigmapi :bool->num->form->bool)
                              (((~) :bool->bool) (b :bool))) (n :num))
                            (p' :form)))
                          ((((sigmapi :bool->num->form->bool)
                             (b :bool)) (n :num)) (q :form)))))))))
                   ((((\/) :bool->bool->bool)
                     (((?) :(form->bool)->bool)
                      (\(p' :form).
                       (((?) :(form->bool)->bool)
                        (\(q :form).
                         ((((/\) :bool->bool->bool)
                           ((((=) :form->form->bool)
                             (((!! :num->form->form) (x :num))
                              (p :form)))
                            ((((<->) :form->form->form) (p' :form))
                             (q :form))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(bool->bool)->bool)
                             (\(b :bool).
                              ((((sigmapi :bool->num->form->bool)
                                 (b :bool)) (n :num)) (p' :form)))))
                           (((!) :(bool->bool)->bool)
                            (\(b :bool).
                             ((((sigmapi :bool->num->form->bool)
                                (b :bool)) (n :num)) (q :form)))))))))))
                    ((((\/) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(x' :num).
                        (((?) :(form->bool)->bool)
                         (\(p' :form).
                          ((((/\) :bool->bool->bool)
                            ((((=) :bool->bool->bool) (b :bool))
                             (T :bool)))
                           ((((/\) :bool->bool->bool)
                             ((((=) :form->form->bool)
                               (((!! :num->form->form) (x :num))
                                (p :form)))
                              (((?? :num->form->form) (x' :num))
                               (p' :form))))
                            ((((/\) :bool->bool->bool)
                              ((((sigmapi :bool->num->form->bool)
                                 (T :bool)) (n :num)) (p' :form)))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool) (n :num))
                               ((NUMERAL :num->num) (_0 :num))))))))))))
                     ((((\/) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(x' :num).
                         (((?) :(form->bool)->bool)
                          (\(p' :form).
                           ((((/\) :bool->bool->bool)
                             ((((=) :bool->bool->bool) (b :bool))
                              (F :bool)))
                            ((((/\) :bool->bool->bool)
                              ((((=) :form->form->bool)
                                (((!! :num->form->form) (x :num))
                                 (p :form)))
                               (((!! :num->form->form) (x' :num))
                                (p' :form))))
                             ((((/\) :bool->bool->bool)
                               ((((sigmapi :bool->num->form->bool)
                                  (F :bool)) (n :num)) (p' :form)))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool) (n :num))
                                ((NUMERAL :num->num) (_0 :num))))))))))))
                      ((((\/) :bool->bool->bool)
                        (((?) :(num->bool)->bool)
                         (\(x' :num).
                          (((?) :(form->bool)->bool)
                           (\(p' :form).
                            (((?) :(term->bool)->bool)
                             (\(t :term).
                              ((((/\) :bool->bool->bool)
                                ((((=) :form->form->bool)
                                  (((!! :num->form->form) (x :num))
                                   (p :form)))
                                 (((?? :num->form->form) (x' :num))
                                  ((((&&) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x' :num)))
                                     (t :term))) (p' :form)))))
                               ((((/\) :bool->bool->bool)
                                 ((((sigmapi :bool->num->form->bool)
                                    (b :bool)) (n :num)) (p' :form)))
                                (((~) :bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x' :num))
                                  ((FVT :term->num->bool) (t :term)))))))))))))
                       ((((\/) :bool->bool->bool)
                         (((?) :(num->bool)->bool)
                          (\(x' :num).
                           (((?) :(form->bool)->bool)
                            (\(p' :form).
                             (((?) :(term->bool)->bool)
                              (\(t :term).
                               ((((/\) :bool->bool->bool)
                                 ((((=) :form->form->bool)
                                   (((!! :num->form->form) (x :num))
                                    (p :form)))
                                  (((?? :num->form->form) (x' :num))
                                   ((((&&) :form->form->form)
                                     ((((<<=) :term->term->form)
                                       ((V :num->term) (x' :num)))
                                      (t :term))) (p' :form)))))
                                ((((/\) :bool->bool->bool)
                                  ((((sigmapi :bool->num->form->bool)
                                     (b :bool)) (n :num)) (p' :form)))
                                 (((~) :bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x' :num))
                                   ((FVT :term->num->bool) (t :term)))))))))))))
                        ((((\/) :bool->bool->bool)
                          (((?) :(num->bool)->bool)
                           (\(x' :num).
                            (((?) :(form->bool)->bool)
                             (\(p' :form).
                              (((?) :(term->bool)->bool)
                               (\(t :term).
                                ((((/\) :bool->bool->bool)
                                  ((((=) :form->form->bool)
                                    (((!! :num->form->form) (x :num))
                                     (p :form)))
                                   (((!! :num->form->form) (x' :num))
                                    ((((-->) :form->form->form)
                                      ((((<<) :term->term->form)
                                        ((V :num->term) (x' :num)))
                                       (t :term))) (p' :form)))))
                                 ((((/\) :bool->bool->bool)
                                   ((((sigmapi :bool->num->form->bool)
                                      (b :bool)) (n :num)) (p' :form)))
                                  (((~) :bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (x' :num))
                                    ((FVT :term->num->bool) (t :term)))))))))))))
                         ((((\/) :bool->bool->bool)
                           (((?) :(num->bool)->bool)
                            (\(x' :num).
                             (((?) :(form->bool)->bool)
                              (\(p' :form).
                               (((?) :(term->bool)->bool)
                                (\(t :term).
                                 ((((/\) :bool->bool->bool)
                                   ((((=) :form->form->bool)
                                     (((!! :num->form->form) (x :num))
                                      (p :form)))
                                    (((!! :num->form->form) (x' :num))
                                     ((((-->) :form->form->form)
                                       ((((<<=) :term->term->form)
                                         ((V :num->term) (x' :num)))
                                        (t :term))) (p' :form)))))
                                  ((((/\) :bool->bool->bool)
                                    ((((sigmapi :bool->num->form->bool)
                                       (b :bool)) (n :num)) (p' :form)))
                                   (((~) :bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (x' :num))
                                     ((FVT :term->num->bool) (t :term)))))))))))))
                          (((?) :(bool->bool)->bool)
                           (\(b :bool).
                            (((?) :(num->bool)->bool)
                             (\(n' :num).
                              ((((/\) :bool->bool->bool)
                                ((((=) :num->num->bool) (n :num))
                                 ((((+) :num->num->num) (n' :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((sigmapi :bool->num->form->bool)
                                  (b :bool)) (n' :num))
                                (((!! :num->form->form) (x :num))
                                 (p :form)))))))))))))))))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form))) [24]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),4,23;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES]),4,24;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let SIGMAPI_CLAUSES_CODE = Miz3_inline.prove
 (`(!n b. sigmapi b n False <=> T) /\
   (!n b. sigmapi b n True <=> T) /\
   (!n b s t. sigmapi b n (s === t) <=> T) /\
   (!n b s t. sigmapi b n (s << t) <=> T) /\
   (!n b s t. sigmapi b n (s <<= t) <=> T) /\
   (!n b p. sigmapi b n (Not p) <=> sigmapi (~b) n p) /\
   (!n b p q. sigmapi b n (p && q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p || q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p --> q) <=> sigmapi (~b) n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p <-> q) <=> (sigmapi b n p /\ sigmapi (~b) n p) /\
                                        (sigmapi b n q /\ sigmapi (~b) n q)) /\
   (!n b x p. sigmapi b n (??x p) <=>
                if b /\ ~(n = 0) \/
                   ?q t. (p = (V x << t && q) \/ p = (V x <<= t && q)) /\
                         ~(x IN FVT t)
                then sigmapi b n p
                else ~(n = 0) /\ sigmapi (~b) (n - 1) (??x p)) /\
   (!n b x p. sigmapi b n (!!x p) <=>
                if ~b /\ ~(n = 0) \/
                   ?q t. (p = (V x << t --> q) \/ p = (V x <<= t --> q)) /\
                         ~(x IN FVT t)
                then sigmapi b n p
                else ~(n = 0) /\ sigmapi (~b) (n - 1) (!!x p))`,
  ("@binding:Arithmetic/godel.ml:93:4:SIGMAPI_CLAUSES_CODE:0", {miz|(forall n b. sigmapi b n False <=> true) /\
(forall n b. sigmapi b n True <=> true) /\
(forall n b s t. sigmapi b n (s === t) <=> true) /\
(forall n b s t. sigmapi b n (s << t) <=> true) /\
(forall n b s t. sigmapi b n (s <<= t) <=> true) /\
(forall n b p. sigmapi b n (Not p) <=> sigmapi (~b) n p) /\
(forall n b p q.
     sigmapi b n (p && q) <=> sigmapi b n p /\ sigmapi b n q) /\
(forall n b p q.
     sigmapi b n (p || q) <=> sigmapi b n p /\ sigmapi b n q) /\
(forall n b p q.
     sigmapi b n (p --> q) <=> sigmapi (~b) n p /\ sigmapi b n q) /\
(forall n b p q.
     sigmapi b n (p <-> q) <=>
     (sigmapi b n p /\ sigmapi (~b) n p) /\
     sigmapi b n q /\
     sigmapi (~b) n q) /\
(forall n b x p.
     sigmapi b n (?? x p) <=>
     (if b /\ ~(n = 0) \/
         (exists q t.
              (p = V x << t && q \/ p = V x <<= t && q) /\
              ~(x IN FVT t))
      then sigmapi b n p
      else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p))) /\
(forall n b x p.
     sigmapi b n (!! x p) <=>
     (if ~b /\ ~(n = 0) \/
         (exists q t.
              (p = V x << t --> q \/ p = V x <<= t --> q) /\
              ~(x IN FVT t))
      then sigmapi b n p
      else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)))
proof
  (forall n b x p.
       sigmapi b n (?? x p) <=>
       (if b /\ ~(n = 0) \/
           (exists q t.
                (p = V x << t && q \/ p = V x <<= t && q) /\
                ~(x IN FVT t))
        then sigmapi b n p
        else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p))) /\
  (forall n b x p.
       sigmapi b n (!! x p) <=>
       (if ~b /\ ~(n = 0) \/
           (exists q t.
                (p = V x << t --> q \/ p = V x <<= t --> q) /\
                ~(x IN FVT t))
        then sigmapi b n p
        else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p))) [sufficient]
  proof
    thus forall n b x p.
        sigmapi b n (?? x p) <=>
        (if b /\ ~(n = 0) \/
            (exists q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
         then sigmapi b n p
         else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p))
    proof
      let n be num;
      let b be bool;
      let x be num;
      let p be form;
      now [sufficient31]
        assume ~(n = 0) [hyp4];
        thus ~((exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
          sigmapi b n p)
        ==> (b /\ sigmapi true n p \/
             (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
             ~(exists q t.
                   (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
             (if b then sigmapi b n p else sigmapi (~b) (n - 1) (?? x p)))
        proof
          ~((exists q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
            sigmapi b n p)
          ==> (b /\ sigmapi true n p \/ (exists b. sigmapi b (n - 1) (?? x p)) <=>
               ~(exists q t.
                     (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
               (if b then sigmapi true n p else sigmapi true (n - 1) (?? x p))) [sufficient33]
          proof
            cases;
            suppose exists q t. (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t) [case_hyp5];
              now [first2]
                assume b /\ sigmapi true n p [hyp5];
                thus sigmapi b n p by ASM_REWRITE_TAC [], hyp5;
              end;
              now [second2]
                assume exists b. sigmapi b (n - 1) (?? x p) [hyp6];
                thus sigmapi b n p
                proof
                  now [sufficient35]
                    let b' be bool;
                    thus sigmapi b' (n - 1) p ==> sigmapi b n p
                    proof
                      (forall c. sigmapi c (n - 1 + 1) p) ==> sigmapi b n p [sufficient36] by ASM_SIMP_TAC [SUB_ADD; ARITH_RULE `~(n = 0) ==> 1 <= n`], hyp4;
                    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP (last (CONJUNCTS sigmapi_RULES)))), hyp4, case_hyp5, sufficient36;
                  end;
                qed by FIRST_X_ASSUM (CHOOSE_THEN ((o) MP_TAC (MATCH_MP SIGMAPI_REV_EXISTS))), hyp4, case_hyp5, hyp6, sufficient35;
              end;
              b /\ sigmapi true n p \/ (exists b. sigmapi b (n - 1) (?? x p))
              ==> sigmapi b n p [sufficient34] by DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC), hyp4, case_hyp5, first2, second2;
            qed by ASM_REWRITE_TAC [CONTRAPOS_THM], hyp4, case_hyp5, sufficient34;
            suppose ~(exists q t.
                  (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) [case_hyp6];
              b /\ sigmapi true n p \/ (exists b. sigmapi b (n - 1) (?? x p)) <=>
              (if b then sigmapi true n p else sigmapi true (n - 1) (?? x p)) [sufficient37]
              proof
                cases;
                suppose b [case_hyp7];
                  now [sufficient39]
                    let b' be bool;
                    thus sigmapi b' (n - 1) p ==> sigmapi true n p
                    proof
                      (forall c. sigmapi c (n - 1 + 1) p) ==> sigmapi true n p [sufficient40] by ASM_SIMP_TAC [SUB_ADD; ARITH_RULE `~(n = 0) ==> 1 <= n`], hyp4;
                    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP (last (CONJUNCTS sigmapi_RULES)))), hyp4, case_hyp6, case_hyp7, sufficient40;
                  end;
                  (exists b. sigmapi b (n - 1) (?? x p)) ==> sigmapi true n p [sufficient38] by DISCH_THEN (CHOOSE_THEN ((o) MP_TAC (MATCH_MP SIGMAPI_REV_EXISTS))), hyp4, case_hyp6, case_hyp7, sufficient39;
                qed by ASM_REWRITE_TAC [TAUT `(a \/ b <=> a) <=> (b ==> a)`], hyp4, case_hyp6, case_hyp7, sufficient38;
                suppose ~b [case_hyp8];
                  ?? x p = False \/
                  ?? x p = True \/
                  (exists s t. ?? x p = s === t) \/
                  (exists s t. ?? x p = s << t) \/
                  (exists s t. ?? x p = s <<= t) \/
                  (exists p'. ?? x p = Not p' /\ sigmapi (~false) (n - 1) p') \/
                  (exists p' q.
                       ?? x p = p' && q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       ?? x p = p' || q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       ?? x p = p' --> q /\
                       sigmapi (~false) (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       ?? x p = p' <-> q /\
                       (forall b. sigmapi b (n - 1) p') /\
                       (forall b. sigmapi b (n - 1) q)) \/
                  (exists x' p'.
                       (false <=> true) /\
                       ?? x p = ?? x' p' /\
                       sigmapi true (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p'.
                       (false <=> false) /\
                       ?? x p = !! x' p' /\
                       sigmapi false (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p' t.
                       ?? x p = ?? x' (V x' << t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       ?? x p = ?? x' (V x' <<= t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       ?? x p = !! x' (V x' << t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       ?? x p = !! x' (V x' <<= t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists b n'. n - 1 = n' + 1 /\ sigmapi b n' (?? x p))
                  ==> ?? x p = False \/
                      ?? x p = True \/
                      (exists s t. ?? x p = s === t) \/
                      (exists s t. ?? x p = s << t) \/
                      (exists s t. ?? x p = s <<= t) \/
                      (exists p'. ?? x p = Not p' /\ sigmapi (~true) (n - 1) p') \/
                      (exists p' q.
                           ?? x p = p' && q /\
                           sigmapi true (n - 1) p' /\
                           sigmapi true (n - 1) q) \/
                      (exists p' q.
                           ?? x p = p' || q /\
                           sigmapi true (n - 1) p' /\
                           sigmapi true (n - 1) q) \/
                      (exists p' q.
                           ?? x p = p' --> q /\
                           sigmapi (~true) (n - 1) p' /\
                           sigmapi true (n - 1) q) \/
                      (exists p' q.
                           ?? x p = p' <-> q /\
                           (forall b. sigmapi b (n - 1) p') /\
                           (forall b. sigmapi b (n - 1) q)) \/
                      (exists x' p'.
                           (true <=> true) /\
                           ?? x p = ?? x' p' /\
                           sigmapi true (n - 1) p' /\
                           ~(n - 1 = 0)) \/
                      (exists x' p'.
                           (true <=> false) /\
                           ?? x p = !! x' p' /\
                           sigmapi false (n - 1) p' /\
                           ~(n - 1 = 0)) \/
                      (exists x' p' t.
                           ?? x p = ?? x' (V x' << t && p') /\
                           sigmapi true (n - 1) p' /\
                           ~(x' IN FVT t)) \/
                      (exists x' p' t.
                           ?? x p = ?? x' (V x' <<= t && p') /\
                           sigmapi true (n - 1) p' /\
                           ~(x' IN FVT t)) \/
                      (exists x' p' t.
                           ?? x p = !! x' (V x' << t --> p') /\
                           sigmapi true (n - 1) p' /\
                           ~(x' IN FVT t)) \/
                      (exists x' p' t.
                           ?? x p = !! x' (V x' <<= t --> p') /\
                           sigmapi true (n - 1) p' /\
                           ~(x' IN FVT t)) \/
                      (exists b n'. n - 1 = n' + 1 /\ sigmapi b n' (?? x p)) [sufficient44] by (REWRITE_TAC [form_DISTINCT; form_INJ] THEN ASM_MESON_TAC []), hyp4, case_hyp6, case_hyp8;
                  sigmapi false (n - 1) (?? x p) ==> sigmapi true (n - 1) (?? x p) [sufficient43] by ONCE_REWRITE_TAC [sigmapi_CASES], sufficient44;
                  sigmapi true (n - 1) (?? x p) \/ sigmapi false (n - 1) (?? x p) <=>
                  sigmapi true (n - 1) (?? x p) [sufficient42] by REWRITE_TAC [TAUT `(a \/ b <=> a) <=> (b ==> a)`], sufficient43;
                  (exists b. sigmapi b (n - 1) (?? x p)) <=>
                  sigmapi true (n - 1) (?? x p) [sufficient41] by REWRITE_TAC [EXISTS_BOOL_THM], sufficient42;
                qed by ASM_REWRITE_TAC [TAUT `(a \/ b <=> a) <=> (b ==> a)`], hyp4, case_hyp6, case_hyp8, sufficient41;
              end;
            qed by ASM_REWRITE_TAC [CONTRAPOS_THM], hyp4, case_hyp6, sufficient37;
          end;
          ~((exists q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
            sigmapi b n p)
          ==> (b /\ sigmapi true n p \/
               (exists b n'. n' = n - 1 /\ sigmapi b n' (?? x p)) <=>
               ~(exists q t.
                     (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
               (if b then sigmapi true n p else sigmapi true (n - 1) (?? x p))) [sufficient32] by REWRITE_TAC [UNWIND_THM2], sufficient33;
        qed by ASM_SIMP_TAC
          [ARITH_RULE `~(n = 0) ==> (n = m + 1 <=> m = n - 1)`], hyp4, sufficient32;
      end;
      ~((exists q t.
             (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
        sigmapi b n p)
      ==> ((b /\ sigmapi true n p) /\ ~(n = 0) \/
           (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
           ~(n = 0) /\
           ~(exists q t.
                 (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
           (if b then sigmapi b n p else sigmapi (~b) (n - 1) (?? x p))) [sufficient30] by then_ (ASM_CASES_TAC `n = 0`)
        (ASM_REWRITE_TAC [ARITH_RULE `~(0 = n + 1)`]), sufficient31;
      ((exists p' t.
            ((p = V x << t && p' \/ p = V x <<= t && p') /\ sigmapi b n p') /\
            ~(x IN FVT t)) <=>
       (exists q t.
            (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
       sigmapi b n p) /\
      (~((exists q t.
              (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
         sigmapi b n p)
       ==> ((b /\ sigmapi true n p) /\ ~(n = 0) \/
            (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
            ~(n = 0) /\
            ~(exists q t.
                  (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
            (if b then sigmapi b n p else sigmapi (~b) (n - 1) (?? x p)))) [sufficient29] by thenl_ CONJ_TAC
        [then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_ (REWRITE_TAC [LEFT_AND_EXISTS_THM])
                             (REPEAT (then_ AP_TERM_TAC ABS_TAC))) EQ_TAC)
                       STRIP_TAC) (FIRST_X_ASSUM SUBST_ALL_TAC))
                 (REPEAT (POP_ASSUM MP_TAC))) (REWRITE_TAC [SIGMAPI_PROP]))
           (SIMP_TAC []);
        ALL_TAC], sufficient30;
      (exists p' t.
           ((p = V x << t && p' \/ p = V x <<= t && p') /\ sigmapi b n p') /\
           ~(x IN FVT t)) \/
      (b /\ sigmapi true n p) /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (exists q t.
           (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
      sigmapi b n p \/
      ~(n = 0) /\
      ~(exists q t.
            (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t)) /\
      (if b then sigmapi b n p else sigmapi (~b) (n - 1) (?? x p)) [sufficient28] by MATCH_MP_TAC
        (TAUT
           `(a <=> a') /\ (~a' ==> (b <=> b'))
                           ==> (a \/ b <=> a' \/ b')`), sufficient29;
      (exists p' t.
           ((p = V x << t && p' \/ p = V x <<= t && p') /\ sigmapi b n p') /\
           ~(x IN FVT t)) \/
      (b /\ sigmapi true n p) /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (if b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p)) [sufficient27] by REWRITE_TAC
        [TAUT
           `(if b /\ c \/ d then e else c /\ f) <=>
          d /\ e \/ c /\ ~d /\ (if b then e else f)`], sufficient28;
      ((exists p' t. p = V x << t && p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
       (exists p' t. p = V x <<= t && p' /\ sigmapi b n p' /\ ~(x IN FVT t))) \/
      b /\ sigmapi true n p /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (if b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p)) [sufficient26] by REWRITE_TAC [CONJ_ASSOC; OR_EXISTS_THM; GSYM RIGHT_OR_DISTRIB], sufficient27;
      b /\ sigmapi true n p /\ ~(n = 0) \/
      (exists p' t. p = V x << t && p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
      (exists p' t. p = V x <<= t && p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (if b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p)) [sufficient25] by ONCE_REWRITE_TAC
        [TAUT `a \/ b \/ c \/ d <=> (b \/ c) \/ (a \/ d)`], sufficient26;
      (exists x' p'.
           b /\ (x = x' /\ p = p') /\ sigmapi true n p' /\ ~(n = 0)) \/
      (exists x' p' t.
           (x = x' /\ p = V x' << t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           (x = x' /\ p = V x' <<= t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (if b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p)) [sufficient24] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1], sufficient25;
      ?? x p = False \/
      ?? x p = True \/
      (exists s t. ?? x p = s === t) \/
      (exists s t. ?? x p = s << t) \/
      (exists s t. ?? x p = s <<= t) \/
      (exists p'. ?? x p = Not p' /\ sigmapi (~b) n p') \/
      (exists p' q. ?? x p = p' && q /\ sigmapi b n p' /\ sigmapi b n q) \/
      (exists p' q. ?? x p = p' || q /\ sigmapi b n p' /\ sigmapi b n q) \/
      (exists p' q. ?? x p = p' --> q /\ sigmapi (~b) n p' /\ sigmapi b n q) \/
      (exists p' q.
           ?? x p = p' <-> q /\
           (forall b. sigmapi b n p') /\
           (forall b. sigmapi b n q)) \/
      (exists x' p'.
           (b <=> true) /\ ?? x p = ?? x' p' /\ sigmapi true n p' /\ ~(n = 0)) \/
      (exists x' p'.
           (b <=> false) /\
           ?? x p = !! x' p' /\
           sigmapi false n p' /\
           ~(n = 0)) \/
      (exists x' p' t.
           ?? x p = ?? x' (V x' << t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           ?? x p = ?? x' (V x' <<= t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           ?? x p = !! x' (V x' << t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           ?? x p = !! x' (V x' <<= t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (?? x p)) <=>
      (if b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (?? x p)) [sufficient23] by REWRITE_TAC [form_DISTINCT; form_INJ], sufficient24;
    qed by GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES], sufficient23;
    thus forall n b x p.
        sigmapi b n (!! x p) <=>
        (if ~b /\ ~(n = 0) \/
            (exists q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\
                 ~(x IN FVT t))
         then sigmapi b n p
         else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p))
    proof
      let n be num;
      let b be bool;
      let x be num;
      let p be form;
      now [sufficient10]
        assume ~(n = 0) [hyp];
        thus ~((exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
          sigmapi b n p)
        ==> (~b /\ sigmapi false n p \/
             (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
             ~(exists q t.
                   (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
             (if ~b then sigmapi b n p else sigmapi (~b) (n - 1) (!! x p)))
        proof
          ~((exists q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
            sigmapi b n p)
          ==> (~b /\ sigmapi false n p \/ (exists b. sigmapi b (n - 1) (!! x p)) <=>
               ~(exists q t.
                     (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
               (if ~b then sigmapi false n p else sigmapi false (n - 1) (!! x p))) [sufficient12]
          proof
            cases;
            suppose exists q t.
                (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t) [case_hyp];
              now [first]
                assume ~b /\ sigmapi false n p [hyp2];
                thus sigmapi b n p by ASM_REWRITE_TAC [], hyp2;
              end;
              now [second]
                assume exists b. sigmapi b (n - 1) (!! x p) [hyp3];
                thus sigmapi b n p
                proof
                  now [sufficient14]
                    let b' be bool;
                    thus sigmapi b' (n - 1) p ==> sigmapi b n p
                    proof
                      (forall c. sigmapi c (n - 1 + 1) p) ==> sigmapi b n p [sufficient15] by ASM_SIMP_TAC [SUB_ADD; ARITH_RULE `~(n = 0) ==> 1 <= n`], hyp;
                    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP (last (CONJUNCTS sigmapi_RULES)))), hyp, case_hyp, sufficient15;
                  end;
                qed by FIRST_X_ASSUM (CHOOSE_THEN ((o) MP_TAC (MATCH_MP SIGMAPI_REV_FORALL))), hyp, case_hyp, hyp3, sufficient14;
              end;
              ~b /\ sigmapi false n p \/ (exists b. sigmapi b (n - 1) (!! x p))
              ==> sigmapi b n p [sufficient13] by DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC), hyp, case_hyp, first, second;
            qed by ASM_REWRITE_TAC [CONTRAPOS_THM], hyp, case_hyp, sufficient13;
            suppose ~(exists q t.
                  (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) [case_hyp2];
              ~b /\ sigmapi false n p \/ (exists b. sigmapi b (n - 1) (!! x p)) <=>
              (if ~b then sigmapi false n p else sigmapi false (n - 1) (!! x p)) [sufficient16]
              proof
                cases;
                suppose b [case_hyp3];
                  (!! x p = False \/
                   !! x p = True \/
                   (exists s t. !! x p = s === t) \/
                   (exists s t. !! x p = s << t) \/
                   (exists s t. !! x p = s <<= t) \/
                   (exists p'. !! x p = Not p' /\ sigmapi (~true) (n - 1) p') \/
                   (exists p' q.
                        !! x p = p' && q /\
                        sigmapi true (n - 1) p' /\
                        sigmapi true (n - 1) q) \/
                   (exists p' q.
                        !! x p = p' || q /\
                        sigmapi true (n - 1) p' /\
                        sigmapi true (n - 1) q) \/
                   (exists p' q.
                        !! x p = p' --> q /\
                        sigmapi (~true) (n - 1) p' /\
                        sigmapi true (n - 1) q) \/
                   (exists p' q.
                        !! x p = p' <-> q /\
                        (forall b. sigmapi b (n - 1) p') /\
                        (forall b. sigmapi b (n - 1) q)) \/
                   (exists x' p'.
                        (true <=> true) /\
                        !! x p = ?? x' p' /\
                        sigmapi true (n - 1) p' /\
                        ~(n - 1 = 0)) \/
                   (exists x' p'.
                        (true <=> false) /\
                        !! x p = !! x' p' /\
                        sigmapi false (n - 1) p' /\
                        ~(n - 1 = 0)) \/
                   (exists x' p' t.
                        !! x p = ?? x' (V x' << t && p') /\
                        sigmapi true (n - 1) p' /\
                        ~(x' IN FVT t)) \/
                   (exists x' p' t.
                        !! x p = ?? x' (V x' <<= t && p') /\
                        sigmapi true (n - 1) p' /\
                        ~(x' IN FVT t)) \/
                   (exists x' p' t.
                        !! x p = !! x' (V x' << t --> p') /\
                        sigmapi true (n - 1) p' /\
                        ~(x' IN FVT t)) \/
                   (exists x' p' t.
                        !! x p = !! x' (V x' <<= t --> p') /\
                        sigmapi true (n - 1) p' /\
                        ~(x' IN FVT t)) \/
                   (exists b n'. n - 1 = n' + 1 /\ sigmapi b n' (!! x p))) \/
                  !! x p = False \/
                  !! x p = True \/
                  (exists s t. !! x p = s === t) \/
                  (exists s t. !! x p = s << t) \/
                  (exists s t. !! x p = s <<= t) \/
                  (exists p'. !! x p = Not p' /\ sigmapi (~false) (n - 1) p') \/
                  (exists p' q.
                       !! x p = p' && q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' || q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' --> q /\
                       sigmapi (~false) (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' <-> q /\
                       (forall b. sigmapi b (n - 1) p') /\
                       (forall b. sigmapi b (n - 1) q)) \/
                  (exists x' p'.
                       (false <=> true) /\
                       !! x p = ?? x' p' /\
                       sigmapi true (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p'.
                       (false <=> false) /\
                       !! x p = !! x' p' /\
                       sigmapi false (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p' t.
                       !! x p = ?? x' (V x' << t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = ?? x' (V x' <<= t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = !! x' (V x' << t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = !! x' (V x' <<= t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists b n'. n - 1 = n' + 1 /\ sigmapi b n' (!! x p)) <=>
                  !! x p = False \/
                  !! x p = True \/
                  (exists s t. !! x p = s === t) \/
                  (exists s t. !! x p = s << t) \/
                  (exists s t. !! x p = s <<= t) \/
                  (exists p'. !! x p = Not p' /\ sigmapi (~false) (n - 1) p') \/
                  (exists p' q.
                       !! x p = p' && q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' || q /\
                       sigmapi false (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' --> q /\
                       sigmapi (~false) (n - 1) p' /\
                       sigmapi false (n - 1) q) \/
                  (exists p' q.
                       !! x p = p' <-> q /\
                       (forall b. sigmapi b (n - 1) p') /\
                       (forall b. sigmapi b (n - 1) q)) \/
                  (exists x' p'.
                       (false <=> true) /\
                       !! x p = ?? x' p' /\
                       sigmapi true (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p'.
                       (false <=> false) /\
                       !! x p = !! x' p' /\
                       sigmapi false (n - 1) p' /\
                       ~(n - 1 = 0)) \/
                  (exists x' p' t.
                       !! x p = ?? x' (V x' << t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = ?? x' (V x' <<= t && p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = !! x' (V x' << t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists x' p' t.
                       !! x p = !! x' (V x' <<= t --> p') /\
                       sigmapi false (n - 1) p' /\
                       ~(x' IN FVT t)) \/
                  (exists b n'. n - 1 = n' + 1 /\ sigmapi b n' (!! x p)) [sufficient19] by (REWRITE_TAC [form_DISTINCT; form_INJ] THEN ASM_MESON_TAC []), hyp, case_hyp2, case_hyp3;
                  sigmapi true (n - 1) (!! x p) \/ sigmapi false (n - 1) (!! x p) <=>
                  sigmapi false (n - 1) (!! x p) [sufficient18] by ONCE_REWRITE_TAC [sigmapi_CASES], sufficient19;
                  (exists b. sigmapi b (n - 1) (!! x p)) <=>
                  sigmapi false (n - 1) (!! x p) [sufficient17] by REWRITE_TAC [EXISTS_BOOL_THM], sufficient18;
                qed by ASM_REWRITE_TAC [TAUT `(a \/ b <=> a) <=> (b ==> a)`], hyp, case_hyp2, case_hyp3, sufficient17;
                suppose ~b [case_hyp4];
                  now [sufficient21]
                    let b' be bool;
                    thus sigmapi b' (n - 1) p ==> sigmapi false n p
                    proof
                      (forall c. sigmapi c (n - 1 + 1) p) ==> sigmapi false n p [sufficient22] by ASM_SIMP_TAC [SUB_ADD; ARITH_RULE `~(n = 0) ==> 1 <= n`], hyp;
                    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP (last (CONJUNCTS sigmapi_RULES)))), hyp, case_hyp2, case_hyp4, sufficient22;
                  end;
                  (exists b. sigmapi b (n - 1) (!! x p)) ==> sigmapi false n p [sufficient20] by DISCH_THEN (CHOOSE_THEN ((o) MP_TAC (MATCH_MP SIGMAPI_REV_FORALL))), hyp, case_hyp2, case_hyp4, sufficient21;
                qed by ASM_REWRITE_TAC [TAUT `(a \/ b <=> a) <=> (b ==> a)`], hyp, case_hyp2, case_hyp4, sufficient20;
              end;
            qed by ASM_REWRITE_TAC [CONTRAPOS_THM], hyp, case_hyp2, sufficient16;
          end;
          ~((exists q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
            sigmapi b n p)
          ==> (~b /\ sigmapi false n p \/
               (exists b n'. n' = n - 1 /\ sigmapi b n' (!! x p)) <=>
               ~(exists q t.
                     (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
               (if ~b then sigmapi false n p else sigmapi false (n - 1) (!! x p))) [sufficient11] by REWRITE_TAC [UNWIND_THM2], sufficient12;
        qed by ASM_SIMP_TAC
          [ARITH_RULE `~(n = 0) ==> (n = m + 1 <=> m = n - 1)`], hyp, sufficient11;
      end;
      ~((exists q t.
             (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
        sigmapi b n p)
      ==> ((~b /\ sigmapi false n p) /\ ~(n = 0) \/
           (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
           ~(n = 0) /\
           ~(exists q t.
                 (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
           (if ~b then sigmapi b n p else sigmapi (~b) (n - 1) (!! x p))) [sufficient9] by then_ (ASM_CASES_TAC `n = 0`)
        (ASM_REWRITE_TAC [ARITH_RULE `~(0 = n + 1)`]), sufficient10;
      ((exists p' t.
            ((p = V x << t --> p' \/ p = V x <<= t --> p') /\ sigmapi b n p') /\
            ~(x IN FVT t)) <=>
       (exists q t.
            (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
       sigmapi b n p) /\
      (~((exists q t.
              (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
         sigmapi b n p)
       ==> ((~b /\ sigmapi false n p) /\ ~(n = 0) \/
            (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
            ~(n = 0) /\
            ~(exists q t.
                  (p = V x << t --> q \/ p = V x <<= t --> q) /\
                  ~(x IN FVT t)) /\
            (if ~b then sigmapi b n p else sigmapi (~b) (n - 1) (!! x p)))) [sufficient8] by thenl_ CONJ_TAC
        [then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_ (REWRITE_TAC [LEFT_AND_EXISTS_THM])
                             (REPEAT (then_ AP_TERM_TAC ABS_TAC))) EQ_TAC)
                       STRIP_TAC) (FIRST_X_ASSUM SUBST_ALL_TAC))
                 (REPEAT (POP_ASSUM MP_TAC))) (REWRITE_TAC [SIGMAPI_PROP]))
           (SIMP_TAC []);
        ALL_TAC], sufficient9;
      (exists p' t.
           ((p = V x << t --> p' \/ p = V x <<= t --> p') /\ sigmapi b n p') /\
           ~(x IN FVT t)) \/
      (~b /\ sigmapi false n p) /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (exists q t.
           (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
      sigmapi b n p \/
      ~(n = 0) /\
      ~(exists q t.
            (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t)) /\
      (if ~b then sigmapi b n p else sigmapi (~b) (n - 1) (!! x p)) [sufficient7] by MATCH_MP_TAC
        (TAUT
           `(a <=> a') /\ (~a' ==> (b <=> b'))
                           ==> (a \/ b <=> a' \/ b')`), sufficient8;
      (exists p' t.
           ((p = V x << t --> p' \/ p = V x <<= t --> p') /\ sigmapi b n p') /\
           ~(x IN FVT t)) \/
      (~b /\ sigmapi false n p) /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (if ~b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)) [sufficient6] by REWRITE_TAC
        [TAUT
           `(if b /\ c \/ d then e else c /\ f) <=>
          d /\ e \/ c /\ ~d /\ (if b then e else f)`], sufficient7;
      ((exists p' t. p = V x << t --> p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
       (exists p' t. p = V x <<= t --> p' /\ sigmapi b n p' /\ ~(x IN FVT t))) \/
      ~b /\ sigmapi false n p /\ ~(n = 0) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (if ~b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)) [sufficient5] by REWRITE_TAC [CONJ_ASSOC; OR_EXISTS_THM; GSYM RIGHT_OR_DISTRIB], sufficient6;
      ~b /\ sigmapi false n p /\ ~(n = 0) \/
      (exists p' t. p = V x << t --> p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
      (exists p' t. p = V x <<= t --> p' /\ sigmapi b n p' /\ ~(x IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (if ~b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)) [sufficient4] by ONCE_REWRITE_TAC
        [TAUT `a \/ b \/ c \/ d <=> (b \/ c) \/ (a \/ d)`], sufficient5;
      (exists x' p'.
           ~b /\ (x = x' /\ p = p') /\ sigmapi false n p' /\ ~(n = 0)) \/
      (exists x' p' t.
           (x = x' /\ p = V x' << t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           (x = x' /\ p = V x' <<= t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (if ~b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)) [sufficient3] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1], sufficient4;
      !! x p = False \/
      !! x p = True \/
      (exists s t. !! x p = s === t) \/
      (exists s t. !! x p = s << t) \/
      (exists s t. !! x p = s <<= t) \/
      (exists p'. !! x p = Not p' /\ sigmapi (~b) n p') \/
      (exists p' q. !! x p = p' && q /\ sigmapi b n p' /\ sigmapi b n q) \/
      (exists p' q. !! x p = p' || q /\ sigmapi b n p' /\ sigmapi b n q) \/
      (exists p' q. !! x p = p' --> q /\ sigmapi (~b) n p' /\ sigmapi b n q) \/
      (exists p' q.
           !! x p = p' <-> q /\
           (forall b. sigmapi b n p') /\
           (forall b. sigmapi b n q)) \/
      (exists x' p'.
           (b <=> true) /\ !! x p = ?? x' p' /\ sigmapi true n p' /\ ~(n = 0)) \/
      (exists x' p'.
           (b <=> false) /\
           !! x p = !! x' p' /\
           sigmapi false n p' /\
           ~(n = 0)) \/
      (exists x' p' t.
           !! x p = ?? x' (V x' << t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           !! x p = ?? x' (V x' <<= t && p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           !! x p = !! x' (V x' << t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists x' p' t.
           !! x p = !! x' (V x' <<= t --> p') /\
           sigmapi b n p' /\
           ~(x' IN FVT t)) \/
      (exists b n'. n = n' + 1 /\ sigmapi b n' (!! x p)) <=>
      (if ~b /\ ~(n = 0) \/
          (exists q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\ ~(x IN FVT t))
       then sigmapi b n p
       else ~(n = 0) /\ sigmapi (~b) (n - 1) (!! x p)) [sufficient2] by REWRITE_TAC [form_DISTINCT; form_INJ], sufficient3;
    qed by GEN_REWRITE_TAC LAND_CONV [sigmapi_CASES], sufficient2;
  end;
qed by REWRITE_TAC [SIGMAPI_PROP], sufficient;
|miz}));;

let SIGMAPI_CLAUSES = Miz3_inline.prove
 (`(!n b. sigmapi b n False <=> T) /\
   (!n b. sigmapi b n True <=> T) /\
   (!n b s t. sigmapi b n (s === t) <=> T) /\
   (!n b s t. sigmapi b n (s << t) <=> T) /\
   (!n b s t. sigmapi b n (s <<= t) <=> T) /\
   (!n b p. sigmapi b n (Not p) <=> sigmapi (~b) n p) /\
   (!n b p q. sigmapi b n (p && q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p || q) <=> sigmapi b n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p --> q) <=> sigmapi (~b) n p /\ sigmapi b n q) /\
   (!n b p q. sigmapi b n (p <-> q) <=> (sigmapi b n p /\ sigmapi (~b) n p) /\
                                        (sigmapi b n q /\ sigmapi (~b) n q)) /\
   (!n b x p. sigmapi b n (??x p) <=>
                if b /\ ~(n = 0) \/
                   ?q t. (p = (V x << t && q) \/ p = (V x <<= t && q)) /\
                         ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p) /\
   (!n b x p. sigmapi b n (!!x p) <=>
                if ~b /\ ~(n = 0) \/
                   ?q t. (p = (V x << t --> q) \/ p = (V x <<= t --> q)) /\
                         ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)`,
  ("@binding:Arithmetic/godel.ml:167:4:SIGMAPI_CLAUSES:0", {miz|((((/\) :bool->bool->bool)
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      ((((=) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (False :form))) (T :bool)))))))
 ((((/\) :bool->bool->bool)
   (((!) :(num->bool)->bool)
    (\(n :num).
     (((!) :(bool->bool)->bool)
      (\(b :bool).
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (True :form))) (T :bool)))))))
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(term->bool)->bool)
         (\(s :term).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               ((((===) :term->term->form) (s :term)) (t :term))))
             (T :bool)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       (((!) :(bool->bool)->bool)
        (\(b :bool).
         (((!) :(term->bool)->bool)
          (\(s :term).
           (((!) :(term->bool)->bool)
            (\(t :term).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((((<<) :term->term->form) (s :term)) (t :term))))
              (T :bool)))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        (((!) :(bool->bool)->bool)
         (\(b :bool).
          (((!) :(term->bool)->bool)
           (\(s :term).
            (((!) :(term->bool)->bool)
             (\(t :term).
              ((((=) :bool->bool->bool)
                ((((sigmapi :bool->num->form->bool) (b :bool))
                  (n :num))
                 ((((<<=) :term->term->form) (s :term)) (t :term))))
               (T :bool)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(n :num).
         (((!) :(bool->bool)->bool)
          (\(b :bool).
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((=) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                ((Not :form->form) (p :form))))
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          (((!) :(bool->bool)->bool)
           (\(b :bool).
            (((!) :(form->bool)->bool)
             (\(p :form).
              (((!) :(form->bool)->bool)
               (\(q :form).
                ((((=) :bool->bool->bool)
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num))
                   ((((&&) :form->form->form) (p :form)) (q :form))))
                 ((((/\) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (p :form)))
                  ((((sigmapi :bool->num->form->bool) (b :bool))
                    (n :num)) (q :form)))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           (((!) :(bool->bool)->bool)
            (\(b :bool).
             (((!) :(form->bool)->bool)
              (\(p :form).
               (((!) :(form->bool)->bool)
                (\(q :form).
                 ((((=) :bool->bool->bool)
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num))
                    ((((||) :form->form->form) (p :form)) (q :form))))
                  ((((/\) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (p :form)))
                   ((((sigmapi :bool->num->form->bool) (b :bool))
                     (n :num)) (q :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            (((!) :(bool->bool)->bool)
             (\(b :bool).
              (((!) :(form->bool)->bool)
               (\(p :form).
                (((!) :(form->bool)->bool)
                 (\(q :form).
                  ((((=) :bool->bool->bool)
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num))
                     ((((-->) :form->form->form) (p :form)) (q :form))))
                   ((((/\) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool)
                        (((~) :bool->bool) (b :bool))) (n :num))
                      (p :form)))
                    ((((sigmapi :bool->num->form->bool) (b :bool))
                      (n :num)) (q :form)))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             (((!) :(bool->bool)->bool)
              (\(b :bool).
               (((!) :(form->bool)->bool)
                (\(p :form).
                 (((!) :(form->bool)->bool)
                  (\(q :form).
                   ((((=) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num))
                      ((((<->) :form->form->form) (p :form)) (q :form))))
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((sigmapi :bool->num->form->bool) (b :bool))
                          (n :num)) (p :form)))
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool))) (n :num))
                        (p :form))))
                     ((((/\) :bool->bool->bool)
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (q :form)))
                      ((((sigmapi :bool->num->form->bool)
                         (((~) :bool->bool) (b :bool))) (n :num))
                       (q :form))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              (((!) :(bool->bool)->bool)
               (\(b :bool).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    ((((=) :bool->bool->bool)
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num))
                       (((?? :num->form->form) (x :num)) (p :form))))
                     ((((COND :bool->bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((/\) :bool->bool->bool) (b :bool))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (n :num))
                             ((NUMERAL :num->num) (_0 :num))))))
                         (((?) :(form->bool)->bool)
                          (\(q :form).
                           (((?) :(term->bool)->bool)
                            (\(t :term).
                             ((((/\) :bool->bool->bool)
                               ((((\/) :bool->bool->bool)
                                 ((((=) :form->form->bool) (p :form))
                                  ((((&&) :form->form->form)
                                    ((((<<) :term->term->form)
                                      ((V :num->term) (x :num)))
                                     (t :term))) (q :form))))
                                ((((=) :form->form->bool) (p :form))
                                 ((((&&) :form->form->form)
                                   ((((<<=) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (q :form)))))
                              (((~) :bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (t :term)))))))))))
                       ((((sigmapi :bool->num->form->bool) (b :bool))
                         (n :num)) (p :form)))
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))) (n :num)))
                       ((((sigmapi :bool->num->form->bool)
                          (((~) :bool->bool) (b :bool)))
                         ((((-) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (p :form))))))))))))))
           (((!) :(num->bool)->bool)
            (\(n :num).
             (((!) :(bool->bool)->bool)
              (\(b :bool).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   ((((=) :bool->bool->bool)
                     ((((sigmapi :bool->num->form->bool) (b :bool))
                       (n :num))
                      (((!! :num->form->form) (x :num)) (p :form))))
                    ((((COND :bool->bool->bool->bool)
                       ((((\/) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool) (b :bool)))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool) (n :num))
                            ((NUMERAL :num->num) (_0 :num))))))
                        (((?) :(form->bool)->bool)
                         (\(q :form).
                          (((?) :(term->bool)->bool)
                           (\(t :term).
                            ((((/\) :bool->bool->bool)
                              ((((\/) :bool->bool->bool)
                                ((((=) :form->form->bool) (p :form))
                                 ((((-->) :form->form->form)
                                   ((((<<) :term->term->form)
                                     ((V :num->term) (x :num)))
                                    (t :term))) (q :form))))
                               ((((=) :form->form->bool) (p :form))
                                ((((-->) :form->form->form)
                                  ((((<<=) :term->term->form)
                                    ((V :num->term) (x :num)))
                                   (t :term))) (q :form)))))
                             (((~) :bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (t :term)))))))))))
                      ((((sigmapi :bool->num->form->bool) (b :bool))
                        (n :num)) (p :form)))
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))) (n :num)))
                      ((((sigmapi :bool->num->form->bool)
                         (((~) :bool->bool) (b :bool)))
                        ((((-) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))) (p :form)))))))))))))))))))))))) [1]
proof
  !(b:bool) (n:num).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num) (False:form) =
      (T:bool) [2]
  proof
    let b be bool;
    let n be num;
    (T:bool) = (T:bool) [3] by REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),3;
  !(n:num) (b:bool).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num) (False:form) =
      (T:bool) [4] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(b:bool) (n:num).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num) (True:form) =
      (T:bool) [5]
  proof
    let b be bool;
    let n be num;
    (T:bool) = (T:bool) [6] from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),6;
  !(n:num) (b:bool).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num) (True:form) =
      (T:bool) [7] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),5;
  !(b:bool) (n:num) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) === (t:term)) =
      (T:bool) [8]
  proof
    let b be bool;
    let n be num;
    let s t be term;
    (T:bool) = (T:bool) [9] from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),9;
  !(n:num) (b:bool) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) === (t:term)) =
      (T:bool) [10] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),8;
  !(b:bool) (n:num) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) << (t:term)) =
      (T:bool) [11]
  proof
    let b be bool;
    let n be num;
    let s t be term;
    (T:bool) = (T:bool) [12] from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),12;
  !(n:num) (b:bool) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) << (t:term)) =
      (T:bool) [13] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),11;
  !(b:bool) (n:num) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) <<= (t:term)) =
      (T:bool) [14]
  proof
    let b be bool;
    let n be num;
    let s t be term;
    (T:bool) = (T:bool) [15] from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),15;
  !(n:num) (b:bool) (s:term) (t:term).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((s:term) <<= (t:term)) =
      (T:bool) [16] by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),14;
  !(b:bool) (n:num) (p:form).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((Not:form->form) (p:form)) =
      (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) [17]
  proof
    let b be bool;
    let n be num;
    let p be form;
    (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) =
    (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) [18]
      from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),18;
  !(n:num) (b:bool) (p:form).
      (sigmapi:bool->num->form->bool) (b:bool) (n:num)
      ((Not:form->form) (p:form)) =
      (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),17;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((&&) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [20]
  proof
    let p q be form;
    let b be bool;
    let n be num;
    ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) =
    ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) [21]
      from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),21;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((&&) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),20;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((||) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [23]
  proof
    let p q be form;
    let b be bool;
    let n be num;
    ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) =
    ((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) [24]
      from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),24;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((||) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),23;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((-->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [26]
  proof
    let p q be form;
    let b be bool;
    let n be num;
    ((sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) =
    ((sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form)) [27]
      from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),27;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((-->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form)))
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (q :form)))))))))))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),26;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((<->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form)))
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               (q :form)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (q :form))))))))))))) [29]
  proof
    let p q be form;
    let b be bool;
    let n be num;
    (((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
      (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form)) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
     (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (q:form)) =
    (((sigmapi:bool->num->form->bool) (b:bool) (n:num) (p:form) /\
      (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (p:form)) /\
     (sigmapi:bool->num->form->bool) (b:bool) (n:num) (q:form) /\
     (sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) (q:form)) [30]
      from REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),30;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             ((((<->) :form->form->form) (p :form)) (q :form))))
           ((((/\) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
                (p :form)))
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool))) (n :num)) (p :form))))
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               (q :form)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (q :form))))))))))))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),29;
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (((?? :num->form->form) (x :num)) (p :form))))
           ((((COND :bool->bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool) (b :bool))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num))))))
               (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((&&) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((&&) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (n :num)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((((-) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (p :form))))))))))))) [32]
  proof
    let x n be num;
    let b be bool;
    let p be form;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) (n :num))
       ((NUMERAL :num->num) (_0 :num))))
     ((((=) :bool->bool->bool)
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (b :bool))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form))))))
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (b :bool))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (p :form)))))) [33]
    proof
      assume (n:num) = 0 [34];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),34;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :bool->bool->bool)
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (b :bool))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form))))))
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (b :bool))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (p :form)))))) [35]
    proof
      assume ~((n:num) = 0) [36];
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (T :bool))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((&&) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (T :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (T :bool))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (T :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [37]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),36;
      ((((==>) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(q :form).
          (((?) :(term->bool)->bool)
           (\(t :term).
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((&&) :form->form->form)
                   ((((<<) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form))))
               ((((=) :form->form->bool) (p :form))
                ((((&&) :form->form->form)
                  ((((<<=) :term->term->form)
                    ((V :num->term) (x :num))) (t :term))) (q :form)))))
             (((~) :bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool) (t :term))))))))))
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
          (p :form)))
        ((((COND :bool->bool->bool->bool) (T :bool))
          ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (T :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))))) [38]
      proof
        assume (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((&&) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((&&) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term))))))))) [39];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),36,39;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         (((?) :(form->bool)->bool)
          (\(q :form).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form))))
                ((((=) :form->form->bool) (p :form))
                 ((((&&) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form)))))
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))))))))
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (T :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form))))
        ((((COND :bool->bool->bool->bool) (F :bool))
          ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (T :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))))) [40]
      proof
        assume (((~) :bool->bool)
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((/\) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((=) :form->form->bool) (p :form))
                         ((((&&) :form->form->form)
                           ((((<<) :term->term->form)
                             ((V :num->term) (x :num))) (t :term)))
                          (q :form))))
                       ((((=) :form->form->bool) (p :form))
                        ((((&&) :form->form->form)
                          ((((<<=) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form)))))
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool) (t :term)))))))))) [41];
        (if 2 <= (n:num)
         then (sigmapi:bool->num->form->bool) (T:bool) ((n:num) - 1)
              (p:form)
         else 2 <= (n:num) /\
              (sigmapi:bool->num->form->bool) (F:bool)
              ((n:num) - 1 - 1)
              ((?? :num->form->form) (x:num) (p:form))) =
        (2 <= (n:num) /\
         (sigmapi:bool->num->form->bool) (T:bool) ((n:num) - 1)
         (p:form)) [42]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),36,41;
        ((((=) :bool->bool->bool)
          ((((COND :bool->bool->bool->bool)
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool) (T :bool))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   ((((-) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num) (_0 :num))))))
              (((?) :(form->bool)->bool)
               (\(q :form).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((/\) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((=) :form->form->bool) (p :form))
                       ((((&&) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form))))
                     ((((=) :form->form->bool) (p :form))
                      ((((&&) :form->form->form)
                        ((((<<=) :term->term->form)
                          ((V :num->term) (x :num))) (t :term)))
                       (q :form)))))
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (t :term)))))))))))
            ((((sigmapi :bool->num->form->bool) (T :bool))
              ((((-) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (p :form)))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool)
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (T :bool)))
              ((((-) :num->num->num)
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((?? :num->form->form) (x :num)) (p :form))))))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (T :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))) [43]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "~(n - 1 = 0) <=> 2 <= n")]),36,41,42;
        (sigmapi:bool->num->form->bool) (T:bool) ((n:num) - 1)
        ((?? :num->form->form) (x:num) (p:form)) =
        (2 <= (n:num) /\
         (sigmapi:bool->num->form->bool) (T:bool) ((n:num) - 1)
         (p:form)) [44]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),36,41,43;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),36,41,44;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term))))))))))
          ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool) (T :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term))))))))))
         ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool) (T :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [45]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),36,38,40;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (F :bool))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((&&) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (F :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (F :bool))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (F :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [46]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),36,45;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (b :bool))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((&&) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((?? :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (b :bool))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [47]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),36,37,46;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),36,47;
    ((((=) :bool->bool->bool)
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (b :bool))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((?? :num->form->form) (x :num)) (p :form))))))
     ((((COND :bool->bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool) (b :bool))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num))))))
         (((?) :(form->bool)->bool)
          (\(q :form).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :form->form->bool) (p :form))
                  ((((&&) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form))))
                ((((=) :form->form->bool) (p :form))
                 ((((&&) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form)))))
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))))))))
       ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
        (p :form)))
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (p :form))))) [48]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),33,35;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),48;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (((?? :num->form->form) (x :num)) (p :form))))
           ((((COND :bool->bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool) (b :bool))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num))))))
               (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((&&) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((&&) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (n :num)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((((-) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (p :form))))))))))))) [49]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),32;
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(bool->bool)->bool)
       (\(b :bool).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (((!! :num->form->form) (x :num)) (p :form))))
           ((((COND :bool->bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool) (b :bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num))))))
               (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((-->) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (n :num)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((((-) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (p :form))))))))))))) [50]
  proof
    let x n be num;
    let b be bool;
    let p be form;
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool) (n :num))
       ((NUMERAL :num->num) (_0 :num))))
     ((((=) :bool->bool->bool)
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form))))))
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (p :form)))))) [51]
    proof
      assume (n:num) = 0 [52];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH]),52;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :bool->bool->bool)
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
             (((~) :bool->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num))))))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (n :num))
            ((NUMERAL :num->num) (_0 :num)))))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form))))))
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (p :form)))))) [53]
    proof
      assume ~((n:num) = 0) [54];
      ((((==>) :bool->bool->bool)
        (((?) :(form->bool)->bool)
         (\(q :form).
          (((?) :(term->bool)->bool)
           (\(t :term).
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :form->form->bool) (p :form))
                 ((((-->) :form->form->form)
                   ((((<<) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form))))
               ((((=) :form->form->bool) (p :form))
                ((((-->) :form->form->form)
                  ((((<<=) :term->term->form)
                    ((V :num->term) (x :num))) (t :term))) (q :form)))))
             (((~) :bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool) (t :term))))))))))
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
          (p :form)))
        ((((COND :bool->bool->bool->bool) (T :bool))
          ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (F :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))))) [55]
      proof
        assume (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((-->) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term))))))))) [56];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),54,56;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         (((?) :(form->bool)->bool)
          (\(q :form).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form))))
                ((((=) :form->form->bool) (p :form))
                 ((((-->) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form)))))
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))))))))
       ((((=) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (F :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form))))
        ((((COND :bool->bool->bool->bool) (F :bool))
          ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (F :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))))) [57]
      proof
        assume (((~) :bool->bool)
                (((?) :(form->bool)->bool)
                 (\(q :form).
                  (((?) :(term->bool)->bool)
                   (\(t :term).
                    ((((/\) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((=) :form->form->bool) (p :form))
                         ((((-->) :form->form->form)
                           ((((<<) :term->term->form)
                             ((V :num->term) (x :num))) (t :term)))
                          (q :form))))
                       ((((=) :form->form->bool) (p :form))
                        ((((-->) :form->form->form)
                          ((((<<=) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form)))))
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool) (t :term)))))))))) [58];
        (if 2 <= (n:num)
         then (sigmapi:bool->num->form->bool) (F:bool) ((n:num) - 1)
              (p:form)
         else 2 <= (n:num) /\
              (sigmapi:bool->num->form->bool) (T:bool)
              ((n:num) - 1 - 1)
              ((!! :num->form->form) (x:num) (p:form))) =
        (2 <= (n:num) /\
         (sigmapi:bool->num->form->bool) (F:bool) ((n:num) - 1)
         (p:form)) [59]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),54,58;
        ((((=) :bool->bool->bool)
          ((((COND :bool->bool->bool->bool)
             ((((\/) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool) (F :bool)))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   ((((-) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((NUMERAL :num->num) (_0 :num))))))
              (((?) :(form->bool)->bool)
               (\(q :form).
                (((?) :(term->bool)->bool)
                 (\(t :term).
                  ((((/\) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form))))
                     ((((=) :form->form->bool) (p :form))
                      ((((-->) :form->form->form)
                        ((((<<=) :term->term->form)
                          ((V :num->term) (x :num))) (t :term)))
                       (q :form)))))
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (t :term)))))))))))
            ((((sigmapi :bool->num->form->bool) (F :bool))
              ((((-) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (p :form)))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool)
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((sigmapi :bool->num->form->bool)
               (((~) :bool->bool) (F :bool)))
              ((((-) :num->num->num)
                ((((-) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (((!! :num->form->form) (x :num)) (p :form))))))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            (n :num)))
          ((((sigmapi :bool->num->form->bool) (F :bool))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (p :form)))) [60]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "~(n - 1 = 0) <=> 2 <= n")]),54,58,59;
        (sigmapi:bool->num->form->bool) (F:bool) ((n:num) - 1)
        ((!! :num->form->form) (x:num) (p:form)) =
        (2 <= (n:num) /\
         (sigmapi:bool->num->form->bool) (F:bool) ((n:num) - 1)
         (p:form)) [61]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),54,58,60;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),54,58,61;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term))))))))))
          ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool) (F :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term))))))))))
         ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool) (F :bool))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [62]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),54,55,57;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (((~) :bool->bool) (T :bool)))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((-->) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (T :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (((~) :bool->bool) (T :bool)))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (T :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (T :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [63]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),54,62;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (((~) :bool->bool) (F :bool)))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((-->) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (F :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (((~) :bool->bool) (F :bool)))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (F :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (F :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [64]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),54;
      ((((=) :bool->bool->bool)
        ((((COND :bool->bool->bool->bool)
           ((((\/) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
            (((?) :(form->bool)->bool)
             (\(q :form).
              (((?) :(term->bool)->bool)
               (\(t :term).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((=) :form->form->bool) (p :form))
                     ((((-->) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term) (x :num))) (t :term)))
                      (q :form))))
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<=) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form)))))
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) (t :term)))))))))))
          ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
           (p :form)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((!! :num->form->form) (x :num)) (p :form)))))
       ((((COND :bool->bool->bool->bool)
          ((((\/) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
           (((?) :(form->bool)->bool)
            (\(q :form).
             (((?) :(term->bool)->bool)
              (\(t :term).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((=) :form->form->bool) (p :form))
                    ((((-->) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term) (x :num))) (t :term)))
                     (q :form))))
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<=) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) (t :term)))))))))))
         ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
          (p :form)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (n :num)))
         ((((sigmapi :bool->num->form->bool)
            (((~) :bool->bool) (b :bool)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (p :form))))) [65]
        by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),54,63,64;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ARITH]),54,65;
    ((((=) :bool->bool->bool)
      ((((COND :bool->bool->bool->bool)
         ((((\/) :bool->bool->bool)
           ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num))))))
          (((?) :(form->bool)->bool)
           (\(q :form).
            (((?) :(term->bool)->bool)
             (\(t :term).
              ((((/\) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  ((((=) :form->form->bool) (p :form))
                   ((((-->) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term) (x :num))) (t :term)))
                    (q :form))))
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<=) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form)))))
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))))))))
        ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
         (p :form)))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (n :num))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((sigmapi :bool->num->form->bool)
           (((~) :bool->bool) (b :bool)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((!! :num->form->form) (x :num)) (p :form))))))
     ((((COND :bool->bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((((/\) :bool->bool->bool) (((~) :bool->bool) (b :bool)))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num))))))
         (((?) :(form->bool)->bool)
          (\(q :form).
           (((?) :(term->bool)->bool)
            (\(t :term).
             ((((/\) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 ((((=) :form->form->bool) (p :form))
                  ((((-->) :form->form->form)
                    ((((<<) :term->term->form)
                      ((V :num->term) (x :num))) (t :term))) (q :form))))
                ((((=) :form->form->bool) (p :form))
                 ((((-->) :form->form->form)
                   ((((<<=) :term->term->form)
                     ((V :num->term) (x :num))) (t :term))) (q :form)))))
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))))))))
       ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
        (p :form)))
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
       ((((sigmapi :bool->num->form->bool)
          (((~) :bool->bool) (b :bool)))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (p :form))))) [66]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),51,53;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [SIGMAPI_CLAUSES_CODE]),66;
  (((!) :(num->bool)->bool)
   (\(n :num).
    (((!) :(bool->bool)->bool)
     (\(b :bool).
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((=) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (((!! :num->form->form) (x :num)) (p :form))))
           ((((COND :bool->bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((~) :bool->bool) (b :bool)))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num))))))
               (((?) :(form->bool)->bool)
                (\(q :form).
                 (((?) :(term->bool)->bool)
                  (\(t :term).
                   ((((/\) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((=) :form->form->bool) (p :form))
                        ((((-->) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term) (x :num))) (t :term)))
                         (q :form))))
                      ((((=) :form->form->bool) (p :form))
                       ((((-->) :form->form->form)
                         ((((<<=) :term->term->form)
                           ((V :num->term) (x :num))) (t :term)))
                        (q :form)))))
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (t :term)))))))))))
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((/\) :bool->bool->bool)
              ((((<=) :num->num->bool)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
               (n :num)))
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool)))
               ((((-) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (p :form))))))))))))) [67]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),50;
qed
  by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),4,7,10,13,16,19,22,25,28,31,49,67;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that it respects substitution.                                       *)
(* ------------------------------------------------------------------------- *)

let SIGMAPI_FORMSUBST = Miz3_inline.prove
 (`!p v n b. sigmapi b n p ==> sigmapi b n (formsubst v p)`,
  ("@binding:Arithmetic/godel.ml:205:4:SIGMAPI_FORMSUBST:0", {miz|!p v n b. sigmapi b n p ==> sigmapi b n (formsubst v p) [1]
proof
  !p x.
      ((!v n b. sigmapi b n p ==> sigmapi b n (formsubst v p))
       ==> (!v n b.
                (if ~b /\ ~(n = 0) \/
                    (?q t.
                         (p = V x << t --> q \/ p = V x <<= t --> q) /\
                         ~(x IN FVT t))
                 then sigmapi b n p
                 else 2 <= n /\ sigmapi (~b) (n - 1) p)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (!! x p) /\ x IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((x |-> V x) v) p))
                          else x) in
                     !! z (formsubst ((x |-> V z) v) p)))) /\
      ((!v n b. sigmapi b n p ==> sigmapi b n (formsubst v p))
       ==> (!v n b.
                (if b /\ ~(n = 0) \/
                    (?q t.
                         (p = V x << t && q \/ p = V x <<= t && q) /\
                         ~(x IN FVT t))
                 then sigmapi b n p
                 else 2 <= n /\ sigmapi (~b) (n - 1) p)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (?? x p) /\ x IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((x |-> V x) v) p))
                          else x) in
                     ?? z (formsubst ((x |-> V z) v) p)))) [2]
  proof
    let p be form;
    let x be num;
    (!v n b. sigmapi b n p ==> sigmapi b n (formsubst v p))
    ==> (!v n b.
    (if ~b /\ ~(n = 0) \/
       (?q t.
            (p = V x << t --> q \/ p = V x <<= t --> q) /\
            ~(x IN FVT t))
     then sigmapi b n p
     else 2 <= n /\ sigmapi (~b) (n - 1) p)
    ==> sigmapi b n
       (let z =
            (if ?y. y IN FV (!! x p) /\ x IN FVT (v y)
             then VARIANT (FV (formsubst ((x |-> V x) v) p))
             else x) in
        !! z (formsubst ((x |-> V z) v) p))) /\
    (!v n b.
    (if b /\ ~(n = 0) \/
       (?q t.
            (p = V x << t && q \/ p = V x <<= t && q) /\ ~(x IN FVT t))
     then sigmapi b n p
     else 2 <= n /\ sigmapi (~b) (n - 1) p)
    ==> sigmapi b n
       (let z =
            (if ?y. y IN FV (?? x p) /\ x IN FVT (v y)
             then VARIANT (FV (formsubst ((x |-> V x) v) p))
             else x) in
        ?? z (formsubst ((x |-> V z) v) p))) [3]
    proof
      assume !v n b. sigmapi b n p ==> sigmapi b n (formsubst v p) [4];
      !b n i.
          ((if ~b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t --> q \/ p = V x <<= t --> q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n
               (let z =
                    (if ?y. y IN FV (!! x p) /\ x IN FVT (i y)
                     then VARIANT (FV (formsubst ((x |-> V x) i) p))
                     else x) in
                !! z (formsubst ((x |-> V z) i) p))) /\
          ((if b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t && q \/ p = V x <<= t && q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n
               (let z =
                    (if ?y. y IN FV (?? x p) /\ x IN FVT (i y)
                     then VARIANT (FV (formsubst ((x |-> V x) i) p))
                     else x) in
                ?? z (formsubst ((x |-> V z) i) p))) [5]
      proof
        let b be bool;
        let n be num;
        let i be num->term;
        !z.
            (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
             then VARIANT (FV (formsubst ((x |-> V x) i) p))
             else x) =
            z
            ==> ((if ~b /\ ~(n = 0) \/
                     (?q t.
                          (p = V x << t --> q \/ p = V x <<= t --> q) /\
                          ~(x IN FVT t))
                  then sigmapi b n p
                  else 2 <= n /\ sigmapi (~b) (n - 1) p)
                 ==> sigmapi b n
                     (let z = z in !! z (formsubst ((x |-> V z) i) p))) /\
                ((if b /\ ~(n = 0) \/
                     (?q t.
                          (p = V x << t && q \/ p = V x <<= t && q) /\
                          ~(x IN FVT t))
                  then sigmapi b n p
                  else 2 <= n /\ sigmapi (~b) (n - 1) p)
                 ==> sigmapi b n (?? z (formsubst ((x |-> V z) i) p))) [6]
        proof
          let z be num;
          assume (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                  then VARIANT (FV (formsubst ((x |-> V x) i) p))
                  else x) =
                 z [7];
          !t q.
              ~(x IN FVT t)
              ==> p = V x << t --> q
              ==> (?q t.
                       (formsubst ((x |-> V z) i) p = V z << t --> q \/
                        formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                       ~(z IN FVT t)) [8]
          proof
            let t be term;
            let q be form;
            assume ~(x IN FVT t) [9];
            assume p = V x << t --> q [10];
            !y. ~(y IN FVT t /\ z IN FVT ((x |-> V z) i y)) [11]
            proof
              let y be num;
              ~(y = x) ==> ~(y IN FVT t /\ z IN FVT (i y)) [12]
              proof
                assume ~(y = x) [13];
                y IN FVT t ==> z IN FVT (i y) ==> F [14]
                proof
                  assume y IN FVT t [15];
                  y IN FVT t
                  ==> ~(y = x)
                  ==> ~(x IN FVT t)
                  ==> (!v n b.
                           sigmapi b n (V x << t --> q)
                           ==> sigmapi b n
                               (formsubst v (V x << t --> q)))
                  ==> (if ?y.
                              y IN FV (V x << t --> q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x << t --> q)))
                       else x) IN
                      FVT (i y)
                  ==> F [16]
                  proof
                    assume y IN FVT t [17];
                    assume ~(y = x) [18];
                    assume ~(x IN FVT t) [19];
                    assume !v n b.
                               sigmapi b n (V x << t --> q)
                               ==> sigmapi b n
                                   (formsubst v (V x << t --> q)) [20];
                    (?y.
                         (~(y = x) /\ y IN FVT t \/
                          ~(y = x) /\ y IN FV q) /\
                         x IN FVT (i y))
                    ==> ~(VARIANT
                          (FV
                          (formsubst ((x |-> V x) i) (V x << t --> q))) IN
                          FVT (i y)) [21]
                    proof
                      assume ?y.
                                 (~(y = x) /\ y IN FVT t \/
                                  ~(y = x) /\ y IN FV q) /\
                                 x IN FVT (i y) [22];
                      !u.
                          u IN FVT (i y)
                          ==> (?y.
                                   y IN
                                   (FVT (V x) UNION FVT t) UNION FV q /\
                                   u IN FVT ((x |-> V x) i y)) [23]
                      proof
                        let u be num;
                        u IN FVT (i y)
                        ==> (?y.
                                 y IN
                                 (FVT (V x) UNION FVT t) UNION FV q /\
                                 u IN FVT ((x |-> V x) i y)) [24]
                        proof
                          assume u IN FVT (i y) [25];
                          y IN (FVT (V x) UNION FVT t) UNION FV q /\
                          u IN FVT ((x |-> V x) i y) [26]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; IN_UNION]),20,19,18,17,22,25;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num")),20,19,18,17,22,25,26;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),20,19,18,17,22,24;
                      !u.
                          ~(u IN
                            FV
                            (formsubst ((x |-> V x) i)
                            (V x << t --> q)))
                          ==> ~(u IN FVT (i y)) [27]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM; FORMSUBST_FV; IN_ELIM_THM; FV]),20,19,18,17,22,23;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let t = lhand (rand w) in\n     then_ (MP_TAC (SPEC (rand (rand t)) VARIANT_THM))\n       (SPEC_TAC (t, (parse_term \"u:num\"))))"),20,19,18,17,22,27;
                    ~((if ?y.
                              (~(y = x) /\ y IN FVT t \/
                               ~(y = x) /\ y IN FV q) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x << t --> q)))
                       else x) IN
                      FVT (i y)) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),20,19,18,17,21;
                    ~((if ?y.
                              ((y = x \/ y IN FVT t \/ y IN FV q) /\
                               ~(y = x)) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x << t --> q)))
                       else x) IN
                      FVT (i y)) [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(a \\/ b \\/ c) /\\ ~a <=> ~a /\\ b \\/ ~a /\\ c")]),20,19,18,17,28;
                    ~((if ?y.
                              y IN
                              (({x} UNION FVT t) UNION FV q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x << t --> q)))
                       else x) IN
                      FVT (i y)) [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_UNION; IN_SING; GSYM DISJ_ASSOC]),20,19,18,17,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FV; FVT]),20,19,18,17,30;
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) IN
                  FVT (i y)
                  ==> F [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),4,10,9,13,15,16;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [SYM th])),4,7,10,9,13,15,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,10,9,13,14;
              ~(y IN FVT t /\ z IN FVT (if y = x then V z else i y)) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ASM_MESON_TAC []; ALL_TAC]),4,7,10,9,12;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,7,10,9,32;
            ~(z IN FVT (termsubst ((x |-> V z) i) t)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_FVT; IN_ELIM_THM; NOT_EXISTS_THM]),4,7,10,9,11;
            ?q' t'.
                termsubst ((x |-> V z) i) t = t' /\
                formsubst ((x |-> V z) i) q = q' /\
                (x |-> V z) i x = V z /\
                ~(z IN FVT t') [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; termsubst; VALMOD_BASIC]),4,7,10,9,33;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "((a /\\ b) /\\ c) /\\ d <=> b /\\ c /\\ a /\\ d")]),4,7,10,9,34;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q' \/
                 (x |-> V z) i x << termsubst ((x |-> V z) i) t =
                 V z <<= t' /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [form_DISTINCT]),4,7,10,9,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [formsubst; form_INJ; termsubst]),4,7,10,9,36;
          !t q.
              ~(x IN FVT t)
              ==> p = V x <<= t --> q
              ==> (?q t.
                       (formsubst ((x |-> V z) i) p = V z << t --> q \/
                        formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                       ~(z IN FVT t)) [37]
          proof
            let t be term;
            let q be form;
            assume ~(x IN FVT t) [38];
            assume p = V x <<= t --> q [39];
            !y. ~(y IN FVT t /\ z IN FVT ((x |-> V z) i y)) [40]
            proof
              let y be num;
              ~(y = x) ==> ~(y IN FVT t /\ z IN FVT (i y)) [41]
              proof
                assume ~(y = x) [42];
                y IN FVT t ==> z IN FVT (i y) ==> F [43]
                proof
                  assume y IN FVT t [44];
                  y IN FVT t
                  ==> ~(y = x)
                  ==> ~(x IN FVT t)
                  ==> (!v n b.
                           sigmapi b n (V x <<= t --> q)
                           ==> sigmapi b n
                               (formsubst v (V x <<= t --> q)))
                  ==> (if ?y.
                              y IN FV (V x <<= t --> q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t --> q)))
                       else x) IN
                      FVT (i y)
                  ==> F [45]
                  proof
                    assume y IN FVT t [46];
                    assume ~(y = x) [47];
                    assume ~(x IN FVT t) [48];
                    assume !v n b.
                               sigmapi b n (V x <<= t --> q)
                               ==> sigmapi b n
                                   (formsubst v (V x <<= t --> q)) [49];
                    (?y.
                         (~(y = x) /\ y IN FVT t \/
                          ~(y = x) /\ y IN FV q) /\
                         x IN FVT (i y))
                    ==> ~(VARIANT
                          (FV
                          (formsubst ((x |-> V x) i) (V x <<= t --> q))) IN
                          FVT (i y)) [50]
                    proof
                      assume ?y.
                                 (~(y = x) /\ y IN FVT t \/
                                  ~(y = x) /\ y IN FV q) /\
                                 x IN FVT (i y) [51];
                      !u.
                          u IN FVT (i y)
                          ==> (?y.
                                   y IN
                                   (FVT (V x) UNION FVT t) UNION FV q /\
                                   u IN FVT ((x |-> V x) i y)) [52]
                      proof
                        let u be num;
                        u IN FVT (i y)
                        ==> (?y.
                                 y IN
                                 (FVT (V x) UNION FVT t) UNION FV q /\
                                 u IN FVT ((x |-> V x) i y)) [53]
                        proof
                          assume u IN FVT (i y) [54];
                          y IN (FVT (V x) UNION FVT t) UNION FV q /\
                          u IN FVT ((x |-> V x) i y) [55]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; IN_UNION]),49,48,47,46,51,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num")),49,48,47,46,51,54,55;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),49,48,47,46,51,53;
                      !u.
                          ~(u IN
                            FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t --> q)))
                          ==> ~(u IN FVT (i y)) [56]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM; FORMSUBST_FV; IN_ELIM_THM; FV]),49,48,47,46,51,52;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let t = lhand (rand w) in\n     then_ (MP_TAC (SPEC (rand (rand t)) VARIANT_THM))\n       (SPEC_TAC (t, (parse_term \"u:num\"))))"),49,48,47,46,51,56;
                    ~((if ?y.
                              (~(y = x) /\ y IN FVT t \/
                               ~(y = x) /\ y IN FV q) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t --> q)))
                       else x) IN
                      FVT (i y)) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),49,48,47,46,50;
                    ~((if ?y.
                              ((y = x \/ y IN FVT t \/ y IN FV q) /\
                               ~(y = x)) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t --> q)))
                       else x) IN
                      FVT (i y)) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(a \\/ b \\/ c) /\\ ~a <=> ~a /\\ b \\/ ~a /\\ c")]),49,48,47,46,57;
                    ~((if ?y.
                              y IN
                              (({x} UNION FVT t) UNION FV q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t --> q)))
                       else x) IN
                      FVT (i y)) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_UNION; IN_SING; GSYM DISJ_ASSOC]),49,48,47,46,58;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FV; FVT]),49,48,47,46,59;
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) IN
                  FVT (i y)
                  ==> F [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),4,39,38,42,44,45;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [SYM th])),4,7,39,38,42,44,60;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,39,38,42,43;
              ~(y IN FVT t /\ z IN FVT (if y = x then V z else i y)) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ASM_MESON_TAC []; ALL_TAC]),4,7,39,38,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,7,39,38,61;
            ~(z IN FVT (termsubst ((x |-> V z) i) t)) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_FVT; IN_ELIM_THM; NOT_EXISTS_THM]),4,7,39,38,40;
            ?q' t'.
                termsubst ((x |-> V z) i) t = t' /\
                formsubst ((x |-> V z) i) q = q' /\
                (x |-> V z) i x = V z /\
                ~(z IN FVT t') [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; termsubst; VALMOD_BASIC]),4,7,39,38,62;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [64]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "((a /\\ b) /\\ c) /\\ d <=> b /\\ c /\\ a /\\ d")]),4,7,39,38,63;
            ?q' t'.
                ((x |-> V z) i x <<= termsubst ((x |-> V z) i) t =
                 V z << t' /\
                 formsubst ((x |-> V z) i) q = q' \/
                 ((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [form_DISTINCT]),4,7,39,38,64;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [formsubst; form_INJ; termsubst]),4,7,39,38,65;
          (?q t.
               (p = V x << t --> q \/ p = V x <<= t --> q) /\
               ~(x IN FVT t))
          ==> (?q t.
                   (formsubst ((x |-> V z) i) p = V z << t --> q \/
                    formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                   ~(z IN FVT t)) [66]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,7,8,37;
          ((?q t.
                (p = V x << t --> q \/ p = V x <<= t --> q) /\
                ~(x IN FVT t))
           ==> (?q t.
                    (formsubst ((x |-> V z) i) p = V z << t --> q \/
                     formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                    ~(z IN FVT t))) /\
          (sigmapi b n p ==> sigmapi b n (formsubst ((x |-> V z) i) p)) /\
          (2 <= n /\ sigmapi (~b) (n - 1) p
           ==> 2 <= n /\
               sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) /\
          (2 <= n /\ sigmapi (~b) (n - 1) p ==> sigmapi b n p) [67]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SIGMAPI_MONO_LEMMA; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),4,7,66;
          (if ?q t.
                  (p = V x << t --> q \/ p = V x <<= t --> q) /\
                  ~(x IN FVT t)
           then sigmapi b n p
           else 2 <= n /\ sigmapi (~b) (n - 1) p)
          ==> (if ?q t.
                      (formsubst ((x |-> V z) i) p = V z << t --> q \/
                       formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                      ~(z IN FVT t)
               then sigmapi b n (formsubst ((x |-> V z) i) p)
               else 2 <= n /\
                    sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) [68]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> p') /\\ (x ==> x') /\\ (y ==> y') /\\ (y ==> x)\n    ==> (if p then x else y) ==> (if p' then x' else y')"))),4,7,67;
          b \/ n = 0
          ==> (if ?q t.
                      (p = V x << t --> q \/ p = V x <<= t --> q) /\
                      ~(x IN FVT t)
               then sigmapi b n p
               else 2 <= n /\ sigmapi (~b) (n - 1) p)
          ==> (if ?q t.
                      (formsubst ((x |-> V z) i) p = V z << t --> q \/
                       formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                      ~(z IN FVT t)
               then sigmapi b n (formsubst ((x |-> V z) i) p)
               else 2 <= n /\
                    sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) [69]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,7,68;
          !t q.
              ~(x IN FVT t)
              ==> p = V x << t && q
              ==> (?q t.
                       (formsubst ((x |-> V z) i) p = V z << t && q \/
                        formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                       ~(z IN FVT t)) [70]
          proof
            let t be term;
            let q be form;
            assume ~(x IN FVT t) [71];
            assume p = V x << t && q [72];
            !y. ~(y IN FVT t /\ z IN FVT ((x |-> V z) i y)) [73]
            proof
              let y be num;
              ~(y = x) ==> ~(y IN FVT t /\ z IN FVT (i y)) [74]
              proof
                assume ~(y = x) [75];
                y IN FVT t ==> z IN FVT (i y) ==> F [76]
                proof
                  assume y IN FVT t [77];
                  y IN FVT t
                  ==> ~(y = x)
                  ==> ~(x IN FVT t)
                  ==> (!v n b.
                           sigmapi b n (V x << t && q)
                           ==> sigmapi b n
                               (formsubst v (V x << t && q)))
                  ==> (if ?y.
                              y IN FV (V x << t && q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i) (V x << t && q)))
                       else x) IN
                      FVT (i y)
                  ==> F [78]
                  proof
                    assume y IN FVT t [79];
                    assume ~(y = x) [80];
                    assume ~(x IN FVT t) [81];
                    assume !v n b.
                               sigmapi b n (V x << t && q)
                               ==> sigmapi b n
                                   (formsubst v (V x << t && q)) [82];
                    (?y.
                         (~(y = x) /\ y IN FVT t \/
                          ~(y = x) /\ y IN FV q) /\
                         x IN FVT (i y))
                    ==> ~(VARIANT
                          (FV
                          (formsubst ((x |-> V x) i) (V x << t && q))) IN
                          FVT (i y)) [83]
                    proof
                      assume ?y.
                                 (~(y = x) /\ y IN FVT t \/
                                  ~(y = x) /\ y IN FV q) /\
                                 x IN FVT (i y) [84];
                      !u.
                          u IN FVT (i y)
                          ==> (?y.
                                   y IN
                                   (FVT (V x) UNION FVT t) UNION FV q /\
                                   u IN FVT ((x |-> V x) i y)) [85]
                      proof
                        let u be num;
                        u IN FVT (i y)
                        ==> (?y.
                                 y IN
                                 (FVT (V x) UNION FVT t) UNION FV q /\
                                 u IN FVT ((x |-> V x) i y)) [86]
                        proof
                          assume u IN FVT (i y) [87];
                          y IN (FVT (V x) UNION FVT t) UNION FV q /\
                          u IN FVT ((x |-> V x) i y) [88]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; IN_UNION]),82,81,80,79,84,87;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num")),82,81,80,79,84,87,88;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),82,81,80,79,84,86;
                      !u.
                          ~(u IN
                            FV
                            (formsubst ((x |-> V x) i) (V x << t && q)))
                          ==> ~(u IN FVT (i y)) [89]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM; FORMSUBST_FV; IN_ELIM_THM; FV]),82,81,80,79,84,85;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let t = lhand (rand w) in\n     then_ (MP_TAC (SPEC (rand (rand t)) VARIANT_THM))\n       (SPEC_TAC (t, (parse_term \"u:num\"))))"),82,81,80,79,84,89;
                    ~((if ?y.
                              (~(y = x) /\ y IN FVT t \/
                               ~(y = x) /\ y IN FV q) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i) (V x << t && q)))
                       else x) IN
                      FVT (i y)) [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),82,81,80,79,83;
                    ~((if ?y.
                              ((y = x \/ y IN FVT t \/ y IN FV q) /\
                               ~(y = x)) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i) (V x << t && q)))
                       else x) IN
                      FVT (i y)) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(a \\/ b \\/ c) /\\ ~a <=> ~a /\\ b \\/ ~a /\\ c")]),82,81,80,79,90;
                    ~((if ?y.
                              y IN
                              (({x} UNION FVT t) UNION FV q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i) (V x << t && q)))
                       else x) IN
                      FVT (i y)) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_UNION; IN_SING; GSYM DISJ_ASSOC]),82,81,80,79,91;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FV; FVT]),82,81,80,79,92;
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) IN
                  FVT (i y)
                  ==> F [93]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),4,72,71,75,77,78;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [SYM th])),4,7,72,71,75,77,93;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,72,71,75,76;
              ~(y IN FVT t /\ z IN FVT (if y = x then V z else i y)) [94]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ASM_MESON_TAC []; ALL_TAC]),4,7,72,71,74;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,7,72,71,94;
            ~(z IN FVT (termsubst ((x |-> V z) i) t)) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_FVT; IN_ELIM_THM; NOT_EXISTS_THM]),4,7,72,71,73;
            ?q' t'.
                termsubst ((x |-> V z) i) t = t' /\
                formsubst ((x |-> V z) i) q = q' /\
                (x |-> V z) i x = V z /\
                ~(z IN FVT t') [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; termsubst; VALMOD_BASIC]),4,7,72,71,95;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [97]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "((a /\\ b) /\\ c) /\\ d <=> b /\\ c /\\ a /\\ d")]),4,7,72,71,96;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q' \/
                 (x |-> V z) i x << termsubst ((x |-> V z) i) t =
                 V z <<= t' /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [form_DISTINCT]),4,7,72,71,97;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [formsubst; form_INJ; termsubst]),4,7,72,71,98;
          !t q.
              ~(x IN FVT t)
              ==> p = V x <<= t && q
              ==> (?q t.
                       (formsubst ((x |-> V z) i) p = V z << t && q \/
                        formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                       ~(z IN FVT t)) [99]
          proof
            let t be term;
            let q be form;
            assume ~(x IN FVT t) [100];
            assume p = V x <<= t && q [101];
            !y. ~(y IN FVT t /\ z IN FVT ((x |-> V z) i y)) [102]
            proof
              let y be num;
              ~(y = x) ==> ~(y IN FVT t /\ z IN FVT (i y)) [103]
              proof
                assume ~(y = x) [104];
                y IN FVT t ==> z IN FVT (i y) ==> F [105]
                proof
                  assume y IN FVT t [106];
                  y IN FVT t
                  ==> ~(y = x)
                  ==> ~(x IN FVT t)
                  ==> (!v n b.
                           sigmapi b n (V x <<= t && q)
                           ==> sigmapi b n
                               (formsubst v (V x <<= t && q)))
                  ==> (if ?y.
                              y IN FV (V x <<= t && q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t && q)))
                       else x) IN
                      FVT (i y)
                  ==> F [107]
                  proof
                    assume y IN FVT t [108];
                    assume ~(y = x) [109];
                    assume ~(x IN FVT t) [110];
                    assume !v n b.
                               sigmapi b n (V x <<= t && q)
                               ==> sigmapi b n
                                   (formsubst v (V x <<= t && q)) [111];
                    (?y.
                         (~(y = x) /\ y IN FVT t \/
                          ~(y = x) /\ y IN FV q) /\
                         x IN FVT (i y))
                    ==> ~(VARIANT
                          (FV
                          (formsubst ((x |-> V x) i) (V x <<= t && q))) IN
                          FVT (i y)) [112]
                    proof
                      assume ?y.
                                 (~(y = x) /\ y IN FVT t \/
                                  ~(y = x) /\ y IN FV q) /\
                                 x IN FVT (i y) [113];
                      !u.
                          u IN FVT (i y)
                          ==> (?y.
                                   y IN
                                   (FVT (V x) UNION FVT t) UNION FV q /\
                                   u IN FVT ((x |-> V x) i y)) [114]
                      proof
                        let u be num;
                        u IN FVT (i y)
                        ==> (?y.
                                 y IN
                                 (FVT (V x) UNION FVT t) UNION FV q /\
                                 u IN FVT ((x |-> V x) i y)) [115]
                        proof
                          assume u IN FVT (i y) [116];
                          y IN (FVT (V x) UNION FVT t) UNION FV q /\
                          u IN FVT ((x |-> V x) i y) [117]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; IN_UNION]),111,110,109,108,113,116;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:num")),111,110,109,108,113,116,117;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),111,110,109,108,113,115;
                      !u.
                          ~(u IN
                            FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t && q)))
                          ==> ~(u IN FVT (i y)) [118]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM; FORMSUBST_FV; IN_ELIM_THM; FV]),111,110,109,108,113,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let t = lhand (rand w) in\n     then_ (MP_TAC (SPEC (rand (rand t)) VARIANT_THM))\n       (SPEC_TAC (t, (parse_term \"u:num\"))))"),111,110,109,108,113,118;
                    ~((if ?y.
                              (~(y = x) /\ y IN FVT t \/
                               ~(y = x) /\ y IN FV q) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t && q)))
                       else x) IN
                      FVT (i y)) [119]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ALL_TAC; ASM_MESON_TAC []]),111,110,109,108,112;
                    ~((if ?y.
                              ((y = x \/ y IN FVT t \/ y IN FV q) /\
                               ~(y = x)) /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t && q)))
                       else x) IN
                      FVT (i y)) [120]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "(a \\/ b \\/ c) /\\ ~a <=> ~a /\\ b \\/ ~a /\\ c")]),111,110,109,108,119;
                    ~((if ?y.
                              y IN
                              (({x} UNION FVT t) UNION FV q) DELETE x /\
                              x IN FVT (i y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) i)
                            (V x <<= t && q)))
                       else x) IN
                      FVT (i y)) [121]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_UNION; IN_SING; GSYM DISJ_ASSOC]),111,110,109,108,120;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FV; FVT]),111,110,109,108,121;
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) IN
                  FVT (i y)
                  ==> F [122]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),4,101,100,104,106,107;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC (funpow 2 LAND_CONV) [SYM th])),4,7,101,100,104,106,122;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,7,101,100,104,105;
              ~(y IN FVT t /\ z IN FVT (if y = x then V z else i y)) [123]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (thenl_ COND_CASES_TAC [ASM_MESON_TAC []; ALL_TAC]),4,7,101,100,103;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,7,101,100,123;
            ~(z IN FVT (termsubst ((x |-> V z) i) t)) [124]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TERMSUBST_FVT; IN_ELIM_THM; NOT_EXISTS_THM]),4,7,101,100,102;
            ?q' t'.
                termsubst ((x |-> V z) i) t = t' /\
                formsubst ((x |-> V z) i) q = q' /\
                (x |-> V z) i x = V z /\
                ~(z IN FVT t') [125]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1; termsubst; VALMOD_BASIC]),4,7,101,100,124;
            ?q' t'.
                (((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [126]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "((a /\\ b) /\\ c) /\\ d <=> b /\\ c /\\ a /\\ d")]),4,7,101,100,125;
            ?q' t'.
                ((x |-> V z) i x <<= termsubst ((x |-> V z) i) t =
                 V z << t' /\
                 formsubst ((x |-> V z) i) q = q' \/
                 ((x |-> V z) i x = V z /\
                  termsubst ((x |-> V z) i) t = t') /\
                 formsubst ((x |-> V z) i) q = q') /\
                ~(z IN FVT t') [127]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [form_DISTINCT]),4,7,101,100,126;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [formsubst; form_INJ; termsubst]),4,7,101,100,127;
          (?q t.
               (p = V x << t && q \/ p = V x <<= t && q) /\
               ~(x IN FVT t))
          ==> (?q t.
                   (formsubst ((x |-> V z) i) p = V z << t && q \/
                    formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                   ~(z IN FVT t)) [128]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,7,70,99;
          ((?q t.
                (p = V x << t && q \/ p = V x <<= t && q) /\
                ~(x IN FVT t))
           ==> (?q t.
                    (formsubst ((x |-> V z) i) p = V z << t && q \/
                     formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                    ~(z IN FVT t))) /\
          (sigmapi b n p ==> sigmapi b n (formsubst ((x |-> V z) i) p)) /\
          (2 <= n /\ sigmapi (~b) (n - 1) p
           ==> 2 <= n /\
               sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) /\
          (2 <= n /\ sigmapi (~b) (n - 1) p ==> sigmapi b n p) [129]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [SIGMAPI_MONO_LEMMA; ARITH_RULE (parse_term "2 <= n ==> ~(n = 0)")]),4,7,128;
          (if ?q t.
                  (p = V x << t && q \/ p = V x <<= t && q) /\
                  ~(x IN FVT t)
           then sigmapi b n p
           else 2 <= n /\ sigmapi (~b) (n - 1) p)
          ==> (if ?q t.
                      (formsubst ((x |-> V z) i) p = V z << t && q \/
                       formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                      ~(z IN FVT t)
               then sigmapi b n (formsubst ((x |-> V z) i) p)
               else 2 <= n /\
                    sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) [130]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> p') /\\ (x ==> x') /\\ (y ==> y') /\\ (y ==> x)\n    ==> (if p then x else y) ==> (if p' then x' else y')"))),4,7,129;
          ~b \/ n = 0
          ==> (if ?q t.
                      (p = V x << t && q \/ p = V x <<= t && q) /\
                      ~(x IN FVT t)
               then sigmapi b n p
               else 2 <= n /\ sigmapi (~b) (n - 1) p)
          ==> (if ?q t.
                      (formsubst ((x |-> V z) i) p = V z << t && q \/
                       formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                      ~(z IN FVT t)
               then sigmapi b n (formsubst ((x |-> V z) i) p)
               else 2 <= n /\
                    sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p)) [131]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,7,130;
          (b \/ n = 0
           ==> (if ?q t.
                       (p = V x << t --> q \/ p = V x <<= t --> q) /\
                       ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ?q t.
                       (formsubst ((x |-> V z) i) p = V z << t --> q \/
                        formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                       ~(z IN FVT t)
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) /\
          (~b \/ n = 0
           ==> (if ?q t.
                       (p = V x << t && q \/ p = V x <<= t && q) /\
                       ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ?q t.
                       (formsubst ((x |-> V z) i) p = V z << t && q \/
                        formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                       ~(z IN FVT t)
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) [132]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,7,69,131;
          (~(~b /\ ~(n = 0))
           ==> (if ?q t.
                       (p = V x << t --> q \/ p = V x <<= t --> q) /\
                       ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ?q t.
                       (formsubst ((x |-> V z) i) p = V z << t --> q \/
                        formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                       ~(z IN FVT t)
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) /\
          (~(b /\ ~(n = 0))
           ==> (if ?q t.
                       (p = V x << t && q \/ p = V x <<= t && q) /\
                       ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ?q t.
                       (formsubst ((x |-> V z) i) p = V z << t && q \/
                        formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                       ~(z IN FVT t)
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) [133]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),4,7,132;
          (((~b /\ ~(n = 0)) /\ sigmapi b n p
            ==> sigmapi b n (formsubst ((x |-> V z) i) p)) /\
           (~(~b /\ ~(n = 0))
            ==> (if ?q t.
                        (p = V x << t --> q \/ p = V x <<= t --> q) /\
                        ~(x IN FVT t)
                 then sigmapi b n p
                 else 2 <= n /\ sigmapi (~b) (n - 1) p)
            ==> (if ?q t.
                        (formsubst ((x |-> V z) i) p = V z << t --> q \/
                         formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                        ~(z IN FVT t)
                 then sigmapi b n (formsubst ((x |-> V z) i) p)
                 else 2 <= n /\
                      sigmapi (~b) (n - 1)
                      (formsubst ((x |-> V z) i) p)))) /\
          ((b /\ ~(n = 0)) /\ sigmapi b n p
           ==> sigmapi b n (formsubst ((x |-> V z) i) p)) /\
          (~(b /\ ~(n = 0))
           ==> (if ?q t.
                       (p = V x << t && q \/ p = V x <<= t && q) /\
                       ~(x IN FVT t)
                then sigmapi b n p
                else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ?q t.
                       (formsubst ((x |-> V z) i) p = V z << t && q \/
                        formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                       ~(z IN FVT t)
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) [134]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC []),4,7,133;
          ((if ~b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t --> q \/ p = V x <<= t --> q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if ~b /\ ~(n = 0) \/
                   (?q t.
                        (formsubst ((x |-> V z) i) p = V z << t --> q \/
                         formsubst ((x |-> V z) i) p = V z <<= t --> q) /\
                        ~(z IN FVT t))
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) /\
          ((if b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t && q \/ p = V x <<= t && q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> (if b /\ ~(n = 0) \/
                   (?q t.
                        (formsubst ((x |-> V z) i) p = V z << t && q \/
                         formsubst ((x |-> V z) i) p = V z <<= t && q) /\
                        ~(z IN FVT t))
                then sigmapi b n (formsubst ((x |-> V z) i) p)
                else 2 <= n /\
                     sigmapi (~b) (n - 1) (formsubst ((x |-> V z) i) p))) [135]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term
        "((if p \\/ q then x else y) ==> (if p \\/ q' then x' else y')) <=>\n    (p /\\ x ==> x') /\\\n    (~p ==> (if q then x else y) ==> (if q' then x' else y'))")]),4,7,134;
          ((if ~b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t --> q \/ p = V x <<= t --> q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n (!! z (formsubst ((x |-> V z) i) p))) /\
          ((if b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t && q \/ p = V x <<= t && q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n (?? z (formsubst ((x |-> V z) i) p))) [136]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES]),4,7,135;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),4,7,136;
        ((if ~b /\ ~(n = 0) \/
             (?q t.
                  (p = V x << t --> q \/ p = V x <<= t --> q) /\
                  ~(x IN FVT t))
          then sigmapi b n p
          else 2 <= n /\ sigmapi (~b) (n - 1) p)
         ==> sigmapi b n
             (let z =
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) in
              !! z (formsubst ((x |-> V z) i) p))) /\
        ((if b /\ ~(n = 0) \/
             (?q t.
                  (p = V x << t && q \/ p = V x <<= t && q) /\
                  ~(x IN FVT t))
          then sigmapi b n p
          else 2 <= n /\ sigmapi (~b) (n - 1) p)
         ==> sigmapi b n
             (let z =
                  (if ?y. y IN FV p DELETE x /\ x IN FVT (i y)
                   then VARIANT (FV (formsubst ((x |-> V x) i) p))
                   else x) in
              ?? z (formsubst ((x |-> V z) i) p))) [137]
          by MIZ3_HOL_BRANCHES [""] 1 (LET_TAC),4,6;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FV]),4,137;
      !v n b.
          ((if ~b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t --> q \/ p = V x <<= t --> q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n
               (let z =
                    (if ?y. y IN FV (!! x p) /\ x IN FVT (v y)
                     then VARIANT (FV (formsubst ((x |-> V x) v) p))
                     else x) in
                !! z (formsubst ((x |-> V z) v) p))) /\
          ((if b /\ ~(n = 0) \/
               (?q t.
                    (p = V x << t && q \/ p = V x <<= t && q) /\
                    ~(x IN FVT t))
            then sigmapi b n p
            else 2 <= n /\ sigmapi (~b) (n - 1) p)
           ==> sigmapi b n
               (let z =
                    (if ?y. y IN FV (?? x p) /\ x IN FVT (v y)
                     then VARIANT (FV (formsubst ((x |-> V x) v) p))
                     else x) in
                ?? z (formsubst ((x |-> V z) v) p))) [138]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "i:num->term"; parse_term "n:num"; parse_term "b:bool"]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [AND_FORALL_THM]),4,138;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> b /\\ c) ==> (a ==> b) /\\ (a ==> c)"))),3;
  !a0 a1.
      ((!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if ~b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t --> q \/
                          a1 = V a0 <<= t --> q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     !! z (formsubst ((a0 |-> V z) v) a1)))) /\
      ((!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t && q \/ a1 = V a0 <<= t && q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (?? a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     ?? z (formsubst ((a0 |-> V z) v) a1)))) [139]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),2;
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if ~b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t --> q \/
                          a1 = V a0 <<= t --> q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     !! z (formsubst ((a0 |-> V z) v) a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t && q \/ a1 = V a0 <<= t && q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (?? a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     ?? z (formsubst ((a0 |-> V z) v) a1)))) [140]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),139;
  (!a.
       (!v n b. sigmapi b n a ==> sigmapi b n (formsubst v a))
       ==> (!v n b.
                sigmapi (~b) n a ==> sigmapi (~b) n (formsubst v a))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n a0 /\ sigmapi b n a1
                ==> sigmapi b n (formsubst v a0) /\
                    sigmapi b n (formsubst v a1))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n a0 /\ sigmapi b n a1
                ==> sigmapi b n (formsubst v a0) /\
                    sigmapi b n (formsubst v a1))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi (~b) n a0 /\ sigmapi b n a1
                ==> sigmapi (~b) n (formsubst v a0) /\
                    sigmapi b n (formsubst v a1))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (sigmapi b n a0 /\ sigmapi (~b) n a0) /\
                sigmapi b n a1 /\
                sigmapi (~b) n a1
                ==> (sigmapi b n (formsubst v a0) /\
                     sigmapi (~b) n (formsubst v a0)) /\
                    sigmapi b n (formsubst v a1) /\
                    sigmapi (~b) n (formsubst v a1))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if ~b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t --> q \/
                          a1 = V a0 <<= t --> q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (!! a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     !! z (formsubst ((a0 |-> V z) v) a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                (if b /\ ~(n = 0) \/
                    (?q t.
                         (a1 = V a0 << t && q \/ a1 = V a0 <<= t && q) /\
                         ~(a0 IN FVT t))
                 then sigmapi b n a1
                 else 2 <= n /\ sigmapi (~b) (n - 1) a1)
                ==> sigmapi b n
                    (let z =
                         (if ?y. y IN FV (?? a0 a1) /\ a0 IN FVT (v y)
                          then VARIANT
                               (FV (formsubst ((a0 |-> V a0) v) a1))
                          else a0) in
                     ?? z (formsubst ((a0 |-> V z) v) a1)))) [141]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),140;
  (!v n b. sigmapi b n False ==> sigmapi b n (formsubst v False)) /\
  (!v n b. sigmapi b n True ==> sigmapi b n (formsubst v True)) /\
  (!a0 a1 v n b.
       sigmapi b n (a0 === a1)
       ==> sigmapi b n (formsubst v (a0 === a1))) /\
  (!a0 a1 v n b.
       sigmapi b n (a0 << a1) ==> sigmapi b n (formsubst v (a0 << a1))) /\
  (!a0 a1 v n b.
       sigmapi b n (a0 <<= a1)
       ==> sigmapi b n (formsubst v (a0 <<= a1))) /\
  (!a.
       (!v n b. sigmapi b n a ==> sigmapi b n (formsubst v a))
       ==> (!v n b.
                sigmapi b n (Not a)
                ==> sigmapi b n (formsubst v (Not a)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (a0 && a1)
                ==> sigmapi b n (formsubst v (a0 && a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (a0 || a1)
                ==> sigmapi b n (formsubst v (a0 || a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (a0 --> a1)
                ==> sigmapi b n (formsubst v (a0 --> a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a0 ==> sigmapi b n (formsubst v a0)) /\
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (a0 <-> a1)
                ==> sigmapi b n (formsubst v (a0 <-> a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (!! a0 a1)
                ==> sigmapi b n (formsubst v (!! a0 a1)))) /\
  (!a0 a1.
       (!v n b. sigmapi b n a1 ==> sigmapi b n (formsubst v a1))
       ==> (!v n b.
                sigmapi b n (?? a0 a1)
                ==> sigmapi b n (formsubst v (?? a0 a1)))) [142]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIGMAPI_CLAUSES; formsubst]),141;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),142;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence all our main concepts are OK.                                       *)
(* ------------------------------------------------------------------------- *)

let SIGMAPI_TAC ths =
  REPEAT STRIP_TAC THEN
  REWRITE_TAC ths THEN
  TRY(MATCH_MP_TAC SIGMAPI_FORMSUBST) THEN
  let ths' = ths @  [SIGMAPI_CLAUSES; form_DISTINCT;
                     form_INJ; GSYM CONJ_ASSOC; UNWIND_THM1; GSYM EXISTS_REFL;
                     FVT; IN_SING; ARITH_EQ] in
  REWRITE_TAC ths' THEN ASM_SIMP_TAC ths';;

let SIGMAPI_DIVIDES = Miz3_inline.prove
 (`!n s t. sigmapi b n (arith_divides s t)`,
  ("@binding:Arithmetic/godel.ml:258:4:SIGMAPI_DIVIDES:0", {miz|parameter b be bool;
!(n:num) (s:term) (t:term).
    (sigmapi:bool->num->form->bool) (b:bool) (n:num)
    ((arith_divides:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_divides];
|miz}));;

let SIGMAPI_PRIME = Miz3_inline.prove
 (`!n t. sigmapi b n (arith_prime t)`,
  ("@binding:Arithmetic/godel.ml:262:4:SIGMAPI_PRIME:0", {miz|parameter b be bool;
!(n:num) (t:term).
    (sigmapi:bool->num->form->bool) (b:bool) (n:num)
    ((arith_prime:term->form) (t:term)) [1] by SIGMAPI_TAC [arith_prime; SIGMAPI_DIVIDES];
|miz}));;

let SIGMAPI_PRIMEPOW = Miz3_inline.prove
 (`!n s t. sigmapi b n (arith_primepow s t)`,
  ("@binding:Arithmetic/godel.ml:266:4:SIGMAPI_PRIMEPOW:0", {miz|parameter b be bool;
!(n:num) (s:term) (t:term).
    (sigmapi:bool->num->form->bool) (b:bool) (n:num)
    ((arith_primepow:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_primepow; SIGMAPI_DIVIDES; SIGMAPI_PRIME];
|miz}));;

let SIGMAPI_RTC = Miz3_inline.prove
 (`(!s t. sigmapi T 1 (R s t))
   ==> !s t. sigmapi T 1 (arith_rtc R s t)`,
  ("@binding:Arithmetic/godel.ml:270:4:SIGMAPI_RTC:0", {miz|parameter R be term->term->form;
(!(s:term) (t:term).
     (sigmapi:bool->num->form->bool) (T:bool) 1
     ((R:term->term->form) (s:term) (t:term)))
==> (!(s:term) (t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((arith_rtc:(term->term->form)->term->term->form)
          (R:term->term->form)
          (s:term)
         (t:term))) [1]
proof
  !(s:term) (t:term).
      (!(s:term) (t:term).
           (sigmapi:bool->num->form->bool) (T:bool) 1
           ((R:term->term->form) (s:term) (t:term)))
      ==> (sigmapi:bool->num->form->bool) (T:bool) 1
          ((arith_rtc:(term->term->form)->term->term->form)
           (R:term->term->form)
           (s:term)
          (t:term)) [2]
  proof
    let s t be term;
    assume !(s:term) (t:term).
               (sigmapi:bool->num->form->bool) (T:bool) 1
               ((R:term->term->form) (s:term) (t:term)) [3];
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((R:term->term->form) ((V:num->term) 8) ((V:num->term) 9)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ((((sigmapi :bool->num->form->bool) (T :bool))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
    (((?? :num->form->form)
     ((NUMERAL :num->num)
      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT0 :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((&&) :form->form->form)
        (((arith_primepow :term->term->form)
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((((&&) :form->form->form)
         ((((<<) :term->term->form)
           ((V :num->term)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
        ((((&&) :form->form->form)
          ((((<<) :term->term->form)
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((&&) :form->form->form)
           (((?? :num->form->form)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((===) :term->term->form)
              ((V :num->term)
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((++) :term->term->term)
               ((V :num->term)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((((**) :term->term->term)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
          ((((&&) :form->form->form)
            (((?? :num->form->form)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((&&) :form->form->form)
               ((((<<) :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              ((((===) :term->term->form)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((++) :term->term->term)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((**) :term->term->term)
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
           (((!! :num->form->form)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((-->) :form->form->form)
              ((((<<) :term->term->form)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((-->) :form->form->form)
               (((arith_primepow :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((?? :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((?? :num->form->form)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((?? :num->form->form)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((?? :num->form->form)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((&&) :form->form->form)
                    ((((===) :term->term->form)
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((((++) :term->term->term)
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((**) :term->term->term)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((++) :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((((**) :term->term->term)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((((++) :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((((**) :term->term->term)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))))))))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))
                     ((((&&) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      (((R :term->term->form)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))))))))))))))))))) [5] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [SIGMAPI_CLAUSES;
  form_INJ;
  GSYM CONJ_ASSOC;
  UNWIND_THM1;
  GSYM EXISTS_REFL;
  FVT;
  IN_SING;
  ARITH_EQ;
  SIGMAPI_DIVIDES;
  SIGMAPI_PRIME;
  SIGMAPI_PRIMEPOW;
  form_DISTINCT]),3,4;
    ((((sigmapi :bool->num->form->bool) (T :bool))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
     (((formsubst :(num->term)->form->form)
       (((((|->) :num->term->(num->term)->num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         (s :term))
        (((((|->) :num->term->(num->term)->num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (t :term)) (V :num->term))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT0 :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((?? :num->form->form)
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((&&) :form->form->form)
           (((arith_primepow :term->term->form)
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
          ((((&&) :form->form->form)
            ((((<<) :term->term->form)
              ((V :num->term)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           ((((&&) :form->form->form)
             ((((<<) :term->term->form)
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((V :num->term)
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((((&&) :form->form->form)
              (((?? :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((===) :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((++) :term->term->term)
                  ((V :num->term)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((((**) :term->term->term)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
             ((((&&) :form->form->form)
               (((?? :num->form->form)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((&&) :form->form->form)
                  ((((<<) :term->term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((===) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((++) :term->term->term)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((((**) :term->term->term)
                     ((V :num->term)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
              (((!! :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((-->) :form->form->form)
                 ((((<<) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((-->) :form->form->form)
                  (((arith_primepow :term->term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((?? :num->form->form)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((?? :num->form->form)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((?? :num->form->form)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((?? :num->form->form)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((((&&) :form->form->form)
                       ((((===) :term->term->form)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((++) :term->term->term)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((((**) :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((++) :term->term->term)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))
                           ((((**) :term->term->term)
                             ((V :num->term)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((++) :term->term->term)
                              ((V :num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))
                             ((((**) :term->term->term)
                               ((V :num->term)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((V :num->term)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))))))
                      ((((&&) :form->form->form)
                        ((((<<) :term->term->form)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((((&&) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((((&&) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         (((R :term->term->form)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))))))))))))))))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SIGMAPI_FORMSUBST),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [arith_rtc]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SIGMAPI_RTCP = Miz3_inline.prove
 (`(!s t u. sigmapi T 1 (R s t u))
   ==> !s t u. sigmapi T 1 (arith_rtcp R s t u)`,
  ("@binding:Arithmetic/godel.ml:280:4:SIGMAPI_RTCP:0", {miz|parameter R be term->term->term->form;
(!(s:term) (t:term) (u:term).
     (sigmapi:bool->num->form->bool) (T:bool) 1
     ((R:term->term->term->form) (s:term) (t:term) (u:term)))
==> (!(s:term) (t:term) (u:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((arith_rtcp:(term->term->term->form)->term->term->term->form)
          (R:term->term->term->form)
          (s:term)
          (t:term)
         (u:term))) [1]
proof
  !(s:term) (t:term) (u:term).
      (!(s:term) (t:term) (u:term).
           (sigmapi:bool->num->form->bool) (T:bool) 1
           ((R:term->term->term->form) (s:term) (t:term) (u:term)))
      ==> (sigmapi:bool->num->form->bool) (T:bool) 1
          ((arith_rtcp:(term->term->term->form)->term->term->term->form)
           (R:term->term->term->form)
           (s:term)
           (t:term)
          (u:term)) [2]
  proof
    let s t u be term;
    assume !(s:term) (t:term) (u:term).
               (sigmapi:bool->num->form->bool) (T:bool) 1
               ((R:term->term->term->form) (s:term) (t:term) (u:term)) [3];
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((R:term->term->term->form) ((V:num->term) 1) ((V:num->term) 9)
    ((V:num->term) 10)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ((((sigmapi :bool->num->form->bool) (T :bool))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
    (((?? :num->form->form)
     ((NUMERAL :num->num)
      ((BIT0 :num->num)
       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
    (((?? :num->form->form)
      ((NUMERAL :num->num)
       ((BIT1 :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
     (((?? :num->form->form)
       ((NUMERAL :num->num)
        ((BIT0 :num->num)
         ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((&&) :form->form->form)
        (((arith_primepow :term->term->form)
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((V :num->term)
          ((NUMERAL :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((((&&) :form->form->form)
         ((((<<) :term->term->form)
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((V :num->term)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
        ((((&&) :form->form->form)
          ((((<<) :term->term->form)
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((V :num->term)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((&&) :form->form->form)
           (((?? :num->form->form)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((===) :term->term->form)
              ((V :num->term)
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((((++) :term->term->term)
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((**) :term->term->term)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
          ((((&&) :form->form->form)
            (((?? :num->form->form)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((&&) :form->form->form)
               ((((<<) :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              ((((===) :term->term->form)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((++) :term->term->term)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((**) :term->term->term)
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
           (((!! :num->form->form)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((-->) :form->form->form)
              ((((<<) :term->term->form)
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((-->) :form->form->form)
               (((arith_primepow :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((V :num->term)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (((?? :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((?? :num->form->form)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                (((?? :num->form->form)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((?? :num->form->form)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((&&) :form->form->form)
                    ((((===) :term->term->form)
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((((++) :term->term->term)
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      ((((**) :term->term->term)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((++) :term->term->term)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((((**) :term->term->term)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((((++) :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((((**) :term->term->term)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))))))))))
                   ((((&&) :form->form->form)
                     ((((<<) :term->term->form)
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      ((V :num->term)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))
                    ((((&&) :form->form->form)
                      ((((<<) :term->term->form)
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))
                     ((((&&) :form->form->form)
                       ((((<<) :term->term->form)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))
                      ((((R :term->term->term->form)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))
                        ((V :num->term)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((V :num->term)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))))))))))))))))))))))) [5] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [SIGMAPI_CLAUSES;
  form_INJ;
  GSYM CONJ_ASSOC;
  UNWIND_THM1;
  GSYM EXISTS_REFL;
  FVT;
  IN_SING;
  ARITH_EQ;
  SIGMAPI_DIVIDES;
  SIGMAPI_PRIME;
  SIGMAPI_PRIMEPOW;
  form_DISTINCT]),3,4;
    ((((sigmapi :bool->num->form->bool) (T :bool))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
     (((formsubst :(num->term)->form->form)
       (((((|->) :num->term->(num->term)->num->term)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         (s :term))
        (((((|->) :num->term->(num->term)->num->term)
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
          (t :term))
         (((((|->) :num->term->(num->term)->num->term)
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))
           (u :term)) (V :num->term)))))
      (((?? :num->form->form)
        ((NUMERAL :num->num)
         ((BIT0 :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((?? :num->form->form)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((?? :num->form->form)
          ((NUMERAL :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((&&) :form->form->form)
           (((arith_primepow :term->term->form)
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((V :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
          ((((&&) :form->form->form)
            ((((<<) :term->term->form)
              ((V :num->term)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((V :num->term)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           ((((&&) :form->form->form)
             ((((<<) :term->term->form)
               ((V :num->term)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((V :num->term)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((((&&) :form->form->form)
              (((?? :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((===) :term->term->form)
                 ((V :num->term)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((++) :term->term->term)
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((**) :term->term->term)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
             ((((&&) :form->form->form)
               (((?? :num->form->form)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((&&) :form->form->form)
                  ((((<<) :term->term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 ((((===) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((++) :term->term->term)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((((**) :term->term->term)
                     ((V :num->term)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
              (((!! :num->form->form)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((-->) :form->form->form)
                 ((((<<) :term->term->form)
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((V :num->term)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((-->) :form->form->form)
                  (((arith_primepow :term->term->form)
                    ((V :num->term)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((?? :num->form->form)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((?? :num->form->form)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((?? :num->form->form)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((?? :num->form->form)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((((&&) :form->form->form)
                       ((((===) :term->term->form)
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num)))))))
                        ((((++) :term->term->term)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         ((((**) :term->term->term)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((++) :term->term->term)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))
                           ((((**) :term->term->term)
                             ((V :num->term)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((++) :term->term->term)
                              ((V :num->term)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))
                             ((((**) :term->term->term)
                               ((V :num->term)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((V :num->term)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))))))))
                      ((((&&) :form->form->form)
                        ((((<<) :term->term->form)
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         ((V :num->term)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))
                       ((((&&) :form->form->form)
                         ((((<<) :term->term->form)
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))
                        ((((&&) :form->form->form)
                          ((((<<) :term->term->form)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))
                         ((((R :term->term->term->form)
                            ((V :num->term)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((V :num->term)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))
                          ((V :num->term)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))))))))))))))))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SIGMAPI_FORMSUBST),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [arith_rtcp]),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SIGMAPI_TERM1 = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_term1 s t)`,
  ("@binding:Arithmetic/godel.ml:290:4:SIGMAPI_TERM1:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_term1:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_term1];
|miz}));;

let SIGMAPI_TERM = Miz3_inline.prove
 (`!t. sigmapi T 1 (arith_term t)`,
  ("@binding:Arithmetic/godel.ml:294:4:SIGMAPI_TERM:0", {miz|!(t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_term:term->form) (t:term)) [1] by SIGMAPI_TAC [arith_term; SIGMAPI_RTC; SIGMAPI_TERM1];
|miz}));;

let SIGMAPI_FORM1 = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_form1 s t)`,
  ("@binding:Arithmetic/godel.ml:298:4:SIGMAPI_FORM1:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_form1:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_form1; SIGMAPI_TERM];
|miz}));;

let SIGMAPI_FORM = Miz3_inline.prove
 (`!t. sigmapi T 1 (arith_form t)`,
  ("@binding:Arithmetic/godel.ml:302:4:SIGMAPI_FORM:0", {miz|!(t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_form:term->form) (t:term)) [1] by SIGMAPI_TAC [arith_form; SIGMAPI_RTC; SIGMAPI_FORM1];
|miz}));;

let SIGMAPI_FREETERM1 = Miz3_inline.prove
 (`!s t u. sigmapi T 1 (arith_freeterm1 s t u)`,
  ("@binding:Arithmetic/godel.ml:306:4:SIGMAPI_FREETERM1:0", {miz|!(s:term) (t:term) (u:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_freeterm1:term->term->term->form) (s:term) (t:term)
    (u:term)) [1] by SIGMAPI_TAC [arith_freeterm1];
|miz}));;

let SIGMAPI_FREETERM = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_freeterm s t)`,
  ("@binding:Arithmetic/godel.ml:310:4:SIGMAPI_FREETERM:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_freeterm:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_freeterm; SIGMAPI_FREETERM1; SIGMAPI_RTCP];
|miz}));;

let SIGMAPI_FREEFORM1 = Miz3_inline.prove
 (`!s t u. sigmapi T 1 (arith_freeform1 s t u)`,
  ("@binding:Arithmetic/godel.ml:314:4:SIGMAPI_FREEFORM1:0", {miz|!(s:term) (t:term) (u:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_freeform1:term->term->term->form) (s:term) (t:term)
    (u:term)) [1] by SIGMAPI_TAC [arith_freeform1; SIGMAPI_FREETERM; SIGMAPI_FORM];
|miz}));;

let SIGMAPI_FREEFORM = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_freeform s t)`,
  ("@binding:Arithmetic/godel.ml:318:4:SIGMAPI_FREEFORM:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_freeform:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_freeform; SIGMAPI_FREEFORM1; SIGMAPI_RTCP];
|miz}));;

let SIGMAPI_AXIOM = Miz3_inline.prove
 (`!t. sigmapi T 1 (arith_axiom t)`,
  ("@binding:Arithmetic/godel.ml:322:4:SIGMAPI_AXIOM:0", {miz|!(t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_axiom:term->form) (t:term)) [1] by SIGMAPI_TAC
  [arith_axiom;
  SIGMAPI_FREEFORM;
  SIGMAPI_FREETERM;
  SIGMAPI_FORM;
  SIGMAPI_TERM];
|miz}));;

let SIGMAPI_PROV1 = Miz3_inline.prove
 (`!A. (!t. sigmapi T 1 (A t)) ==> !s t. sigmapi T 1 (arith_prov1 A s t)`,
  ("@binding:Arithmetic/godel.ml:327:4:SIGMAPI_PROV1:0", {miz|!(A:term->form).
    (!(t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((A:term->form) (t:term)))
    ==> (!(s:term) (t:term).
             (sigmapi:bool->num->form->bool) (T:bool) 1
             ((arith_prov1:(term->form)->term->term->form)
              (A:term->form)
              (s:term)
             (t:term))) [1] by SIGMAPI_TAC [arith_prov1; SIGMAPI_AXIOM];
|miz}));;

let SIGMAPI_PROV = Miz3_inline.prove
 (`(!t. sigmapi T 1 (A t)) ==> !t. sigmapi T 1 (arith_prov A t)`,
  ("@binding:Arithmetic/godel.ml:331:4:SIGMAPI_PROV:0", {miz|parameter A be term->form;
(!(t:term).
     (sigmapi:bool->num->form->bool) (T:bool) 1
     ((A:term->form) (t:term)))
==> (!(t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((arith_prov:(term->form)->term->form) (A:term->form)
         (t:term))) [1] by SIGMAPI_TAC [arith_prov; SIGMAPI_PROV1; SIGMAPI_RTC];
|miz}));;

let SIGMAPI_PRIMRECSTEP = Miz3_inline.prove
 (`(!s t u. sigmapi T 1 (R s t u))
   ==> !s t. sigmapi T 1 (arith_primrecstep R s t)`,
  ("@binding:Arithmetic/godel.ml:335:4:SIGMAPI_PRIMRECSTEP:0", {miz|parameter R be term->term->term->form;
(!(s:term) (t:term) (u:term).
     (sigmapi:bool->num->form->bool) (T:bool) 1
     ((R:term->term->term->form) (s:term) (t:term) (u:term)))
==> (!(s:term) (t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((arith_primrecstep:(term->term->term->form)->term->term->form)
          (R:term->term->term->form)
          (s:term)
         (t:term))) [1] by SIGMAPI_TAC [arith_primrecstep];
|miz}));;

let SIGMAPI_PRIMREC = Miz3_inline.prove
 (`(!s t u. sigmapi T 1 (R s t u))
   ==> !s t. sigmapi T 1 (arith_primrec R c s t)`,
  ("@binding:Arithmetic/godel.ml:340:4:SIGMAPI_PRIMREC:0", {miz|parameter R be term->term->term->form;
parameter c be term;
(!(s:term) (t:term) (u:term).
     (sigmapi:bool->num->form->bool) (T:bool) 1
     ((R:term->term->term->form) (s:term) (t:term) (u:term)))
==> (!(s:term) (t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((arith_primrec:(term->term->term->form)->term->term->term->form)
          (R:term->term->term->form)
          (c:term)
          (s:term)
         (t:term))) [1] by SIGMAPI_TAC [arith_primrec; SIGMAPI_PRIMRECSTEP; SIGMAPI_RTC];
|miz}));;

let  SIGMAPI_GNUMERAL1 = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_gnumeral1 s t)`,
  ("@binding:Arithmetic/godel.ml:345:5:SIGMAPI_GNUMERAL1:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_gnumeral1:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_gnumeral1];
|miz}));;

let SIGMAPI_GNUMERAL = Miz3_inline.prove
 (`!s t. sigmapi T 1 (arith_gnumeral s t)`,
  ("@binding:Arithmetic/godel.ml:349:4:SIGMAPI_GNUMERAL:0", {miz|!(s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_gnumeral:term->term->form) (s:term) (t:term)) [1] by SIGMAPI_TAC
  [arith_gnumeral; arith_gnumeral1'; SIGMAPI_GNUMERAL1; SIGMAPI_RTC];
|miz}));;

let SIGMAPI_QSUBST = Miz3_inline.prove
 (`!x n p.  sigmapi T 1 p ==> sigmapi T 1 (qsubst(x,n) p)`,
  ("@binding:Arithmetic/godel.ml:354:4:SIGMAPI_QSUBST:0", {miz|!(x:num) (n:term) (p:form).
    (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form)
    ==> (sigmapi:bool->num->form->bool) (T:bool) 1
        ((qsubst:num#term->form->form) ((x:num),(n:term)) (p:form)) [1] by SIGMAPI_TAC [qsubst];
|miz}));;

let SIGMAPI_QDIAG = Miz3_inline.prove
 (`!x s t. sigmapi T 1 (arith_qdiag x s t)`,
  ("@binding:Arithmetic/godel.ml:358:4:SIGMAPI_QDIAG:0", {miz|!(x:num) (s:term) (t:term).
    (sigmapi:bool->num->form->bool) (T:bool) 1
    ((arith_qdiag:num->term->term->form) (x:num) (s:term) (t:term)) [1] by SIGMAPI_TAC [arith_qdiag; SIGMAPI_GNUMERAL];
|miz}));;

let SIGMAPI_DIAGONALIZE = Miz3_inline.prove
 (`!x p. sigmapi T 1 p ==> sigmapi T 1 (diagonalize x p)`,
  ("@binding:Arithmetic/godel.ml:362:4:SIGMAPI_DIAGONALIZE:0", {miz|!(x:num) (p:form).
    (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form)
    ==> (sigmapi:bool->num->form->bool) (T:bool) 1
        ((diagonalize:num->form->form) (x:num) (p:form)) [1] by SIGMAPI_TAC
  [diagonalize; SIGMAPI_QDIAG; SIGMAPI_FORMSUBST; LET_DEF; LET_END_DEF];
|miz}));;

let SIGMAPI_FIXPOINT = Miz3_inline.prove
 (`!x p. sigmapi T 1 p ==> sigmapi T 1 (fixpoint x p)`,
  ("@binding:Arithmetic/godel.ml:367:4:SIGMAPI_FIXPOINT:0", {miz|!(x:num) (p:form).
    (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form)
    ==> (sigmapi:bool->num->form->bool) (T:bool) 1
        ((fixpoint:num->form->form) (x:num) (p:form)) [1] by SIGMAPI_TAC [fixpoint; qdiag; SIGMAPI_QSUBST; SIGMAPI_DIAGONALIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Godel sentence, "H" being Sigma and "G" being Pi.                     *)
(* ------------------------------------------------------------------------- *)

let hsentence = new_definition
  `hsentence Arep =
    fixpoint 0 (arith_prov Arep (arith_pair (numeral 4) (V 0)))`;;

let gsentence = new_definition
  `gsentence Arep = Not(hsentence Arep)`;;

let FV_HSENTENCE = Miz3_inline.prove
 (`!Arep. (!t. FV(Arep t) = FVT t) ==> (FV(hsentence Arep) = {})`,
  ("@binding:Arithmetic/godel.ml:382:4:FV_HSENTENCE:0", {miz|!(Arep:term->form).
    (!(t:term).
         (FV:form->num->bool) ((Arep:term->form) (t:term)) =
         (FVT:term->num->bool) (t:term))
    ==> (FV:form->num->bool)
        ((hsentence:(term->form)->form) (Arep:term->form)) =
        {} [1]
proof
  !(Arep:term->form).
      (!(t:term).
           (FV:form->num->bool) ((Arep:term->form) (t:term)) =
           (FVT:term->num->bool) (t:term))
      ==> (FVT:term->num->bool)
          ((arith_pair:term->term->term) ((numeral:num->term) 4)
          ((V:num->term) 0)) DELETE
          0 =
          {} [2] by REWRITE_TAC
  [FVT_PAIR; FVT_NUMERAL; FVT; UNION_EMPTY; DELETE_INSERT; EMPTY_DELETE];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [hsentence; FV_FIXPOINT; FV_PROV]),2;
|miz}));;

let FV_GSENTENCE = Miz3_inline.prove
 (`!Arep. (!t. FV(Arep t) = FVT t) ==> (FV(gsentence Arep) = {})`,
  ("@binding:Arithmetic/godel.ml:388:4:FV_GSENTENCE:0", {miz|!(Arep:term->form).
    (!(t:term).
         (FV:form->num->bool) ((Arep:term->form) (t:term)) =
         (FVT:term->num->bool) (t:term))
    ==> (FV:form->num->bool)
        ((gsentence:(term->form)->form) (Arep:term->form)) =
        {} [1] by SIMP_TAC [gsentence; FV_HSENTENCE; FV];
|miz}));;

let SIGMAPI_HSENTENCE = Miz3_inline.prove
 (`!Arep. (!t. sigmapi T 1 (Arep t)) ==> sigmapi T 1 (hsentence Arep)`,
  ("@binding:Arithmetic/godel.ml:392:4:SIGMAPI_HSENTENCE:0", {miz|!(Arep:term->form).
    (!(t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((Arep:term->form) (t:term)))
    ==> (sigmapi:bool->num->form->bool) (T:bool) 1
        ((hsentence:(term->form)->form) (Arep:term->form)) [1] by SIGMAPI_TAC [hsentence; SIGMAPI_FIXPOINT; SIGMAPI_PROV];
|miz}));;

let SIGMAPI_GSENTENCE = Miz3_inline.prove
 (`!Arep. (!t. sigmapi T 1 (Arep t)) ==> sigmapi F 1 (gsentence Arep)`,
  ("@binding:Arithmetic/godel.ml:396:4:SIGMAPI_GSENTENCE:0", {miz|!(Arep:term->form).
    (!(t:term).
         (sigmapi:bool->num->form->bool) (T:bool) 1
         ((Arep:term->form) (t:term)))
    ==> (sigmapi:bool->num->form->bool) (F:bool) 1
        ((gsentence:(term->form)->form) (Arep:term->form)) [1] by SIGMAPI_TAC [gsentence; SIGMAPI_HSENTENCE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the key fixpoint properties.                                        *)
(* ------------------------------------------------------------------------- *)

let HSENTENCE_FIX_STRONG = Miz3_inline.prove
 (`!A Arep.
        (!v t. holds v (Arep t) <=> (termval v t) IN IMAGE gform A)
        ==> !v. holds v (hsentence Arep) <=> A |-- Not(hsentence Arep)`,
  ("@binding:Arithmetic/godel.ml:404:4:HSENTENCE_FIX_STRONG:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((term->form)->bool)->bool)
   (\(Arep :term->form).
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(t :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((Arep :term->form) (t :term))))
           ((((IN) :num->(num->bool)->bool)
             (((termval :(num->num)->term->num) (v :num->num))
              (t :term)))
            (((IMAGE :(form->num)->(form->bool)->num->bool)
              (gform :form->num)) (A :form->bool)))))))))
     (((!) :((num->num)->bool)->bool)
      (\(v :num->num).
       ((((=) :bool->bool->bool)
         (((holds :(num->num)->form->bool) (v :num->num))
          ((hsentence :(term->form)->form) (Arep :term->form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((Not :form->form)
          ((hsentence :(term->form)->form) (Arep :term->form)))))))))))) [1]
proof
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :((form->bool)->bool)->bool)
     (\(A :form->bool).
      (((!) :((term->form)->bool)->bool)
       (\(Arep :term->form).
        ((((==>) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :(term->bool)->bool)
             (\(t :term).
              ((((=) :bool->bool->bool)
                (((holds :(num->num)->form->bool) (v :num->num))
                 ((Arep :term->form) (t :term))))
               ((((IN) :num->(num->bool)->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (t :term)))
                (((IMAGE :(form->num)->(form->bool)->num->bool)
                  (gform :form->num)) (A :form->bool)))))))))
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool)
             (((((|->) :num->num->(num->num)->num->num)
                ((NUMERAL :num->num) (_0 :num)))
               ((gform :form->num)
                (((fixpoint :num->form->form)
                  ((NUMERAL :num->num) (_0 :num)))
                 (((arith_prov :(term->form)->term->form)
                   (Arep :term->form))
                  (((arith_pair :term->term->term)
                    ((numeral :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
              (v :num->num)))
            (((arith_prov :(term->form)->term->form)
              (Arep :term->form))
             (((arith_pair :term->term->term)
               ((numeral :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form)
            (((fixpoint :num->form->form)
              ((NUMERAL :num->num) (_0 :num)))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form))
              (((arith_pair :term->term->term)
                ((numeral :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))))))))) [2]
  proof
    let v be num->num;
    let A be form->bool;
    let Arep be term->form;
    assume !(v:num->num) (t:term).
               (holds:(num->num)->form->bool) (v:num->num)
               ((Arep:term->form) (t:term)) =
               ((termval:(num->num)->term->num) (v:num->num) (t:term) IN
                (IMAGE:(form->num)->(form->bool)->num->bool)
                (gform:form->num)
                (A:form->bool)) [3];
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form)) (n :term))))
           (((PROV :(num->bool)->num->bool)
             (((IMAGE :(form->num)->(form->bool)->num->bool)
               (gform :form->num)) (A :form->bool)))
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term)))))))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num)
            ((NUMERAL :num->num) (_0 :num)))
           ((gform :form->num)
            (((fixpoint :num->form->form)
              ((NUMERAL :num->num) (_0 :num)))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form))
              (((arith_pair :term->term->term)
                ((numeral :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
          (v :num->num)))
        (((arith_prov :(term->form)->term->form) (Arep :term->form))
         (((arith_pair :term->term->term)
           ((numeral :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((Not :form->form)
        (((fixpoint :num->form->form) ((NUMERAL :num->num) (_0 :num)))
         (((arith_prov :(term->form)->term->form) (Arep :term->form))
          (((arith_pair :term->term->term)
            ((numeral :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))) [4]
    proof
      assume !(v:num->num) (n:term).
                 (holds:(num->num)->form->bool) (v:num->num)
                 ((arith_prov:(term->form)->term->form)
                  (Arep:term->form)
                 (n:term)) =
                 (PROV:(num->bool)->num->bool)
                 ((IMAGE:(form->num)->(form->bool)->num->bool)
                  (gform:form->num)
                 (A:form->bool))
                 ((termval:(num->num)->term->num) (v:num->num)
                 (n:term)) [5];
      ((((=) :bool->bool->bool)
        (((PROV :(num->bool)->num->bool)
          (((IMAGE :(form->num)->(form->bool)->num->bool)
            (gform :form->num)) (A :form->bool)))
         ((gform :form->num)
          ((Not :form->form)
           (((fixpoint :num->form->form)
             ((NUMERAL :num->num) (_0 :num)))
            (((arith_prov :(term->form)->term->form)
              (Arep :term->form))
             (((arith_pair :term->term->term)
               ((numeral :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((Not :form->form)
         (((fixpoint :num->form->form) ((NUMERAL :num->num) (_0 :num)))
          (((arith_prov :(term->form)->term->form) (Arep :term->form))
           (((arith_pair :term->term->term)
             ((numeral :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [PROV_THM]),3,5;
      ((((=) :bool->bool->bool)
        (((PROV :(num->bool)->num->bool)
          (((IMAGE :(form->num)->(form->bool)->num->bool)
            (gform :form->num)) (A :form->bool)))
         (((NPAIR :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((termval :(num->num)->term->num)
            (((((|->) :num->num->(num->num)->num->num)
               ((NUMERAL :num->num) (_0 :num)))
              ((gform :form->num)
               (((fixpoint :num->form->form)
                 ((NUMERAL :num->num) (_0 :num)))
                (((arith_prov :(term->form)->term->form)
                  (Arep :term->form))
                 (((arith_pair :term->term->term)
                   ((numeral :num->term)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
             (v :num->num)))
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((Not :form->form)
         (((fixpoint :num->form->form) ((NUMERAL :num->num) (_0 :num)))
          (((arith_prov :(term->form)->term->form) (Arep :term->form))
           (((arith_pair :term->term->term)
             ((numeral :num->term)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termval; valmod; GSYM gform]),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH_PAIR; TERMVAL_NUMERAL]),3,5,7;
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form)) (n :term))))
           (((PROV :(num->bool)->num->bool)
             (\(_206133 :num).
              ((((IMAGE :(form->num)->(form->bool)->num->bool)
                 (gform :form->num)) (A :form->bool)) (_206133 :num))))
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term)))))))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num)
            ((NUMERAL :num->num) (_0 :num)))
           ((gform :form->num)
            (((fixpoint :num->form->form)
              ((NUMERAL :num->num) (_0 :num)))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form))
              (((arith_pair :term->term->term)
                ((numeral :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
          (v :num->num)))
        (((arith_prov :(term->form)->term->form) (Arep :term->form))
         (((arith_pair :term->term->term)
           ((numeral :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((Not :form->form)
        (((fixpoint :num->form->form) ((NUMERAL :num->num) (_0 :num)))
         (((arith_prov :(term->form)->term->form) (Arep :term->form))
          (((arith_pair :term->term->term)
            ((numeral :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,4;
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(n :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form)) (n :term))))
           (((PROV :(num->bool)->num->bool)
             (\(_206133 :num).
              ((((IN) :num->(num->bool)->bool) (_206133 :num))
               (((IMAGE :(form->num)->(form->bool)->num->bool)
                 (gform :form->num)) (A :form->bool)))))
            (((termval :(num->num)->term->num) (v :num->num))
             (n :term)))))))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num)
            ((NUMERAL :num->num) (_0 :num)))
           ((gform :form->num)
            (((fixpoint :num->form->form)
              ((NUMERAL :num->num) (_0 :num)))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form))
              (((arith_pair :term->term->term)
                ((numeral :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
          (v :num->num)))
        (((arith_prov :(term->form)->term->form) (Arep :term->form))
         (((arith_pair :term->term->term)
           ((numeral :num->term)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((Not :form->form)
        (((fixpoint :num->form->form) ((NUMERAL :num->num) (_0 :num)))
         (((arith_prov :(term->form)->term->form) (Arep :term->form))
          (((arith_pair :term->term->term)
            ((numeral :num->term)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN]),3,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ARITH_PROV))),3,9;
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :((term->form)->bool)->bool)
     (\(Arep :term->form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               ((Arep :term->form) (t :term))))
             ((((IN) :num->(num->bool)->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (t :term)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool)
             (((((|->) :num->num->(num->num)->num->num)
                ((NUMERAL :num->num) (_0 :num)))
               ((gform :form->num)
                (((fixpoint :num->form->form)
                  ((NUMERAL :num->num) (_0 :num)))
                 (((arith_prov :(term->form)->term->form)
                   (Arep :term->form))
                  (((arith_pair :term->term->term)
                    ((numeral :num->term)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((V :num->term) ((NUMERAL :num->num) (_0 :num))))))))
              (v :num->num)))
            (((arith_prov :(term->form)->term->form)
              (Arep :term->form))
             (((arith_pair :term->term->term)
               ((numeral :num->term)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form)
            (((fixpoint :num->form->form)
              ((NUMERAL :num->num) (_0 :num)))
             (((arith_prov :(term->form)->term->form)
               (Arep :term->form))
              (((arith_pair :term->term->term)
                ((numeral :num->term)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((V :num->term) ((NUMERAL :num->num) (_0 :num)))))))))))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [hsentence; arithtrue; HOLDS_FIXPOINT]),10;
|miz}));;

let HSENTENCE_FIX = Miz3_inline.prove
 (`!A Arep.
        (!v t. holds v (Arep t) <=> (termval v t) IN IMAGE gform A)
        ==> (arithtrue(hsentence Arep) <=> A |-- Not(hsentence Arep))`,
  ("@binding:Arithmetic/godel.ml:415:4:HSENTENCE_FIX:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((term->form)->bool)->bool)
   (\(Arep :term->form).
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(t :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((Arep :term->form) (t :term))))
           ((((IN) :num->(num->bool)->bool)
             (((termval :(num->num)->term->num) (v :num->num))
              (t :term)))
            (((IMAGE :(form->num)->(form->bool)->num->bool)
              (gform :form->num)) (A :form->bool)))))))))
     ((((=) :bool->bool->bool)
       ((arithtrue :form->bool)
        ((hsentence :(term->form)->form) (Arep :term->form))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((Not :form->form)
        ((hsentence :(term->form)->form) (Arep :term->form)))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :((term->form)->bool)->bool)
     (\(Arep :term->form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               ((Arep :term->form) (t :term))))
             ((((IN) :num->(num->bool)->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (t :term)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))
       ((((=) :bool->bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((holds :(num->num)->form->bool) (v :num->num))
            ((hsentence :(term->form)->form) (Arep :term->form))))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((Not :form->form)
          ((hsentence :(term->form)->form) (Arep :term->form)))))))))) [2]
    by MESON_TAC [HSENTENCE_FIX_STRONG];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arithtrue]),2;
|miz}));;

let GSENTENCE_FIX = Miz3_inline.prove
 (`!A Arep.
        (!v t. holds v (Arep t) <=> (termval v t) IN IMAGE gform A)
        ==> (arithtrue(gsentence Arep) <=> ~(A |-- gsentence Arep))`,
  ("@binding:Arithmetic/godel.ml:421:4:GSENTENCE_FIX:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((term->form)->bool)->bool)
   (\(Arep :term->form).
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(term->bool)->bool)
         (\(t :term).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((Arep :term->form) (t :term))))
           ((((IN) :num->(num->bool)->bool)
             (((termval :(num->num)->term->num) (v :num->num))
              (t :term)))
            (((IMAGE :(form->num)->(form->bool)->num->bool)
              (gform :form->num)) (A :form->bool)))))))))
     ((((=) :bool->bool->bool)
       ((arithtrue :form->bool)
        ((gsentence :(term->form)->form) (Arep :term->form))))
      (((~) :bool->bool)
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((gsentence :(term->form)->form) (Arep :term->form)))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :((term->form)->bool)->bool)
     (\(Arep :term->form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               ((Arep :term->form) (t :term))))
             ((((IN) :num->(num->bool)->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (t :term)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))
       ((((=) :bool->bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((~) :bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((hsentence :(term->form)->form) (Arep :term->form)))))))
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form)
           ((hsentence :(term->form)->form) (Arep :term->form))))))))))) [2]
    by MESON_TAC [HSENTENCE_FIX_STRONG];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arithtrue; holds; gsentence]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Auxiliary concepts.                                                       *)
(* ------------------------------------------------------------------------- *)

let ground = new_definition
  `ground t <=> (FVT t = {})`;;

let complete_for = new_definition
  `complete_for P A <=> !p. P p /\ arithtrue p ==> A |-- p`;;

let sound_for = new_definition
  `sound_for P A <=> !p. P p /\ A |-- p ==> arithtrue p`;;

let consistent = new_definition
  `consistent A <=> ~(?p. A |-- p /\ A |-- Not p)`;;

let CONSISTENT_ALT = Miz3_inline.prove
 (`!A p. A |-- p /\ A |-- Not p <=> A |-- False`,
  ("@binding:Arithmetic/godel.ml:444:4:CONSISTENT_ALT:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((=) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((Not :form->form) (p :form)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      (False :form))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The purest and most symmetric and beautiful form of G1.                   *)
(* ------------------------------------------------------------------------- *)

let DEFINABLE_BY_ONEVAR = Miz3_inline.prove
 (`definable_by (SIGMA 1) s <=>
        ?p x. SIGMA 1 p /\ (FV p = {x}) /\ !v. holds v p <=> (v x) IN s`,
  ("@binding:Arithmetic/godel.ml:452:4:DEFINABLE_BY_ONEVAR:0", {miz|parameter s be num->bool;
(definable_by:(form->bool)->(num->bool)->bool)
((SIGMA:num->form->bool) 1)
(s:num->bool) =
(?(p:form) (x:num).
     (SIGMA:num->form->bool) 1 (p:form) /\
     (FV:form->num->bool) (p:form) = {(x:num)} /\
     (!(v:num->num).
          (holds:(num->num)->form->bool) (v:num->num) (p:form) =
          ((v:num->num) (x:num) IN (s:num->bool)))) [1]
proof
  !(p:form) (x:num).
      (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
      (!(v:num->num).
           (holds:(num->num)->form->bool) (v:num->num) (p:form) =
           ((v:num->num) (x:num) IN (s:num->bool)))
      ==> (?(p:form) (x:num).
               (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
               (FV:form->num->bool) (p:form) = {(x:num)} /\
               (!(v:num->num).
                    (holds:(num->num)->form->bool) (v:num->num)
                    (p:form) =
                    ((v:num->num) (x:num) IN (s:num->bool)))) [2]
  proof
    let p be form;
    let x be num;
    assume (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form) =
                ((v:num->num) (x:num) IN (s:num->bool))) [3];
    !(x':num).
        ((x':num) = (x:num) \/
         (?(y:num).
              (y:num) IN (FV:form->num->bool) (p:form) /\
              (~((y:num) = (x:num)) \/ (x':num) = (x:num)) /\
              (y:num) = (x:num))) =
        (x':num) =
        (x:num) [4] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),3;
    ((FVT:term->num->bool) ((V:num->term) (x:num)) UNION
     (FVT:term->num->bool) ((V:num->term) (x:num))) UNION
    {(x':num) | ?(y:num).
                    (y:num) IN (FV:form->num->bool) (p:form) /\
                    (x':num) IN
                    (FVT:term->num->bool)
                    (if (y:num) = (x:num)
                     then (V:num->term) (x:num)
                     else (Z:term))} =
    {(x:num)} /\
    (!(v:num->num).
         (((termval:(num->num)->term->num) (v:num->num) o
           (\(y:num).
                if (y:num) = (x:num)
                then (V:num->term) (x:num)
                else (Z:term)))
          (x:num) IN
          (s:num->bool)) =
         ((v:num->num) (x:num) IN (s:num->bool))) [5] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [COND_RAND;
  EXTENSION;
  IN_ELIM_THM;
  IN_SING;
  FVT;
  IN_UNION;
  COND_EXPAND;
  NOT_IN_EMPTY;
  o_THM;
  termval]),3,4;
    ((((/\) :bool->bool->bool)
    ((((=) :(num->bool)->(num->bool)->bool)
      ((FV :form->num->bool)
       ((((&&) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (x :num))))
        (((formsubst :(num->term)->form->form)
          (\(y :num).
           ((((COND :bool->term->term->term)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
     ((((INSERT) :num->(num->bool)->num->bool) (x :num))
      (EMPTY :num->bool))))
    (((!) :((num->num)->bool)->bool)
    (\(v :num->num).
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool) (v :num->num))
        ((((&&) :form->form->form)
          ((((===) :term->term->form) ((V :num->term) (x :num)))
           ((V :num->term) (x :num))))
         (((formsubst :(num->term)->form->form)
           (\(y :num).
            ((((COND :bool->term->term->term)
               ((((=) :num->num->bool) (y :num)) (x :num)))
              ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
      ((((IN) :num->(num->bool)->bool) ((v :num->num) (x :num)))
       (s :num->bool)))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [HOLDS_FORMSUBST; FORMSUBST_FV; FV; holds]),3,5;
    ((((/\) :bool->bool->bool)
      ((((sigmapi :bool->num->form->bool) (T :bool))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((((&&) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (x :num))))
        (((formsubst :(num->term)->form->form)
          (\(y :num).
           ((((COND :bool->term->term->term)
              ((((=) :num->num->bool) (y :num)) (x :num)))
             ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
     ((((/\) :bool->bool->bool)
       ((((=) :(num->bool)->(num->bool)->bool)
         ((FV :form->num->bool)
          ((((&&) :form->form->form)
            ((((===) :term->term->form) ((V :num->term) (x :num)))
             ((V :num->term) (x :num))))
           (((formsubst :(num->term)->form->form)
             (\(y :num).
              ((((COND :bool->term->term->term)
                 ((((=) :num->num->bool) (y :num)) (x :num)))
                ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
        ((((INSERT) :num->(num->bool)->num->bool) (x :num))
         (EMPTY :num->bool))))
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           ((((&&) :form->form->form)
             ((((===) :term->term->form) ((V :num->term) (x :num)))
              ((V :num->term) (x :num))))
            (((formsubst :(num->term)->form->form)
              (\(y :num).
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (y :num)) (x :num)))
                 ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
         ((((IN) :num->(num->bool)->bool) ((v :num->num) (x :num)))
          (s :num->bool))))))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SIGMAPI_CLAUSES; SIGMAPI_FORMSUBST]),3,6;
    (((?) :(num->bool)->bool)
     (\(x' :num).
      ((((/\) :bool->bool->bool)
        ((((sigmapi :bool->num->form->bool) (T :bool))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((((&&) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (x :num)))
            ((V :num->term) (x :num))))
          (((formsubst :(num->term)->form->form)
            (\(y :num).
             ((((COND :bool->term->term->term)
                ((((=) :num->num->bool) (y :num)) (x :num)))
               ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
       ((((/\) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FV :form->num->bool)
            ((((&&) :form->form->form)
              ((((===) :term->term->form) ((V :num->term) (x :num)))
               ((V :num->term) (x :num))))
             (((formsubst :(num->term)->form->form)
               (\(y :num).
                ((((COND :bool->term->term->term)
                   ((((=) :num->num->bool) (y :num)) (x :num)))
                  ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
          ((((INSERT) :num->(num->bool)->num->bool) (x' :num))
           (EMPTY :num->bool))))
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             ((((&&) :form->form->form)
               ((((===) :term->term->form) ((V :num->term) (x :num)))
                ((V :num->term) (x :num))))
              (((formsubst :(num->term)->form->form)
                (\(y :num).
                 ((((COND :bool->term->term->term)
                    ((((=) :num->num->bool) (y :num)) (x :num)))
                   ((V :num->term) (x :num))) (Z :term)))) (p :form)))))
           ((((IN) :num->(num->bool)->bool) ((v :num->num) (x' :num)))
            (s :num->bool))))))))) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x:num")),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term "(V x === V x) && formsubst (\\y. if y = x then V x else Z) p")),3,8;
  (?(p:form) (x:num).
       (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool))))
  ==> (?(p:form) (x:num).
           (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
           (FV:form->num->bool) (p:form) = {(x:num)} /\
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form) =
                ((v:num->num) (x:num) IN (s:num->bool)))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "p:form") (X_CHOOSE_TAC (parse_term "x:num")))),2;
  (?(p:form) (x:num).
       (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
       (FV:form->num->bool) (p:form) = {(x:num)} /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool))))
  ==> (?(p:form) (x:num).
           (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
           (!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form) =
                ((v:num->num) (x:num) IN (s:num->bool)))) [10]
    from MESON_TAC [];
  (?(p:form) (x:num).
       (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool)))) =
  (?(p:form) (x:num).
       (sigmapi:bool->num->form->bool) (T:bool) 1 (p:form) /\
       (FV:form->num->bool) (p:form) = {(x:num)} /\
       (!(v:num->num).
            (holds:(num->num)->form->bool) (v:num->num) (p:form) =
            ((v:num->num) (x:num) IN (s:num->bool)))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [definable_by; SIGMA]),11;
|miz}));;

let CLOSED_NOT_TRUE = Miz3_inline.prove
 (`!p. closed p ==> (arithtrue(Not p) <=> ~(arithtrue p))`,
  ("@binding:Arithmetic/godel.ml:465:4:CLOSED_NOT_TRUE:0", {miz|!(p:form).
    (closed:form->bool) (p:form)
    ==> (arithtrue:form->bool) ((Not:form->form) (p:form)) =
        ~(arithtrue:form->bool) (p:form) [1]
proof
  !(p:form).
      (FV:form->num->bool) (p:form) = {}
      ==> (!(v:num->num).
               ~(holds:(num->num)->form->bool) (v:num->num) (p:form)) =
          ~(!(v:num->num).
                (holds:(num->num)->form->bool) (v:num->num) (p:form)) [2]
    by MESON_TAC [HOLDS_VALUATION; NOT_IN_EMPTY];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [closed; arithtrue; holds]),2;
|miz}));;

let G1 = Miz3_inline.prove
 (`!A. definable_by (SIGMA 1) (IMAGE gform A)
       ==> ?G. PI 1 G /\ closed G /\
               (sound_for (PI 1 INTER closed) A ==> arithtrue G /\ ~(A |-- G)) /\
               (sound_for (SIGMA 1 INTER closed) A ==> ~(A |-- Not G))`,
  ("@binding:Arithmetic/godel.ml:470:4:G1:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  ((((==>) :bool->bool->bool)
    (((definable_by :(form->bool)->(num->bool)->bool)
      ((SIGMA :num->form->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (((IMAGE :(form->num)->(form->bool)->num->bool)
       (gform :form->num)) (A :form->bool))))
   (((?) :(form->bool)->bool)
    (\(G :form).
     ((((/\) :bool->bool->bool)
       (((PI :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
      ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
       ((((/\) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           (((sound_for :(form->bool)->(form->bool)->bool)
             ((((INTER) :(form->bool)->(form->bool)->form->bool)
               ((PI :num->form->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (closed :form->bool))) (A :form->bool)))
          ((((/\) :bool->bool->bool)
            ((arithtrue :form->bool) (G :form)))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (G :form))))))
        ((((==>) :bool->bool->bool)
          (((sound_for :(form->bool)->(form->bool)->bool)
            ((((INTER) :(form->bool)->(form->bool)->form->bool)
              ((SIGMA :num->form->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (closed :form->bool))) (A :form->bool)))
         (((~) :bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (G :form))))))))))))) [1]
proof
  let A be form->bool;
  (((!) :(num->bool)->bool)
   (\(a :num).
    (((!) :(form->bool)->bool)
     (\(Arep :form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (Arep :form)))
           ((((IN) :num->(num->bool)->bool) ((v :num->num) (a :num)))
            (((IMAGE :(form->num)->(form->bool)->num->bool)
              (gform :form->num)) (A :form->bool)))))))
       ((((==>) :bool->bool->bool)
         ((((=) :(num->bool)->(num->bool)->bool)
           ((FV :form->num->bool) (Arep :form)))
          ((((INSERT) :num->(num->bool)->num->bool) (a :num))
           (EMPTY :num->bool))))
        ((((==>) :bool->bool->bool)
          (((SIGMA :num->form->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (Arep :form)))
         (((?) :(form->bool)->bool)
          (\(G :form).
           ((((/\) :bool->bool->bool)
             (((PI :num->form->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (G :form)))
            ((((/\) :bool->bool->bool)
              ((closed :form->bool) (G :form)))
             ((((/\) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          ((PI :num->form->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (closed :form->bool))))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p :form))))
                    ((arithtrue :form->bool) (p :form))))))
                ((((/\) :bool->bool->bool)
                  ((arithtrue :form->bool) (G :form)))
                 (((~) :bool->bool)
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (G :form))))))
              ((((==>) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(p :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         ((SIGMA :num->form->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (closed :form->bool))))
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool)) (p :form))))
                   ((arithtrue :form->bool) (p :form))))))
               (((~) :bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((Not :form->form) (G :form))))))))))))))))) [2]
  proof
    let a be num;
    let Arep be form;
    assume !(v:num->num).
               (holds:(num->num)->form->bool) (v:num->num) (Arep:form) =
               ((v:num->num) (a:num) IN
                (IMAGE:(form->num)->(form->bool)->num->bool)
                (gform:form->num)
                (A:form->bool)) [3];
    assume (FV:form->num->bool) (Arep:form) = {(a:num)} [4];
    assume (SIGMA:num->form->bool) 1 (Arep:form) [5];
    (((!) :((num->num)->bool)->bool)
    (\(v :num->num).
    (((!) :(term->bool)->bool)
    (\(t :term).
    ((((=) :bool->bool->bool)
    ((((IN) :num->(num->bool)->bool)
    (((((o) :(term->num)->(num->term)->num->num)
     ((termval :(num->num)->term->num) (v :num->num)))
    (((((|->) :num->term->(num->term)->num->term) (a :num)) (t :term))
     (V :num->term))) (a :num)))
    (((IMAGE :(form->num)->(form->bool)->num->bool) (gform :form->num))
    (A :form->bool))))
    ((((IN) :num->(num->bool)->bool)
    (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
    (((IMAGE :(form->num)->(form->bool)->num->bool) (gform :form->num))
    (A :form->bool)))))))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [termval; valmod; o_THM]),5,4,3;
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :bool->bool->bool)
          (((holds :(num->num)->form->bool) (v :num->num))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))
         ((((IN) :num->(num->bool)->bool)
           (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
          (((IMAGE :(form->num)->(form->bool)->num->bool)
            (gform :form->num)) (A :form->bool)))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [HOLDS_FORMSUBST]),5,4,3,6;
    ((((==>) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        ((arithtrue :form->bool)
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))
       (((~) :bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         (((PI :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(p :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      ((PI :num->form->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (closed :form->bool))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p :form)))) ((arithtrue :form->bool) (p :form))))))
            ((((/\) :bool->bool->bool)
              ((arithtrue :form->bool) (G :form)))
             (((~) :bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (G :form))))))
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((SIGMA :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((Not :form->form) (G :form))))))))))) [8]
    proof
      assume ((((=) :bool->bool->bool)
               ((arithtrue :form->bool)
                ((gsentence :(term->form)->form)
                 (\(t :term).
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a :num)) (t :term)) (V :num->term)))
                   (Arep :form))))))
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((gsentence :(term->form)->form)
                 (\(t :term).
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a :num)) (t :term)) (V :num->term)))
                   (Arep :form))))))) [9];
      ((((==>) :bool->bool->bool)
        ((((=) :bool->bool->bool)
          ((arithtrue :form->bool)
           ((gsentence :(term->form)->form)
            (\(t :term).
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (a :num))
                 (t :term)) (V :num->term))) (Arep :form))))))
         (((~) :bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((gsentence :(term->form)->form)
            (\(t :term).
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (a :num))
                 (t :term)) (V :num->term))) (Arep :form))))))))
       ((((==>) :bool->bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           ((((=) :bool->bool->bool)
             (((holds :(num->num)->form->bool) (v :num->num))
              (Arep :form)))
            ((((IN) :num->(num->bool)->bool) ((v :num->num) (a :num)))
             (((IMAGE :(form->num)->(form->bool)->num->bool)
               (gform :form->num)) (A :form->bool)))))))
        ((((==>) :bool->bool->bool)
          ((((=) :(num->bool)->(num->bool)->bool)
            ((FV :form->num->bool) (Arep :form)))
           ((((INSERT) :num->(num->bool)->num->bool) (a :num))
            (EMPTY :num->bool))))
         ((((==>) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (T :bool))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (Arep :form)))
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((sigmapi :bool->num->form->bool) (T :bool))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((\(t :term).
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form)))
              (t :term))))))))) [10]
      proof
        assume ((((=) :bool->bool->bool)
                 ((arithtrue :form->bool)
                  ((gsentence :(term->form)->form)
                   (\(t :term).
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a :num)) (t :term)) (V :num->term)))
                     (Arep :form))))))
                (((~) :bool->bool)
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((gsentence :(term->form)->form)
                   (\(t :term).
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a :num)) (t :term)) (V :num->term)))
                     (Arep :form))))))) [11];
        assume !(v:num->num).
                   (holds:(num->num)->form->bool) (v:num->num)
                   (Arep:form) =
                   ((v:num->num) (a:num) IN
                    (IMAGE:(form->num)->(form->bool)->num->bool)
                    (gform:form->num)
                    (A:form->bool)) [12];
        assume (FV:form->num->bool) (Arep:form) = {(a:num)} [13];
        assume (sigmapi:bool->num->form->bool) (T:bool) 1 (Arep:form) [14];
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SIGMAPI_FORMSUBST])),14,13,12,11;
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((sigmapi :bool->num->form->bool) (T :bool))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))) (t :term))))) [15]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SIGMA]))),5,4,3,9,10;
      ((((sigmapi :bool->num->form->bool) (F :bool))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((gsentence :(term->form)->form)
        (\(t :term).
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (a :num))
             (t :term)) (V :num->term))) (Arep :form))))) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIGMAPI_GSENTENCE),5,4,3,9,15;
      (((PI :num->form->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((gsentence :(term->form)->form)
        (\(t :term).
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (a :num))
             (t :term)) (V :num->term))) (Arep :form))))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PI]),5,4,3,9,16;
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((=) :(num->bool)->(num->bool)->bool)
          ((FV :form->num->bool)
           ((\(t :term).
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (a :num))
                 (t :term)) (V :num->term))) (Arep :form))) (t :term))))
         ((FVT :term->num->bool) (t :term))))) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC
  [FORMSUBST_FV; EXTENSION; IN_ELIM_THM; IN_SING; valmod; UNWIND_THM2])),5,4,3,9;
      ((((=) :(num->bool)->(num->bool)->bool)
        ((FV :form->num->bool)
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))
       (EMPTY :num->bool)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FV_GSENTENCE),5,4,3,9,18;
      ((closed :form->bool)
       ((gsentence :(term->form)->form)
        (\(t :term).
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (a :num))
             (t :term)) (V :num->term))) (Arep :form))))) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [closed]),5,4,3,9,19;
      (((!) :(form->bool)->bool)
       (\(G :form).
        ((((==>) :bool->bool->bool)
          ((((=) :form->form->bool)
            ((gsentence :(term->form)->form)
             (\(t :term).
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (a :num))
                  (t :term)) (V :num->term))) (Arep :form)))))
           (G :form)))
         ((((==>) :bool->bool->bool)
           ((((=) :bool->bool->bool)
             ((arithtrue :form->bool) (G :form)))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (G :form)))))
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((PI :num->form->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (G :form))) ((closed :form->bool) (G :form))))
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((!) :(form->bool)->bool)
                (\(p :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        ((PI :num->form->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (closed :form->bool))))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool)) (p :form))))
                  ((arithtrue :form->bool) (p :form))))))
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (G :form)))))
            ((((==>) :bool->bool->bool)
              (((!) :(form->bool)->bool)
               (\(p :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       ((SIGMA :num->form->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (closed :form->bool))))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (p :form)))) ((arithtrue :form->bool) (p :form))))))
             (((~) :bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((Not :form->form) (G :form))))))))))) [21]
      proof
        let G be form;
        assume ((((=) :form->form->bool)
                 ((gsentence :(term->form)->form)
                  (\(t :term).
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a :num)) (t :term)) (V :num->term)))
                    (Arep :form))))) (G :form)) [22];
        assume ((((=) :bool->bool->bool)
                 ((arithtrue :form->bool) (G :form)))
                (((~) :bool->bool)
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (G :form)))) [23];
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (G :form)))
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((PI :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          ((((==>) :bool->bool->bool) ((closed :form->bool) (G :form)))
           ((((==>) :bool->bool->bool)
             (((PI :num->form->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (G :form))) (F :bool))))) [24]
        proof
          assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (G :form)) [25];
          assume (((!) :(form->bool)->bool)
                  (\(p :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          ((PI :num->form->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (closed :form->bool))))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p :form))))
                    ((arithtrue :form->bool) (p :form))))) [26];
          assume (closed:form->bool) (G:form) [27];
          assume (PI:num->form->bool) 1 (G:form) [28];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN]),5,4,3,23,22,28,27,26,25;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (G :form))))
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((SIGMA :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          ((((==>) :bool->bool->bool) ((closed :form->bool) (G :form)))
           ((((==>) :bool->bool->bool)
             (((PI :num->form->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (G :form))) (F :bool))))) [29]
        proof
          assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((Not :form->form) (G :form))) [30];
          assume (((!) :(form->bool)->bool)
                  (\(p :form).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          ((SIGMA :num->form->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (closed :form->bool))))
                      ((((|--) :(form->bool)->form->bool)
                        (A :form->bool)) (p :form))))
                    ((arithtrue :form->bool) (p :form))))) [31];
          assume (closed:form->bool) (G:form) [32];
          assume (PI:num->form->bool) 1 (G:form) [33];
          (sigmapi:bool->num->form->bool) (F:bool) 1 (G:form) /\
          (closed:form->bool) ((Not:form->form) (G:form)) [34]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [closed; FV; PI]),5,4,3,23,22,33,32,30;
          (SIGMA:num->form->bool) 1 ((Not:form->form) (G:form)) /\
          (closed:form->bool) ((Not:form->form) (G:form)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIGMA; SIGMAPI_CLAUSES]),5,4,3,23,22,33,32,30,34;
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool)
                ((Not :form->form) (G :form)))
               ((SIGMA :num->form->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((IN) :form->(form->bool)->bool)
               ((Not :form->form) (G :form))) (closed :form->bool))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((Not :form->form) (G :form)))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN]),5,4,3,23,22,33,32,30,35;
          (arithtrue:form->bool) ((Not:form->form) (G:form)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,23,22,33,32,31,30,36;
          ((((==>) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (G :form))) (F :bool)) [38]
          proof
            assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    (G :form)) [39];
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (False :form)) [40]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CONSISTENT_ALT]),5,4,3,23,22,33,32,30,39;
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((IN) :form->(form->bool)->bool) (False :form))
                 ((SIGMA :num->form->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((IN) :form->(form->bool)->bool) (False :form))
                (closed :form->bool))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (False :form))) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [closed; IN; SIGMA; SIGMAPI_CLAUSES; FV]),5,4,3,23,22,33,32,30,39,40;
            (arithtrue:form->bool) (False:form) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,3,23,22,33,32,31,30,39,41;
            (arithtrue:form->bool) (False:form) ==> (F:bool) [43]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [arithtrue; holds]),5,4,3,23,22,33,32,31,30,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "arithtrue False") MP_TAC),5,4,3,23,22,33,32,31,30,39,42,43;
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (G :form))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,23,22,33,32,31,30,38;
          ~(arithtrue:form->bool) (G:form) ==> (F:bool) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,23,22,33,32,31,30,44;
          (arithtrue:form->bool) ((Not:form->form) (G:form))
          ==> (F:bool) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (MATCH_MP CLOSED_NOT_TRUE))),5,4,3,23,22,33,32,31,30,45;
          (F:bool) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "arithtrue(Not G)") MP_TAC),5,4,3,23,22,33,32,31,30,37,46;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,23,22,33,32,31,30,47;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,23,22,24,29;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((PI :num->form->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((gsentence :(term->form)->form)
            (\(t :term).
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (a :num))
                 (t :term)) (V :num->term))) (Arep :form))))))
         ((closed :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form)))))))
       ((((/\) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((PI :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((gsentence :(term->form)->form)
             (\(t :term).
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (a :num))
                  (t :term)) (V :num->term))) (Arep :form))))))))
        ((((==>) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   ((SIGMA :num->form->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (closed :form->bool))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p :form)))) ((arithtrue :form->bool) (p :form))))))
         (((~) :bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form)
            ((gsentence :(term->form)->form)
             (\(t :term).
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (a :num))
                  (t :term)) (V :num->term))) (Arep :form)))))))))) [48]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "G = gsentence (\\t. formsubst ((a |-> t) V) Arep)")),5,4,3,9,21;
      ((((/\) :bool->bool->bool)
        (((PI :num->form->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))
       ((((/\) :bool->bool->bool)
         ((closed :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form))))))
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((PI :num->form->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((gsentence :(term->form)->form)
              (\(t :term).
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form))))))
           ((closed :form->bool)
            ((gsentence :(term->form)->form)
             (\(t :term).
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (a :num))
                  (t :term)) (V :num->term))) (Arep :form)))))))
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(p :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      ((PI :num->form->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (closed :form->bool))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p :form)))) ((arithtrue :form->bool) (p :form))))))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((gsentence :(term->form)->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a :num)) (t :term)) (V :num->term)))
                 (Arep :form))))))))
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((SIGMA :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((Not :form->form)
              ((gsentence :(term->form)->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a :num)) (t :term)) (V :num->term)))
                 (Arep :form)))))))))))) [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,9,17,20,48;
      ((((/\) :bool->bool->bool)
        (((PI :num->form->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))
       ((((/\) :bool->bool->bool)
         ((closed :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form))))))
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((PI :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((gsentence :(term->form)->form)
              (\(t :term).
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((SIGMA :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((Not :form->form)
             ((gsentence :(term->form)->form)
              (\(t :term).
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form))))))))))) [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "a /\\ b /\\ (a /\\ b ==> c /\\ d) ==> a /\\ b /\\ c /\\ d"))),5,4,3,9,49;
      ((((/\) :bool->bool->bool)
        (((PI :num->form->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((gsentence :(term->form)->form)
          (\(t :term).
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (a :num))
               (t :term)) (V :num->term))) (Arep :form))))))
       ((((/\) :bool->bool->bool)
         ((closed :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form))))))
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((PI :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           ((((/\) :bool->bool->bool)
             ((arithtrue :form->bool)
              ((gsentence :(term->form)->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a :num)) (t :term)) (V :num->term)))
                 (Arep :form))))))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((gsentence :(term->form)->form)
               (\(t :term).
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a :num)) (t :term)) (V :num->term)))
                 (Arep :form)))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((SIGMA :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((Not :form->form)
             ((gsentence :(term->form)->form)
              (\(t :term).
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form))))))))))) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,50;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "gsentence (\\t. formsubst ((a |-> t) V) Arep)")),5,4,3,9,51;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a :num)) (t :term)) (V :num->term))) (Arep :form))))
             ((((IN) :num->(num->bool)->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (t :term)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))
       ((((=) :bool->bool->bool)
         ((arithtrue :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form))))))
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form)))))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         (((PI :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(p :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      ((PI :num->form->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (closed :form->bool))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p :form)))) ((arithtrue :form->bool) (p :form))))))
            ((((/\) :bool->bool->bool)
              ((arithtrue :form->bool) (G :form)))
             (((~) :bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (G :form))))))
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((SIGMA :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((Not :form->form) (G :form))))))))))) [52]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),5,4,3,7,8;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               ((\(t :term).
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (a :num)) (t :term)) (V :num->term)))
                  (Arep :form))) (t :term))))
             ((((IN) :num->(num->bool)->bool)
               (((termval :(num->num)->term->num) (v :num->num))
                (t :term)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))
       ((((=) :bool->bool->bool)
         ((arithtrue :form->bool)
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form))))))
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((gsentence :(term->form)->form)
           (\(t :term).
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a :num))
                (t :term)) (V :num->term))) (Arep :form)))))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         (((PI :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(p :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      ((PI :num->form->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (closed :form->bool))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   (p :form)))) ((arithtrue :form->bool) (p :form))))))
            ((((/\) :bool->bool->bool)
              ((arithtrue :form->bool) (G :form)))
             (((~) :bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               (G :form))))))
          ((((==>) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(p :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((SIGMA :num->form->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (closed :form->bool))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  (p :form)))) ((arithtrue :form->bool) (p :form))))))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((Not :form->form) (G :form))))))))))) [53]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,52;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "A:form->bool";
     parse_term "\\t. formsubst ((a |-> t) V) Arep"] GSENTENCE_FIX)),5,4,3,53;
  ((((==>) :bool->bool->bool)
    (((?) :(form->bool)->bool)
     (\(p :form).
      (((?) :(num->bool)->bool)
       (\(x :num).
        ((((/\) :bool->bool->bool)
          (((SIGMA :num->form->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (p :form)))
         ((((/\) :bool->bool->bool)
           ((((=) :(num->bool)->(num->bool)->bool)
             ((FV :form->num->bool) (p :form)))
            ((((INSERT) :num->(num->bool)->num->bool) (x :num))
             (EMPTY :num->bool))))
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (p :form)))
             ((((IN) :num->(num->bool)->bool) ((v :num->num) (x :num)))
              (((IMAGE :(form->num)->(form->bool)->num->bool)
                (gform :form->num)) (A :form->bool)))))))))))))
   (((?) :(form->bool)->bool)
    (\(G :form).
     ((((/\) :bool->bool->bool)
       (((PI :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
      ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
       ((((/\) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(p :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((PI :num->form->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   (closed :form->bool))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))) ((arithtrue :form->bool) (p :form))))))
          ((((/\) :bool->bool->bool)
            ((arithtrue :form->bool) (G :form)))
           (((~) :bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (G :form))))))
        ((((==>) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   ((SIGMA :num->form->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((IN) :form->(form->bool)->bool) (p :form))
                  (closed :form->bool))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (p :form)))) ((arithtrue :form->bool) (p :form))))))
         (((~) :bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (G :form))))))))))) [54] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "Arep:form")
     (X_CHOOSE_THEN (parse_term "a:num") STRIP_ASSUME_TAC))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sound_for; INTER; IN_ELIM_THM; DEFINABLE_BY_ONEVAR]),54;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some more familiar variants.                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_SOUND_SENTENCE = Miz3_inline.prove
 (`consistent A /\ complete_for (sigmapi (~b) n INTER closed) A
   ==> sound_for (sigmapi b n INTER closed) A`,
  ("@binding:Arithmetic/godel.ml:512:4:COMPLETE_SOUND_SENTENCE:0", {miz|parameter b be bool;
parameter n be num;
parameter A be form->bool;
(consistent:(form->bool)->bool) (A:form->bool) /\
(complete_for:(form->bool)->(form->bool)->bool)
((sigmapi:bool->num->form->bool) (~(b:bool)) (n:num) INTER
 (closed:form->bool))
(A:form->bool)
==> (sound_for:(form->bool)->(form->bool)->bool)
    ((sigmapi:bool->num->form->bool) (b:bool) (n:num) INTER
     (closed:form->bool))
    (A:form->bool) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((~) :bool->bool)
       ((((/\) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((Not :form->form) (p :form))))))))
   ((((==>) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form)))
            ((closed :form->bool) (p :form))))
          ((arithtrue :form->bool) (p :form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
             (p :form))) ((closed :form->bool) (p :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))) ((arithtrue :form->bool) (p :form))))))) [2]
  proof
    assume (((!) :(form->bool)->bool)
            (\(p :form).
             (((~) :bool->bool)
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (p :form)))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((Not :form->form) (p :form))))))) [3];
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool)
                 (((~) :bool->bool) (b :bool))) (n :num))
               ((Not :form->form) (p :form))))
             ((closed :form->bool) ((Not :form->form) (p :form)))))
           ((arithtrue :form->bool) ((Not :form->form) (p :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (p :form)))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form))) ((closed :form->bool) (p :form))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form)))) ((arithtrue :form->bool) (p :form)))))) [4]
    proof
      let p be form;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               (p :form)))
             ((((=) :(num->bool)->(num->bool)->bool)
               ((FV :form->num->bool) (p :form))) (EMPTY :num->bool))))
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             (((~) :bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (p :form)))))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (p :form)))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form)))
            ((((=) :(num->bool)->(num->bool)->bool)
              ((FV :form->num->bool) (p :form))) (EMPTY :num->bool))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form))))
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),3;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
               (p :form)))
             ((closed :form->bool) ((Not :form->form) (p :form)))))
           ((arithtrue :form->bool) ((Not :form->form) (p :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (p :form)))))
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
              (p :form))) ((closed :form->bool) (p :form))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (p :form)))) ((arithtrue :form->bool) (p :form)))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [closed; FV; arithtrue; holds]),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SIGMAPI_CLAUSES]),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th ->
     then_ (X_GEN_TAC (parse_term "p:form"))
       (MP_TAC (SPEC (parse_term "Not p") th)))),3,4;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((~) :bool->bool)
         ((((/\) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p :form)))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (p :form))))))))
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form)))
            ((closed :form->bool) (p :form))))
          ((arithtrue :form->bool) (p :form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            (p :form))) ((closed :form->bool) (p :form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
      ((arithtrue :form->bool) (p :form)))))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(form->bool)->bool)
        (\(p :form).
         ((((/\) :bool->bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (p :form)))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((Not :form->form) (p :form))))))))
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((sigmapi :bool->num->form->bool)
                (((~) :bool->bool) (b :bool))) (n :num)) (p :form)))
            ((closed :form->bool) (p :form))))
          ((arithtrue :form->bool) (p :form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((sigmapi :bool->num->form->bool) (b :bool)) (n :num))
            (p :form))) ((closed :form->bool) (p :form))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
      ((arithtrue :form->bool) (p :form)))))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_EXISTS_THM]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [consistent; sound_for; complete_for; IN; INTER; IN_ELIM_THM]),8;
|miz}));;

let G1_TRAD = Miz3_inline.prove
 (`!A. consistent A /\
       complete_for (SIGMA 1 INTER closed) A /\
       definable_by (SIGMA 1) (IMAGE gform A)
       ==> ?G. PI 1 G /\ closed G /\ arithtrue G /\ ~(A |-- G) /\
               (sound_for (SIGMA 1 INTER closed) A ==> ~(A |-- Not G))`,
  ("@binding:Arithmetic/godel.ml:523:4:G1_TRAD:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((consistent :(form->bool)->bool) (A :form->bool)))
     ((((/\) :bool->bool->bool)
       (((complete_for :(form->bool)->(form->bool)->bool)
         ((((INTER) :(form->bool)->(form->bool)->form->bool)
           ((SIGMA :num->form->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (closed :form->bool))) (A :form->bool)))
      (((definable_by :(form->bool)->(num->bool)->bool)
        ((SIGMA :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((IMAGE :(form->num)->(form->bool)->num->bool)
         (gform :form->num)) (A :form->bool))))))
   (((?) :(form->bool)->bool)
    (\(G :form).
     ((((/\) :bool->bool->bool)
       (((PI :num->form->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
      ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
       ((((/\) :bool->bool->bool) ((arithtrue :form->bool) (G :form)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (G :form))))
         ((((==>) :bool->bool->bool)
           (((sound_for :(form->bool)->(form->bool)->bool)
             ((((INTER) :(form->bool)->(form->bool)->form->bool)
               ((SIGMA :num->form->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (closed :form->bool))) (A :form->bool)))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((Not :form->form) (G :form)))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      (((definable_by :(form->bool)->(num->bool)->bool)
        (((sigmapi :bool->num->form->bool) (T :bool))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((IMAGE :(form->num)->(form->bool)->num->bool)
         (gform :form->num)) (A :form->bool))))
     ((((==>) :bool->bool->bool)
       (((complete_for :(form->bool)->(form->bool)->bool)
         ((((INTER) :(form->bool)->(form->bool)->form->bool)
           (((sigmapi :bool->num->form->bool) (T :bool))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (closed :form->bool))) (A :form->bool)))
      ((((==>) :bool->bool->bool)
        ((consistent :(form->bool)->bool) (A :form->bool)))
       (((?) :(form->bool)->bool)
        (\(G :form).
         ((((/\) :bool->bool->bool)
           (((PI :num->form->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (G :form)))
          ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
           ((((/\) :bool->bool->bool)
             ((arithtrue :form->bool) (G :form)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (G :form))))
             ((((==>) :bool->bool->bool)
               (((sound_for :(form->bool)->(form->bool)->bool)
                 ((((INTER) :(form->bool)->(form->bool)->form->bool)
                   (((sigmapi :bool->num->form->bool) (T :bool))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (closed :form->bool))) (A :form->bool)))
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((Not :form->form) (G :form)))))))))))))))) [2]
  proof
    let A be form->bool;
    assume (definable_by:(form->bool)->(num->bool)->bool)
           ((sigmapi:bool->num->form->bool) (T:bool) 1)
           ((IMAGE:(form->num)->(form->bool)->num->bool)
            (gform:form->num)
           (A:form->bool)) [3];
    assume (complete_for:(form->bool)->(form->bool)->bool)
           ((sigmapi:bool->num->form->bool) (T:bool) 1 INTER
            (closed:form->bool))
           (A:form->bool) [4];
    assume (consistent:(form->bool)->bool) (A:form->bool) [5];
    (((!) :(form->bool)->bool)
    (\(G :form).
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((sigmapi :bool->num->form->bool) (F :bool))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
     ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
      ((((/\) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((sound_for :(form->bool)->(form->bool)->bool)
            ((((INTER) :(form->bool)->(form->bool)->form->bool)
              (((sigmapi :bool->num->form->bool) (F :bool))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (closed :form->bool))) (A :form->bool)))
         ((((/\) :bool->bool->bool)
           ((arithtrue :form->bool) (G :form)))
          (((~) :bool->bool)
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (G :form))))))
       ((((==>) :bool->bool->bool)
         (((sound_for :(form->bool)->(form->bool)->bool)
           ((((INTER) :(form->bool)->(form->bool)->form->bool)
             (((sigmapi :bool->num->form->bool) (T :bool))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (closed :form->bool))) (A :form->bool)))
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (G :form)))))))))
    ((((/\) :bool->bool->bool)
     ((((sigmapi :bool->num->form->bool) (F :bool))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (G :form)))
    ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
     ((((/\) :bool->bool->bool) ((arithtrue :form->bool) (G :form)))
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (G :form))))
       ((((==>) :bool->bool->bool)
         (((sound_for :(form->bool)->(form->bool)->bool)
           ((((INTER) :(form->bool)->(form->bool)->form->bool)
             (((sigmapi :bool->num->form->bool) (T :bool))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (closed :form->bool))) (A :form->bool)))
        (((~) :bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((Not :form->form) (G :form)))))))))))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [COMPLETE_SOUND_SENTENCE]),5,4,3;
    ((((==>) :bool->bool->bool)
      (((?) :(form->bool)->bool)
       (\(G :form).
        ((((/\) :bool->bool->bool)
          ((((sigmapi :bool->num->form->bool) (F :bool))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (G :form)))
         ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
          ((((/\) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              (((sound_for :(form->bool)->(form->bool)->bool)
                ((((INTER) :(form->bool)->(form->bool)->form->bool)
                  (((sigmapi :bool->num->form->bool) (F :bool))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (closed :form->bool))) (A :form->bool)))
             ((((/\) :bool->bool->bool)
               ((arithtrue :form->bool) (G :form)))
              (((~) :bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                (G :form))))))
           ((((==>) :bool->bool->bool)
             (((sound_for :(form->bool)->(form->bool)->bool)
               ((((INTER) :(form->bool)->(form->bool)->form->bool)
                 (((sigmapi :bool->num->form->bool) (T :bool))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (closed :form->bool))) (A :form->bool)))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((Not :form->form) (G :form)))))))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         ((((sigmapi :bool->num->form->bool) (F :bool))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((arithtrue :form->bool) (G :form)))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (G :form))))
           ((((==>) :bool->bool->bool)
             (((sound_for :(form->bool)->(form->bool)->bool)
               ((((INTER) :(form->bool)->(form->bool)->form->bool)
                 (((sigmapi :bool->num->form->bool) (T :bool))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (closed :form->bool))) (A :form->bool)))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((Not :form->form) (G :form)))))))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,3,6;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((definable_by :(form->bool)->(num->bool)->bool)
          ((SIGMA :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((IMAGE :(form->num)->(form->bool)->num->bool)
           (gform :form->num)) (A :form->bool))))
       (((?) :(form->bool)->bool)
        (\(G :form).
         ((((/\) :bool->bool->bool)
           (((PI :num->form->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (G :form)))
          ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
           ((((/\) :bool->bool->bool)
             ((((==>) :bool->bool->bool)
               (((sound_for :(form->bool)->(form->bool)->bool)
                 ((((INTER) :(form->bool)->(form->bool)->form->bool)
                   ((PI :num->form->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (closed :form->bool))) (A :form->bool)))
              ((((/\) :bool->bool->bool)
                ((arithtrue :form->bool) (G :form)))
               (((~) :bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 (G :form))))))
            ((((==>) :bool->bool->bool)
              (((sound_for :(form->bool)->(form->bool)->bool)
                ((((INTER) :(form->bool)->(form->bool)->form->bool)
                  ((SIGMA :num->form->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (closed :form->bool))) (A :form->bool)))
             (((~) :bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((Not :form->form) (G :form))))))))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         (((PI :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((arithtrue :form->bool) (G :form)))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (G :form))))
           ((((==>) :bool->bool->bool)
             (((sound_for :(form->bool)->(form->bool)->bool)
               ((((INTER) :(form->bool)->(form->bool)->form->bool)
                 (((sigmapi :bool->num->form->bool) (T :bool))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (closed :form->bool))) (A :form->bool)))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((Not :form->form) (G :form)))))))))))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SIGMA; PI]),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "A:form->bool") G1)),5,4,3,8;
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((consistent :(form->bool)->bool) (A :form->bool)))
       ((((/\) :bool->bool->bool)
         (((complete_for :(form->bool)->(form->bool)->bool)
           ((((INTER) :(form->bool)->(form->bool)->form->bool)
             (((sigmapi :bool->num->form->bool) (T :bool))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (closed :form->bool))) (A :form->bool)))
        (((definable_by :(form->bool)->(num->bool)->bool)
          (((sigmapi :bool->num->form->bool) (T :bool))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (((IMAGE :(form->num)->(form->bool)->num->bool)
           (gform :form->num)) (A :form->bool))))))
     (((?) :(form->bool)->bool)
      (\(G :form).
       ((((/\) :bool->bool->bool)
         (((PI :num->form->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (G :form)))
        ((((/\) :bool->bool->bool) ((closed :form->bool) (G :form)))
         ((((/\) :bool->bool->bool)
           ((arithtrue :form->bool) (G :form)))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (G :form))))
           ((((==>) :bool->bool->bool)
             (((sound_for :(form->bool)->(form->bool)->bool)
               ((((INTER) :(form->bool)->(form->bool)->form->bool)
                 (((sigmapi :bool->num->form->bool) (T :bool))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (closed :form->bool))) (A :form->bool)))
            (((~) :bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((Not :form->form) (G :form)))))))))))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SIGMA]),9;
|miz}));;

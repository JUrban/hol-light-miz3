(* ========================================================================= *)
(* First order logic based on the language of arithmetic.                    *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Syntax of terms.                                                          *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("++",(20,"right"));;
parse_as_infix("**",(22,"right"));;

let term_INDUCT,term_RECURSION = define_type
  "term = Z
        | V num
        | Suc term
        | ++ term term
        | ** term term";;

let term_CASES = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:21:4:term_CASES:0" {miz|!(x:term).
    (x:term) = (Z:term) \/
    (?(a:num). (x:term) = (V:num->term) (a:num)) \/
    (?(a:term). (x:term) = (Suc:term->term) (a:term)) \/
    (?(a0:term) (a1:term). (x:term) = (a0:term) ++ (a1:term)) \/
    (?(a0:term) (a1:term). (x:term) = (a0:term) ** (a1:term)) [1] by ACCEPT_TAC (prove_cases_thm term_INDUCT);
|miz});;

let term_DISTINCT = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:23:4:term_DISTINCT:0" {miz|(!(a':num). ~((Z:term) = (V:num->term) (a':num))) /\
(!(a':term). ~((Z:term) = (Suc:term->term) (a':term))) /\
(!(a0':term) (a1':term). ~((Z:term) = (a0':term) ++ (a1':term))) /\
(!(a0':term) (a1':term). ~((Z:term) = (a0':term) ** (a1':term))) /\
(!(a:num) (a':term).
     ~((V:num->term) (a:num) = (Suc:term->term) (a':term))) /\
(!(a:num) (a0':term) (a1':term).
     ~((V:num->term) (a:num) = (a0':term) ++ (a1':term))) /\
(!(a:num) (a0':term) (a1':term).
     ~((V:num->term) (a:num) = (a0':term) ** (a1':term))) /\
(!(a:term) (a0':term) (a1':term).
     ~((Suc:term->term) (a:term) = (a0':term) ++ (a1':term))) /\
(!(a:term) (a0':term) (a1':term).
     ~((Suc:term->term) (a:term) = (a0':term) ** (a1':term))) /\
(!(a0:term) (a1:term) (a0':term) (a1':term).
     ~((a0:term) ++ (a1:term) = (a0':term) ** (a1':term))) [1] by ACCEPT_TAC (distinctness "term");
|miz});;

let term_INJ = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:25:4:term_INJ:0" {miz|(!(a:num) (a':num).
     ((V:num->term) (a:num) = (V:num->term) (a':num)) =
     (a:num) =
     (a':num)) /\
(!(a:term) (a':term).
     ((Suc:term->term) (a:term) = (Suc:term->term) (a':term)) =
     (a:term) =
     (a':term)) /\
(!(a0:term) (a1:term) (a0':term) (a1':term).
     ((a0:term) ++ (a1:term) = (a0':term) ++ (a1':term)) =
     ((a0:term) = (a0':term) /\ (a1:term) = (a1':term))) /\
(!(a0:term) (a1:term) (a0':term) (a1':term).
     ((a0:term) ** (a1:term) = (a0':term) ** (a1':term)) =
     ((a0:term) = (a0':term) /\ (a1:term) = (a1':term))) [1] by ACCEPT_TAC (injectivity "term");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Syntax of formulas.                                                       *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("===",(18,"right"));;
parse_as_infix("<<",(18,"right"));;
parse_as_infix("<<=",(18,"right"));;

parse_as_infix("&&",(16,"right"));;
parse_as_infix("||",(15,"right"));;
parse_as_infix("-->",(14,"right"));;
parse_as_infix("<->",(13,"right"));;

let form_INDUCT,form_RECURSION = define_type
  "form = False
        | True
        | === term term
        | << term term
        | <<= term term
        | Not form
        | && form form
        | || form form
        | --> form form
        | <-> form form
        | !! num form
        | ?? num form";;

let form_CASES = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:54:4:form_CASES:0" {miz|(((!) :(form->bool)->bool)
 (\(x :form).
  ((((\/) :bool->bool->bool)
    ((((=) :form->form->bool) (x :form)) (False :form)))
   ((((\/) :bool->bool->bool)
     ((((=) :form->form->bool) (x :form)) (True :form)))
    ((((\/) :bool->bool->bool)
      (((?) :(term->bool)->bool)
       (\(a0 :term).
        (((?) :(term->bool)->bool)
         (\(a1 :term).
          ((((=) :form->form->bool) (x :form))
           ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))
     ((((\/) :bool->bool->bool)
       (((?) :(term->bool)->bool)
        (\(a0 :term).
         (((?) :(term->bool)->bool)
          (\(a1 :term).
           ((((=) :form->form->bool) (x :form))
            ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))
      ((((\/) :bool->bool->bool)
        (((?) :(term->bool)->bool)
         (\(a0 :term).
          (((?) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :form->form->bool) (x :form))
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))
       ((((\/) :bool->bool->bool)
         (((?) :(form->bool)->bool)
          (\(a :form).
           ((((=) :form->form->bool) (x :form))
            ((Not :form->form) (a :form))))))
        ((((\/) :bool->bool->bool)
          (((?) :(form->bool)->bool)
           (\(a0 :form).
            (((?) :(form->bool)->bool)
             (\(a1 :form).
              ((((=) :form->form->bool) (x :form))
               ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))
         ((((\/) :bool->bool->bool)
           (((?) :(form->bool)->bool)
            (\(a0 :form).
             (((?) :(form->bool)->bool)
              (\(a1 :form).
               ((((=) :form->form->bool) (x :form))
                ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))
          ((((\/) :bool->bool->bool)
            (((?) :(form->bool)->bool)
             (\(a0 :form).
              (((?) :(form->bool)->bool)
               (\(a1 :form).
                ((((=) :form->form->bool) (x :form))
                 ((((-->) :form->form->form) (a0 :form)) (a1 :form))))))))
           ((((\/) :bool->bool->bool)
             (((?) :(form->bool)->bool)
              (\(a0 :form).
               (((?) :(form->bool)->bool)
                (\(a1 :form).
                 ((((=) :form->form->bool) (x :form))
                  ((((<->) :form->form->form) (a0 :form)) (a1 :form))))))))
            ((((\/) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(a0 :num).
                (((?) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((=) :form->form->bool) (x :form))
                   (((!! :num->form->form) (a0 :num)) (a1 :form))))))))
             (((?) :(num->bool)->bool)
              (\(a0 :num).
               (((?) :(form->bool)->bool)
                (\(a1 :form).
                 ((((=) :form->form->bool) (x :form))
                  (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [1] by ACCEPT_TAC (prove_cases_thm form_INDUCT);
|miz});;

let form_DISTINCT = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:56:4:form_DISTINCT:0" {miz|((((/\) :bool->bool->bool)
  (((~) :bool->bool)
   ((((=) :form->form->bool) (False :form)) (True :form))))
 ((((/\) :bool->bool->bool)
   (((!) :(term->bool)->bool)
    (\(a0' :term).
     (((!) :(term->bool)->bool)
      (\(a1' :term).
       (((~) :bool->bool)
        ((((=) :form->form->bool) (False :form))
         ((((===) :term->term->form) (a0' :term)) (a1' :term)))))))))
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a0' :term).
      (((!) :(term->bool)->bool)
       (\(a1' :term).
        (((~) :bool->bool)
         ((((=) :form->form->bool) (False :form))
          ((((<<) :term->term->form) (a0' :term)) (a1' :term)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0' :term).
       (((!) :(term->bool)->bool)
        (\(a1' :term).
         (((~) :bool->bool)
          ((((=) :form->form->bool) (False :form))
           ((((<<=) :term->term->form) (a0' :term)) (a1' :term)))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(a' :form).
        (((~) :bool->bool)
         ((((=) :form->form->bool) (False :form))
          ((Not :form->form) (a' :form)))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a0' :form).
         (((!) :(form->bool)->bool)
          (\(a1' :form).
           (((~) :bool->bool)
            ((((=) :form->form->bool) (False :form))
             ((((&&) :form->form->form) (a0' :form)) (a1' :form)))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0' :form).
          (((!) :(form->bool)->bool)
           (\(a1' :form).
            (((~) :bool->bool)
             ((((=) :form->form->bool) (False :form))
              ((((||) :form->form->form) (a0' :form)) (a1' :form)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0' :form).
           (((!) :(form->bool)->bool)
            (\(a1' :form).
             (((~) :bool->bool)
              ((((=) :form->form->bool) (False :form))
               ((((-->) :form->form->form) (a0' :form)) (a1' :form)))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0' :form).
            (((!) :(form->bool)->bool)
             (\(a1' :form).
              (((~) :bool->bool)
               ((((=) :form->form->bool) (False :form))
                ((((<->) :form->form->form) (a0' :form)) (a1' :form)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(a0' :num).
             (((!) :(form->bool)->bool)
              (\(a1' :form).
               (((~) :bool->bool)
                ((((=) :form->form->bool) (False :form))
                 (((!! :num->form->form) (a0' :num)) (a1' :form)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(a0' :num).
              (((!) :(form->bool)->bool)
               (\(a1' :form).
                (((~) :bool->bool)
                 ((((=) :form->form->bool) (False :form))
                  (((?? :num->form->form) (a0' :num)) (a1' :form)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0' :term).
               (((!) :(term->bool)->bool)
                (\(a1' :term).
                 (((~) :bool->bool)
                  ((((=) :form->form->bool) (True :form))
                   ((((===) :term->term->form) (a0' :term))
                    (a1' :term)))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(a0' :term).
                (((!) :(term->bool)->bool)
                 (\(a1' :term).
                  (((~) :bool->bool)
                   ((((=) :form->form->bool) (True :form))
                    ((((<<) :term->term->form) (a0' :term))
                     (a1' :term)))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(term->bool)->bool)
                (\(a0' :term).
                 (((!) :(term->bool)->bool)
                  (\(a1' :term).
                   (((~) :bool->bool)
                    ((((=) :form->form->bool) (True :form))
                     ((((<<=) :term->term->form) (a0' :term))
                      (a1' :term)))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(form->bool)->bool)
                 (\(a' :form).
                  (((~) :bool->bool)
                   ((((=) :form->form->bool) (True :form))
                    ((Not :form->form) (a' :form)))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(a0' :form).
                   (((!) :(form->bool)->bool)
                    (\(a1' :form).
                     (((~) :bool->bool)
                      ((((=) :form->form->bool) (True :form))
                       ((((&&) :form->form->form) (a0' :form))
                        (a1' :form)))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(a0' :form).
                    (((!) :(form->bool)->bool)
                     (\(a1' :form).
                      (((~) :bool->bool)
                       ((((=) :form->form->bool) (True :form))
                        ((((||) :form->form->form) (a0' :form))
                         (a1' :form)))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(a0' :form).
                     (((!) :(form->bool)->bool)
                      (\(a1' :form).
                       (((~) :bool->bool)
                        ((((=) :form->form->bool) (True :form))
                         ((((-->) :form->form->form) (a0' :form))
                          (a1' :form)))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(form->bool)->bool)
                     (\(a0' :form).
                      (((!) :(form->bool)->bool)
                       (\(a1' :form).
                        (((~) :bool->bool)
                         ((((=) :form->form->bool) (True :form))
                          ((((<->) :form->form->form) (a0' :form))
                           (a1' :form)))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(a0' :num).
                       (((!) :(form->bool)->bool)
                        (\(a1' :form).
                         (((~) :bool->bool)
                          ((((=) :form->form->bool) (True :form))
                           (((!! :num->form->form) (a0' :num))
                            (a1' :form)))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(a0' :num).
                        (((!) :(form->bool)->bool)
                         (\(a1' :form).
                          (((~) :bool->bool)
                           ((((=) :form->form->bool) (True :form))
                            (((?? :num->form->form) (a0' :num))
                             (a1' :form)))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(term->bool)->bool)
                        (\(a0 :term).
                         (((!) :(term->bool)->bool)
                          (\(a1 :term).
                           (((!) :(term->bool)->bool)
                            (\(a0' :term).
                             (((!) :(term->bool)->bool)
                              (\(a1' :term).
                               (((~) :bool->bool)
                                ((((=) :form->form->bool)
                                  ((((===) :term->term->form)
                                    (a0 :term)) (a1 :term)))
                                 ((((<<) :term->term->form)
                                   (a0' :term)) (a1' :term)))))))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(term->bool)->bool)
                         (\(a0 :term).
                          (((!) :(term->bool)->bool)
                           (\(a1 :term).
                            (((!) :(term->bool)->bool)
                             (\(a0' :term).
                              (((!) :(term->bool)->bool)
                               (\(a1' :term).
                                (((~) :bool->bool)
                                 ((((=) :form->form->bool)
                                   ((((===) :term->term->form)
                                     (a0 :term)) (a1 :term)))
                                  ((((<<=) :term->term->form)
                                    (a0' :term)) (a1' :term)))))))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(term->bool)->bool)
                          (\(a0 :term).
                           (((!) :(term->bool)->bool)
                            (\(a1 :term).
                             (((!) :(form->bool)->bool)
                              (\(a' :form).
                               (((~) :bool->bool)
                                ((((=) :form->form->bool)
                                  ((((===) :term->term->form)
                                    (a0 :term)) (a1 :term)))
                                 ((Not :form->form) (a' :form)))))))))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(term->bool)->bool)
                           (\(a0 :term).
                            (((!) :(term->bool)->bool)
                             (\(a1 :term).
                              (((!) :(form->bool)->bool)
                               (\(a0' :form).
                                (((!) :(form->bool)->bool)
                                 (\(a1' :form).
                                  (((~) :bool->bool)
                                   ((((=) :form->form->bool)
                                     ((((===) :term->term->form)
                                       (a0 :term)) (a1 :term)))
                                    ((((&&) :form->form->form)
                                      (a0' :form)) (a1' :form)))))))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(term->bool)->bool)
                            (\(a0 :term).
                             (((!) :(term->bool)->bool)
                              (\(a1 :term).
                               (((!) :(form->bool)->bool)
                                (\(a0' :form).
                                 (((!) :(form->bool)->bool)
                                  (\(a1' :form).
                                   (((~) :bool->bool)
                                    ((((=) :form->form->bool)
                                      ((((===) :term->term->form)
                                        (a0 :term)) (a1 :term)))
                                     ((((||) :form->form->form)
                                       (a0' :form)) (a1' :form)))))))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(term->bool)->bool)
                             (\(a0 :term).
                              (((!) :(term->bool)->bool)
                               (\(a1 :term).
                                (((!) :(form->bool)->bool)
                                 (\(a0' :form).
                                  (((!) :(form->bool)->bool)
                                   (\(a1' :form).
                                    (((~) :bool->bool)
                                     ((((=) :form->form->bool)
                                       ((((===) :term->term->form)
                                         (a0 :term)) (a1 :term)))
                                      ((((-->) :form->form->form)
                                        (a0' :form)) (a1' :form)))))))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(term->bool)->bool)
                              (\(a0 :term).
                               (((!) :(term->bool)->bool)
                                (\(a1 :term).
                                 (((!) :(form->bool)->bool)
                                  (\(a0' :form).
                                   (((!) :(form->bool)->bool)
                                    (\(a1' :form).
                                     (((~) :bool->bool)
                                      ((((=) :form->form->bool)
                                        ((((===) :term->term->form)
                                          (a0 :term)) (a1 :term)))
                                       ((((<->) :form->form->form)
                                         (a0' :form)) (a1' :form)))))))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(term->bool)->bool)
                               (\(a0 :term).
                                (((!) :(term->bool)->bool)
                                 (\(a1 :term).
                                  (((!) :(num->bool)->bool)
                                   (\(a0' :num).
                                    (((!) :(form->bool)->bool)
                                     (\(a1' :form).
                                      (((~) :bool->bool)
                                       ((((=) :form->form->bool)
                                         ((((===) :term->term->form)
                                           (a0 :term)) (a1 :term)))
                                        (((!! :num->form->form)
                                          (a0' :num)) (a1' :form)))))))))))))
                             ((((/\) :bool->bool->bool)
                               (((!) :(term->bool)->bool)
                                (\(a0 :term).
                                 (((!) :(term->bool)->bool)
                                  (\(a1 :term).
                                   (((!) :(num->bool)->bool)
                                    (\(a0' :num).
                                     (((!) :(form->bool)->bool)
                                      (\(a1' :form).
                                       (((~) :bool->bool)
                                        ((((=) :form->form->bool)
                                          ((((===) :term->term->form)
                                            (a0 :term)) (a1 :term)))
                                         (((?? :num->form->form)
                                           (a0' :num)) (a1' :form)))))))))))))
                              ((((/\) :bool->bool->bool)
                                (((!) :(term->bool)->bool)
                                 (\(a0 :term).
                                  (((!) :(term->bool)->bool)
                                   (\(a1 :term).
                                    (((!) :(term->bool)->bool)
                                     (\(a0' :term).
                                      (((!) :(term->bool)->bool)
                                       (\(a1' :term).
                                        (((~) :bool->bool)
                                         ((((=) :form->form->bool)
                                           ((((<<) :term->term->form)
                                             (a0 :term)) (a1 :term)))
                                          ((((<<=) :term->term->form)
                                            (a0' :term)) (a1' :term)))))))))))))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(term->bool)->bool)
                                  (\(a0 :term).
                                   (((!) :(term->bool)->bool)
                                    (\(a1 :term).
                                     (((!) :(form->bool)->bool)
                                      (\(a' :form).
                                       (((~) :bool->bool)
                                        ((((=) :form->form->bool)
                                          ((((<<) :term->term->form)
                                            (a0 :term)) (a1 :term)))
                                         ((Not :form->form) (a' :form)))))))))))
                                ((((/\) :bool->bool->bool)
                                  (((!) :(term->bool)->bool)
                                   (\(a0 :term).
                                    (((!) :(term->bool)->bool)
                                     (\(a1 :term).
                                      (((!) :(form->bool)->bool)
                                       (\(a0' :form).
                                        (((!) :(form->bool)->bool)
                                         (\(a1' :form).
                                          (((~) :bool->bool)
                                           ((((=) :form->form->bool)
                                             ((((<<) :term->term->form)
                                               (a0 :term)) (a1 :term)))
                                            ((((&&) :form->form->form)
                                              (a0' :form)) (a1' :form)))))))))))))
                                 ((((/\) :bool->bool->bool)
                                   (((!) :(term->bool)->bool)
                                    (\(a0 :term).
                                     (((!) :(term->bool)->bool)
                                      (\(a1 :term).
                                       (((!) :(form->bool)->bool)
                                        (\(a0' :form).
                                         (((!) :(form->bool)->bool)
                                          (\(a1' :form).
                                           (((~) :bool->bool)
                                            ((((=) :form->form->bool)
                                              ((((<<) :term->term->form)
                                                (a0 :term)) (a1 :term)))
                                             ((((||) :form->form->form)
                                               (a0' :form))
                                              (a1' :form)))))))))))))
                                  ((((/\) :bool->bool->bool)
                                    (((!) :(term->bool)->bool)
                                     (\(a0 :term).
                                      (((!) :(term->bool)->bool)
                                       (\(a1 :term).
                                        (((!) :(form->bool)->bool)
                                         (\(a0' :form).
                                          (((!) :(form->bool)->bool)
                                           (\(a1' :form).
                                            (((~) :bool->bool)
                                             ((((=) :form->form->bool)
                                               ((((<<) :term->term->form)
                                                 (a0 :term))
                                                (a1 :term)))
                                              ((((-->) :form->form->form)
                                                (a0' :form))
                                               (a1' :form)))))))))))))
                                   ((((/\) :bool->bool->bool)
                                     (((!) :(term->bool)->bool)
                                      (\(a0 :term).
                                       (((!) :(term->bool)->bool)
                                        (\(a1 :term).
                                         (((!) :(form->bool)->bool)
                                          (\(a0' :form).
                                           (((!) :(form->bool)->bool)
                                            (\(a1' :form).
                                             (((~) :bool->bool)
                                              ((((=) :form->form->bool)
                                                ((((<<) :term->term->form)
                                                  (a0 :term))
                                                 (a1 :term)))
                                               ((((<->) :form->form->form)
                                                 (a0' :form))
                                                (a1' :form)))))))))))))
                                    ((((/\) :bool->bool->bool)
                                      (((!) :(term->bool)->bool)
                                       (\(a0 :term).
                                        (((!) :(term->bool)->bool)
                                         (\(a1 :term).
                                          (((!) :(num->bool)->bool)
                                           (\(a0' :num).
                                            (((!) :(form->bool)->bool)
                                             (\(a1' :form).
                                              (((~) :bool->bool)
                                               ((((=) :form->form->bool)
                                                 ((((<<) :term->term->form)
                                                   (a0 :term))
                                                  (a1 :term)))
                                                (((!! :num->form->form)
                                                  (a0' :num))
                                                 (a1' :form)))))))))))))
                                     ((((/\) :bool->bool->bool)
                                       (((!) :(term->bool)->bool)
                                        (\(a0 :term).
                                         (((!) :(term->bool)->bool)
                                          (\(a1 :term).
                                           (((!) :(num->bool)->bool)
                                            (\(a0' :num).
                                             (((!) :(form->bool)->bool)
                                              (\(a1' :form).
                                               (((~) :bool->bool)
                                                ((((=) :form->form->bool)
                                                  ((((<<) :term->term->form)
                                                    (a0 :term))
                                                   (a1 :term)))
                                                 (((?? :num->form->form)
                                                   (a0' :num))
                                                  (a1' :form)))))))))))))
                                      ((((/\) :bool->bool->bool)
                                        (((!) :(term->bool)->bool)
                                         (\(a0 :term).
                                          (((!) :(term->bool)->bool)
                                           (\(a1 :term).
                                            (((!) :(form->bool)->bool)
                                             (\(a' :form).
                                              (((~) :bool->bool)
                                               ((((=) :form->form->bool)
                                                 ((((<<=) :term->term->form)
                                                   (a0 :term))
                                                  (a1 :term)))
                                                ((Not :form->form)
                                                 (a' :form)))))))))))
                                       ((((/\) :bool->bool->bool)
                                         (((!) :(term->bool)->bool)
                                          (\(a0 :term).
                                           (((!) :(term->bool)->bool)
                                            (\(a1 :term).
                                             (((!) :(form->bool)->bool)
                                              (\(a0' :form).
                                               (((!) :(form->bool)->bool)
                                                (\(a1' :form).
                                                 (((~) :bool->bool)
                                                  ((((=) :form->form->bool)
                                                    ((((<<=) :term->term->form)
                                                      (a0 :term))
                                                     (a1 :term)))
                                                   ((((&&) :form->form->form)
                                                     (a0' :form))
                                                    (a1' :form)))))))))))))
                                        ((((/\) :bool->bool->bool)
                                          (((!) :(term->bool)->bool)
                                           (\(a0 :term).
                                            (((!) :(term->bool)->bool)
                                             (\(a1 :term).
                                              (((!) :(form->bool)->bool)
                                               (\(a0' :form).
                                                (((!) :(form->bool)->bool)
                                                 (\(a1' :form).
                                                  (((~) :bool->bool)
                                                   ((((=) :form->form->bool)
                                                     ((((<<=) :term->term->form)
                                                       (a0 :term))
                                                      (a1 :term)))
                                                    ((((||) :form->form->form)
                                                      (a0' :form))
                                                     (a1' :form)))))))))))))
                                         ((((/\) :bool->bool->bool)
                                           (((!) :(term->bool)->bool)
                                            (\(a0 :term).
                                             (((!) :(term->bool)->bool)
                                              (\(a1 :term).
                                               (((!) :(form->bool)->bool)
                                                (\(a0' :form).
                                                 (((!) :(form->bool)->bool)
                                                  (\(a1' :form).
                                                   (((~) :bool->bool)
                                                    ((((=) :form->form->bool)
                                                      ((((<<=) :term->term->form)
                                                        (a0 :term))
                                                       (a1 :term)))
                                                     ((((-->) :form->form->form)
                                                       (a0' :form))
                                                      (a1' :form)))))))))))))
                                          ((((/\) :bool->bool->bool)
                                            (((!) :(term->bool)->bool)
                                             (\(a0 :term).
                                              (((!) :(term->bool)->bool)
                                               (\(a1 :term).
                                                (((!) :(form->bool)->bool)
                                                 (\(a0' :form).
                                                  (((!) :(form->bool)->bool)
                                                   (\(a1' :form).
                                                    (((~) :bool->bool)
                                                     ((((=) :form->form->bool)
                                                       ((((<<=) :term->term->form)
                                                         (a0 :term))
                                                        (a1 :term)))
                                                      ((((<->) :form->form->form)
                                                        (a0' :form))
                                                       (a1' :form)))))))))))))
                                           ((((/\) :bool->bool->bool)
                                             (((!) :(term->bool)->bool)
                                              (\(a0 :term).
                                               (((!) :(term->bool)->bool)
                                                (\(a1 :term).
                                                 (((!) :(num->bool)->bool)
                                                  (\(a0' :num).
                                                   (((!) :(form->bool)->bool)
                                                    (\(a1' :form).
                                                     (((~) :bool->bool)
                                                      ((((=) :form->form->bool)
                                                        ((((<<=) :term->term->form)
                                                          (a0 :term))
                                                         (a1 :term)))
                                                       (((!! :num->form->form)
                                                         (a0' :num))
                                                        (a1' :form)))))))))))))
                                            ((((/\) :bool->bool->bool)
                                              (((!) :(term->bool)->bool)
                                               (\(a0 :term).
                                                (((!) :(term->bool)->bool)
                                                 (\(a1 :term).
                                                  (((!) :(num->bool)->bool)
                                                   (\(a0' :num).
                                                    (((!) :(form->bool)->bool)
                                                     (\(a1' :form).
                                                      (((~) :bool->bool)
                                                       ((((=) :form->form->bool)
                                                         ((((<<=) :term->term->form)
                                                           (a0 :term))
                                                          (a1 :term)))
                                                        (((?? :num->form->form)
                                                          (a0' :num))
                                                         (a1' :form)))))))))))))
                                             ((((/\) :bool->bool->bool)
                                               (((!) :(form->bool)->bool)
                                                (\(a :form).
                                                 (((!) :(form->bool)->bool)
                                                  (\(a0' :form).
                                                   (((!) :(form->bool)->bool)
                                                    (\(a1' :form).
                                                     (((~) :bool->bool)
                                                      ((((=) :form->form->bool)
                                                        ((Not :form->form)
                                                         (a :form)))
                                                       ((((&&) :form->form->form)
                                                         (a0' :form))
                                                        (a1' :form)))))))))))
                                              ((((/\) :bool->bool->bool)
                                                (((!) :(form->bool)->bool)
                                                 (\(a :form).
                                                  (((!) :(form->bool)->bool)
                                                   (\(a0' :form).
                                                    (((!) :(form->bool)->bool)
                                                     (\(a1' :form).
                                                      (((~) :bool->bool)
                                                       ((((=) :form->form->bool)
                                                         ((Not :form->form)
                                                          (a :form)))
                                                        ((((||) :form->form->form)
                                                          (a0' :form))
                                                         (a1' :form)))))))))))
                                               ((((/\) :bool->bool->bool)
                                                 (((!) :(form->bool)->bool)
                                                  (\(a :form).
                                                   (((!) :(form->bool)->bool)
                                                    (\(a0' :form).
                                                     (((!) :(form->bool)->bool)
                                                      (\(a1' :form).
                                                       (((~) :bool->bool)
                                                        ((((=) :form->form->bool)
                                                          ((Not :form->form)
                                                           (a :form)))
                                                         ((((-->) :form->form->form)
                                                           (a0' :form))
                                                          (a1' :form)))))))))))
                                                ((((/\) :bool->bool->bool)
                                                  (((!) :(form->bool)->bool)
                                                   (\(a :form).
                                                    (((!) :(form->bool)->bool)
                                                     (\(a0' :form).
                                                      (((!) :(form->bool)->bool)
                                                       (\(a1' :form).
                                                        (((~) :bool->bool)
                                                         ((((=) :form->form->bool)
                                                           ((Not :form->form)
                                                            (a :form)))
                                                          ((((<->) :form->form->form)
                                                            (a0' :form))
                                                           (a1' :form)))))))))))
                                                 ((((/\) :bool->bool->bool)
                                                   (((!) :(form->bool)->bool)
                                                    (\(a :form).
                                                     (((!) :(num->bool)->bool)
                                                      (\(a0' :num).
                                                       (((!) :(form->bool)->bool)
                                                        (\(a1' :form).
                                                         (((~) :bool->bool)
                                                          ((((=) :form->form->bool)
                                                            ((Not :form->form)
                                                             (a :form)))
                                                           (((!! :num->form->form)
                                                             (a0' :num))
                                                            (a1' :form)))))))))))
                                                  ((((/\) :bool->bool->bool)
                                                    (((!) :(form->bool)->bool)
                                                     (\(a :form).
                                                      (((!) :(num->bool)->bool)
                                                       (\(a0' :num).
                                                        (((!) :(form->bool)->bool)
                                                         (\(a1' :form).
                                                          (((~) :bool->bool)
                                                           ((((=) :form->form->bool)
                                                             ((Not :form->form)
                                                              (a :form)))
                                                            (((?? :num->form->form)
                                                              (a0' :num))
                                                             (a1' :form)))))))))))
                                                   ((((/\) :bool->bool->bool)
                                                     (((!) :(form->bool)->bool)
                                                      (\(a0 :form).
                                                       (((!) :(form->bool)->bool)
                                                        (\(a1 :form).
                                                         (((!) :(form->bool)->bool)
                                                          (\(a0' :form).
                                                           (((!) :(form->bool)->bool)
                                                            (\(a1' :form).
                                                             (((~) :bool->bool)
                                                              ((((=) :form->form->bool)
                                                                ((((&&) :form->form->form)
                                                                  (a0 :form))
                                                                 (a1 :form)))
                                                               ((((||) :form->form->form)
                                                                 (a0' :form))
                                                                (a1' :form)))))))))))))
                                                    ((((/\) :bool->bool->bool)
                                                      (((!) :(form->bool)->bool)
                                                       (\(a0 :form).
                                                        (((!) :(form->bool)->bool)
                                                         (\(a1 :form).
                                                          (((!) :(form->bool)->bool)
                                                           (\(a0' :form).
                                                            (((!) :(form->bool)->bool)
                                                             (\(a1' :form).
                                                              (((~) :bool->bool)
                                                               ((((=) :form->form->bool)
                                                                 ((((&&) :form->form->form)
                                                                   (a0 :form))
                                                                  (a1 :form)))
                                                                ((((-->) :form->form->form)
                                                                  (a0' :form))
                                                                 (a1' :form)))))))))))))
                                                     ((((/\) :bool->bool->bool)
                                                       (((!) :(form->bool)->bool)
                                                        (\(a0 :form).
                                                         (((!) :(form->bool)->bool)
                                                          (\(a1 :form).
                                                           (((!) :(form->bool)->bool)
                                                            (\(a0' :form).
                                                             (((!) :(form->bool)->bool)
                                                              (\(a1' :form).
                                                               (((~) :bool->bool)
                                                                ((((=) :form->form->bool)
                                                                  ((((&&) :form->form->form)
                                                                    (a0 :form))
                                                                   (a1 :form)))
                                                                 ((((<->) :form->form->form)
                                                                   (a0' :form))
                                                                  (a1' :form)))))))))))))
                                                      ((((/\) :bool->bool->bool)
                                                        (((!) :(form->bool)->bool)
                                                         (\(a0 :form).
                                                          (((!) :(form->bool)->bool)
                                                           (\(a1 :form).
                                                            (((!) :(num->bool)->bool)
                                                             (\(a0' :num).
                                                              (((!) :(form->bool)->bool)
                                                               (\(a1' :form).
                                                                (((~) :bool->bool)
                                                                 ((((=) :form->form->bool)
                                                                   ((((&&) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                  (((!! :num->form->form)
                                                                    (a0' :num))
                                                                   (a1' :form)))))))))))))
                                                       ((((/\) :bool->bool->bool)
                                                         (((!) :(form->bool)->bool)
                                                          (\(a0 :form).
                                                           (((!) :(form->bool)->bool)
                                                            (\(a1 :form).
                                                             (((!) :(num->bool)->bool)
                                                              (\(a0' :num).
                                                               (((!) :(form->bool)->bool)
                                                                (\(a1' :form).
                                                                 (((~) :bool->bool)
                                                                  ((((=) :form->form->bool)
                                                                    ((((&&) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                   (((?? :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                        ((((/\) :bool->bool->bool)
                                                          (((!) :(form->bool)->bool)
                                                           (\(a0 :form).
                                                            (((!) :(form->bool)->bool)
                                                             (\(a1 :form).
                                                              (((!) :(form->bool)->bool)
                                                               (\(a0' :form).
                                                                (((!) :(form->bool)->bool)
                                                                 (\(a1' :form).
                                                                  (((~) :bool->bool)
                                                                   ((((=) :form->form->bool)
                                                                    ((((||) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    ((((-->) :form->form->form)
                                                                    (a0' :form))
                                                                    (a1' :form)))))))))))))
                                                         ((((/\) :bool->bool->bool)
                                                           (((!) :(form->bool)->bool)
                                                            (\(a0 :form).
                                                             (((!) :(form->bool)->bool)
                                                              (\(a1 :form).
                                                               (((!) :(form->bool)->bool)
                                                                (\(a0' :form).
                                                                 (((!) :(form->bool)->bool)
                                                                  (\(a1' :form).
                                                                   (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((||) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    ((((<->) :form->form->form)
                                                                    (a0' :form))
                                                                    (a1' :form)))))))))))))
                                                          ((((/\) :bool->bool->bool)
                                                            (((!) :(form->bool)->bool)
                                                             (\(a0 :form).
                                                              (((!) :(form->bool)->bool)
                                                               (\(a1 :form).
                                                                (((!) :(num->bool)->bool)
                                                                 (\(a0' :num).
                                                                  (((!) :(form->bool)->bool)
                                                                   (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((||) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((!! :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                           ((((/\) :bool->bool->bool)
                                                             (((!) :(form->bool)->bool)
                                                              (\(a0 :form).
                                                               (((!) :(form->bool)->bool)
                                                                (\(a1 :form).
                                                                 (((!) :(num->bool)->bool)
                                                                  (\(a0' :num).
                                                                   (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((||) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((?? :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                            ((((/\) :bool->bool->bool)
                                                              (((!) :(form->bool)->bool)
                                                               (\(a0 :form).
                                                                (((!) :(form->bool)->bool)
                                                                 (\(a1 :form).
                                                                  (((!) :(form->bool)->bool)
                                                                   (\(a0' :form).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((-->) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    ((((<->) :form->form->form)
                                                                    (a0' :form))
                                                                    (a1' :form)))))))))))))
                                                             ((((/\) :bool->bool->bool)
                                                               (((!) :(form->bool)->bool)
                                                                (\(a0 :form).
                                                                 (((!) :(form->bool)->bool)
                                                                  (\(a1 :form).
                                                                   (((!) :(num->bool)->bool)
                                                                    (\(a0' :num).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((-->) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((!! :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                              ((((/\) :bool->bool->bool)
                                                                (((!) :(form->bool)->bool)
                                                                 (\(a0 :form).
                                                                  (((!) :(form->bool)->bool)
                                                                   (\(a1 :form).
                                                                    (((!) :(num->bool)->bool)
                                                                    (\(a0' :num).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((-->) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((?? :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                               ((((/\) :bool->bool->bool)
                                                                 (((!) :(form->bool)->bool)
                                                                  (\(a0 :form).
                                                                   (((!) :(form->bool)->bool)
                                                                    (\(a1 :form).
                                                                    (((!) :(num->bool)->bool)
                                                                    (\(a0' :num).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((<->) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((!! :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                                ((((/\) :bool->bool->bool)
                                                                  (((!) :(form->bool)->bool)
                                                                   (\(a0 :form).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1 :form).
                                                                    (((!) :(num->bool)->bool)
                                                                    (\(a0' :num).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    ((((<->) :form->form->form)
                                                                    (a0 :form))
                                                                    (a1 :form)))
                                                                    (((?? :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form)))))))))))))
                                                                 (((!) :(num->bool)->bool)
                                                                  (\(a0 :num).
                                                                   (((!) :(form->bool)->bool)
                                                                    (\(a1 :form).
                                                                    (((!) :(num->bool)->bool)
                                                                    (\(a0' :num).
                                                                    (((!) :(form->bool)->bool)
                                                                    (\(a1' :form).
                                                                    (((~) :bool->bool)
                                                                    ((((=) :form->form->bool)
                                                                    (((!! :num->form->form)
                                                                    (a0 :num))
                                                                    (a1 :form)))
                                                                    (((?? :num->form->form)
                                                                    (a0' :num))
                                                                    (a1' :form))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) [1] by ACCEPT_TAC (distinctness "form");
|miz});;

let form_INJ = (Miz3_inline.theorem "@binding:Arithmetic/fol.ml:58:4:form_INJ:0" {miz|((((/\) :bool->bool->bool)
  (((!) :(term->bool)->bool)
   (\(a0 :term).
    (((!) :(term->bool)->bool)
     (\(a1 :term).
      (((!) :(term->bool)->bool)
       (\(a0' :term).
        (((!) :(term->bool)->bool)
         (\(a1' :term).
          ((((=) :bool->bool->bool)
            ((((=) :form->form->bool)
              ((((===) :term->term->form) (a0 :term)) (a1 :term)))
             ((((===) :term->term->form) (a0' :term)) (a1' :term))))
           ((((/\) :bool->bool->bool)
             ((((=) :term->term->bool) (a0 :term)) (a0' :term)))
            ((((=) :term->term->bool) (a1 :term)) (a1' :term)))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :(term->bool)->bool)
    (\(a0 :term).
     (((!) :(term->bool)->bool)
      (\(a1 :term).
       (((!) :(term->bool)->bool)
        (\(a0' :term).
         (((!) :(term->bool)->bool)
          (\(a1' :term).
           ((((=) :bool->bool->bool)
             ((((=) :form->form->bool)
               ((((<<) :term->term->form) (a0 :term)) (a1 :term)))
              ((((<<) :term->term->form) (a0' :term)) (a1' :term))))
            ((((/\) :bool->bool->bool)
              ((((=) :term->term->bool) (a0 :term)) (a0' :term)))
             ((((=) :term->term->bool) (a1 :term)) (a1' :term)))))))))))))
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        (((!) :(term->bool)->bool)
         (\(a0' :term).
          (((!) :(term->bool)->bool)
           (\(a1' :term).
            ((((=) :bool->bool->bool)
              ((((=) :form->form->bool)
                ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))
               ((((<<=) :term->term->form) (a0' :term)) (a1' :term))))
             ((((/\) :bool->bool->bool)
               ((((=) :term->term->bool) (a0 :term)) (a0' :term)))
              ((((=) :term->term->bool) (a1 :term)) (a1' :term)))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(a :form).
       (((!) :(form->bool)->bool)
        (\(a' :form).
         ((((=) :bool->bool->bool)
           ((((=) :form->form->bool) ((Not :form->form) (a :form)))
            ((Not :form->form) (a' :form))))
          ((((=) :form->form->bool) (a :form)) (a' :form))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(a0 :form).
        (((!) :(form->bool)->bool)
         (\(a1 :form).
          (((!) :(form->bool)->bool)
           (\(a0' :form).
            (((!) :(form->bool)->bool)
             (\(a1' :form).
              ((((=) :bool->bool->bool)
                ((((=) :form->form->bool)
                  ((((&&) :form->form->form) (a0 :form)) (a1 :form)))
                 ((((&&) :form->form->form) (a0' :form)) (a1' :form))))
               ((((/\) :bool->bool->bool)
                 ((((=) :form->form->bool) (a0 :form)) (a0' :form)))
                ((((=) :form->form->bool) (a1 :form)) (a1' :form)))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a0 :form).
         (((!) :(form->bool)->bool)
          (\(a1 :form).
           (((!) :(form->bool)->bool)
            (\(a0' :form).
             (((!) :(form->bool)->bool)
              (\(a1' :form).
               ((((=) :bool->bool->bool)
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form) (a0 :form)) (a1 :form)))
                  ((((||) :form->form->form) (a0' :form)) (a1' :form))))
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool) (a0 :form)) (a0' :form)))
                 ((((=) :form->form->bool) (a1 :form)) (a1' :form)))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            (((!) :(form->bool)->bool)
             (\(a0' :form).
              (((!) :(form->bool)->bool)
               (\(a1' :form).
                ((((=) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form)))
                   ((((-->) :form->form->form) (a0' :form))
                    (a1' :form))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool) (a0 :form)) (a0' :form)))
                  ((((=) :form->form->bool) (a1 :form)) (a1' :form)))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             (((!) :(form->bool)->bool)
              (\(a0' :form).
               (((!) :(form->bool)->bool)
                (\(a1' :form).
                 ((((=) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form)))
                    ((((<->) :form->form->form) (a0' :form))
                     (a1' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool) (a0 :form)) (a0' :form)))
                   ((((=) :form->form->bool) (a1 :form)) (a1' :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(a0 :num).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              (((!) :(num->bool)->bool)
               (\(a0' :num).
                (((!) :(form->bool)->bool)
                 (\(a1' :form).
                  ((((=) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      (((!! :num->form->form) (a0 :num)) (a1 :form)))
                     (((!! :num->form->form) (a0' :num)) (a1' :form))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool) (a0 :num)) (a0' :num)))
                    ((((=) :form->form->bool) (a1 :form)) (a1' :form)))))))))))))
         (((!) :(num->bool)->bool)
          (\(a0 :num).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             (((!) :(num->bool)->bool)
              (\(a0' :num).
               (((!) :(form->bool)->bool)
                (\(a1' :form).
                 ((((=) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((?? :num->form->form) (a0 :num)) (a1 :form)))
                    (((?? :num->form->form) (a0' :num)) (a1' :form))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool) (a0 :num)) (a0' :num)))
                   ((((=) :form->form->bool) (a1 :form)) (a1' :form))))))))))))))))))))) [1] by ACCEPT_TAC (injectivity "form");
|miz});;

(* ------------------------------------------------------------------------- *)
(* Semantics of terms and formulas in the standard model.                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|->",(22,"right"));;

let valmod = new_definition
  `(x |-> a) (v:A->B) = \y. if y = x then a else v(y)`;;

let termval = new_recursive_definition term_RECURSION
  `(termval v Z = 0) /\
   (termval v (V n) = v(n)) /\
   (termval v (Suc t) = SUC (termval v t)) /\
   (termval v (s ++ t) = termval v s + termval v t) /\
   (termval v (s ** t) = termval v s * termval v t)`;;

let holds = new_recursive_definition form_RECURSION
  `(holds v False <=> F) /\
   (holds v True <=> T) /\
   (holds v (s === t) <=> (termval v s = termval v t)) /\
   (holds v (s << t) <=> (termval v s < termval v t)) /\
   (holds v (s <<= t) <=> (termval v s <= termval v t)) /\
   (holds v (Not p) <=> ~(holds v p)) /\
   (holds v (p && q) <=> holds v p /\ holds v q) /\
   (holds v (p || q) <=> holds v p \/ holds v q) /\
   (holds v (p --> q) <=> holds v p ==> holds v q) /\
   (holds v (p <-> q) <=> (holds v p <=> holds v q)) /\
   (holds v (!! x p) <=> !a. holds ((x|->a) v) p) /\
   (holds v (?? x p) <=> ?a. holds ((x|->a) v) p)`;;

let arithtrue = new_definition
  `arithtrue p <=> !v. holds v p`;;

let VALMOD = Miz3_inline.prove
 (`!v x y a. ((x |-> y) v) a = if a = x then y else v(a)`,
  ("@binding:Arithmetic/fol.ml:93:4:VALMOD:0", {miz|(((!) :((?162882->?162866)->bool)->bool)
 (\(v :?162882->?162866).
  (((!) :(?162882->bool)->bool)
   (\(x :?162882).
    (((!) :(?162866->bool)->bool)
     (\(y :?162866).
      (((!) :(?162882->bool)->bool)
       (\(a :?162882).
        ((((=) :?162866->?162866->bool)
          ((((((|->) :?162882->?162866->(?162882->?162866)->?162882->?162866)
              (x :?162882)) (y :?162866)) (v :?162882->?162866))
           (a :?162882)))
         ((((COND :bool->?162866->?162866->?162866)
            ((((=) :?162882->?162882->bool) (a :?162882)) (x :?162882)))
           (y :?162866)) ((v :?162882->?162866) (a :?162882)))))))))))) [1] by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_BASIC = Miz3_inline.prove
 (`!v x y. (x |-> y) v x = y`,
  ("@binding:Arithmetic/fol.ml:97:4:VALMOD_BASIC:0", {miz|(((!) :((?162899->?162896)->bool)->bool)
 (\(v :?162899->?162896).
  (((!) :(?162899->bool)->bool)
   (\(x :?162899).
    (((!) :(?162896->bool)->bool)
     (\(y :?162896).
      ((((=) :?162896->?162896->bool)
        ((((((|->) :?162899->?162896->(?162899->?162896)->?162899->?162896)
            (x :?162899)) (y :?162896)) (v :?162899->?162896))
         (x :?162899))) (y :?162896)))))))) [1] by REWRITE_TAC [valmod];
|miz}));;

let VALMOD_VALMOD_BASIC = Miz3_inline.prove
 (`!v a b x. (x |-> a) ((x |-> b) v) = (x |-> a) v`,
  ("@binding:Arithmetic/fol.ml:101:4:VALMOD_VALMOD_BASIC:0", {miz|(((!) :((?162937->?162936)->bool)->bool)
 (\(v :?162937->?162936).
  (((!) :(?162936->bool)->bool)
   (\(a :?162936).
    (((!) :(?162936->bool)->bool)
     (\(b :?162936).
      (((!) :(?162937->bool)->bool)
       (\(x :?162937).
        ((((=) :(?162937->?162936)->(?162937->?162936)->bool)
          (((((|->) :?162937->?162936->(?162937->?162936)->?162937->?162936)
             (x :?162937)) (a :?162936))
           (((((|->) :?162937->?162936->(?162937->?162936)->?162937->?162936)
              (x :?162937)) (b :?162936)) (v :?162937->?162936))))
         (((((|->) :?162937->?162936->(?162937->?162936)->?162937->?162936)
            (x :?162937)) (a :?162936)) (v :?162937->?162936))))))))))) [1]
proof
  !(b:?162936) (a:?162936) (x:?162937) (x':?162937) (v:?162937->?162936).
      (if (x':?162937) = (x:?162937)
       then (a:?162936)
       else if (x':?162937) = (x:?162937)
            then (b:?162936)
            else (v:?162937->?162936) (x':?162937)) =
      (if (x':?162937) = (x:?162937)
       then (a:?162936)
       else (v:?162937->?162936) (x':?162937)) [2]
  proof
    let b a be ?162936;
    let x x' be ?162937;
    let v be ?162937->?162936;
    (x':?162937) = (x:?162937)
    ==> (a:?162936) =
        (if (T:bool)
         then (a:?162936)
         else (v:?162937->?162936) (x':?162937)) [3]
    proof
      assume (x':?162937) = (x:?162937) [4];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
    ~((x':?162937) = (x:?162937))
    ==> (if (F:bool)
         then (b:?162936)
         else (v:?162937->?162936) (x':?162937)) =
        (if (F:bool)
         then (a:?162936)
         else (v:?162937->?162936) (x':?162937)) [5]
    proof
      assume ~((x':?162937) = (x:?162937)) [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  !(v:?162937->?162936) (a:?162936) (b:?162936) (x:?162937) 
      (x':?162937).
      (if (x':?162937) = (x:?162937)
       then (a:?162936)
       else if (x':?162937) = (x:?162937)
            then (b:?162936)
            else (v:?162937->?162936) (x':?162937)) =
      (if (x':?162937) = (x:?162937)
       then (a:?162936)
       else (v:?162937->?162936) (x':?162937)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),7;
|miz}));;

let VALMOD_REPEAT = Miz3_inline.prove
 (`!v x. (x |-> v(x)) v = v`,
  ("@binding:Arithmetic/fol.ml:106:4:VALMOD_REPEAT:0", {miz|(((!) :((?162957->?162953)->bool)->bool)
 (\(v :?162957->?162953).
  (((!) :(?162957->bool)->bool)
   (\(x :?162957).
    ((((=) :(?162957->?162953)->(?162957->?162953)->bool)
      (((((|->) :?162957->?162953->(?162957->?162953)->?162957->?162953)
         (x :?162957)) ((v :?162957->?162953) (x :?162957)))
       (v :?162957->?162953))) (v :?162957->?162953)))))) [1]
proof
  !(v:?162957->?162953) (x:?162957) (x':?162957).
      (if (x':?162957) = (x:?162957)
       then (v:?162957->?162953) (x:?162957)
       else (v:?162957->?162953) (x':?162957)) =
      (v:?162957->?162953) (x':?162957) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),2;
|miz}));;

let FORALL_VALMOD = Miz3_inline.prove
 (`!x. (!v a. P((x |-> a) v)) <=> (!v. P v)`,
  ("@binding:Arithmetic/fol.ml:110:4:FORALL_VALMOD:0", {miz|parameter P be (?162976->?162975)->bool;
(((!) :(?162976->bool)->bool)
 (\(x :?162976).
  ((((=) :bool->bool->bool)
    (((!) :((?162976->?162975)->bool)->bool)
     (\(v :?162976->?162975).
      (((!) :(?162975->bool)->bool)
       (\(a :?162975).
        ((P :(?162976->?162975)->bool)
         (((((|->) :?162976->?162975->(?162976->?162975)->?162976->?162975)
            (x :?162976)) (a :?162975)) (v :?162976->?162975))))))))
   (((!) :((?162976->?162975)->bool)->bool)
    (\(v :?162976->?162975).
     ((P :(?162976->?162975)->bool) (v :?162976->?162975))))))) [1] by MESON_TAC [VALMOD_REPEAT];
|miz}));;

let VALMOD_SWAP = Miz3_inline.prove
 (`!v x y a b.
     ~(x = y) ==> ((x |-> a) ((y |-> b) v) = (y |-> b) ((x |-> a) v))`,
  ("@binding:Arithmetic/fol.ml:114:4:VALMOD_SWAP:0", {miz|(((!) :((?163031->?163030)->bool)->bool)
 (\(v :?163031->?163030).
  (((!) :(?163031->bool)->bool)
   (\(x :?163031).
    (((!) :(?163031->bool)->bool)
     (\(y :?163031).
      (((!) :(?163030->bool)->bool)
       (\(a :?163030).
        (((!) :(?163030->bool)->bool)
         (\(b :?163030).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :?163031->?163031->bool) (x :?163031))
              (y :?163031))))
           ((((=) :(?163031->?163030)->(?163031->?163030)->bool)
             (((((|->) :?163031->?163030->(?163031->?163030)->?163031->?163030)
                (x :?163031)) (a :?163030))
              (((((|->) :?163031->?163030->(?163031->?163030)->?163031->?163030)
                 (y :?163031)) (b :?163030)) (v :?163031->?163030))))
            (((((|->) :?163031->?163030->(?163031->?163030)->?163031->?163030)
               (y :?163031)) (b :?163030))
             (((((|->) :?163031->?163030->(?163031->?163030)->?163031->?163030)
                (x :?163031)) (a :?163030)) (v :?163031->?163030))))))))))))))) [1]
proof
  !(v:?163031->?163030) (x:?163031) (y:?163031) (a:?163030) (b:?163030).
      ~((x:?163031) = (y:?163031))
      ==> (!(x':?163031).
               (if (x':?163031) = (x:?163031)
                then (a:?163030)
                else if (x':?163031) = (y:?163031)
                     then (b:?163030)
                     else (v:?163031->?163030) (x':?163031)) =
               (if (x':?163031) = (y:?163031)
                then (b:?163030)
                else if (x':?163031) = (x:?163031)
                     then (a:?163030)
                     else (v:?163031->?163030) (x':?163031))) [2]
    by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),2;
|miz}));;

let VALMOD_TRIVIAL = Miz3_inline.prove
 (`!v x. v x = t ==> (x |-> t) v = v`,
  ("@binding:Arithmetic/fol.ml:119:4:VALMOD_TRIVIAL:0", {miz|parameter t be ?163053;
(((!) :((?163054->?163053)->bool)->bool)
 (\(v :?163054->?163053).
  (((!) :(?163054->bool)->bool)
   (\(x :?163054).
    ((((==>) :bool->bool->bool)
      ((((=) :?163053->?163053->bool)
        ((v :?163054->?163053) (x :?163054))) (t :?163053)))
     ((((=) :(?163054->?163053)->(?163054->?163053)->bool)
       (((((|->) :?163054->?163053->(?163054->?163053)->?163054->?163053)
          (x :?163054)) (t :?163053)) (v :?163054->?163053)))
      (v :?163054->?163053))))))) [1]
proof
  !(v:?163054->?163053) (x:?163054).
      (v:?163054->?163053) (x:?163054) = (t:?163053)
      ==> (!(x':?163054).
               (if (x':?163054) = (x:?163054)
                then (t:?163053)
                else (v:?163054->?163053) (x':?163054)) =
               (v:?163054->?163053) (x':?163054)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod; FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Assignment.                                                               *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|=>",(22,"right"));;

let assign = new_definition
 `(x |=> a) = (x |-> a) V`;;

let ASSIGN = Miz3_inline.prove
 (`!x y a. (x |=> a) y = if y = x then a else V(y)`,
  ("@binding:Arithmetic/fol.ml:132:4:ASSIGN:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(num->bool)->bool)
   (\(y :num).
    (((!) :(term->bool)->bool)
     (\(a :term).
      ((((=) :term->term->bool)
        (((((|=>) :num->term->num->term) (x :num)) (a :term)) (y :num)))
       ((((COND :bool->term->term->term)
          ((((=) :num->num->bool) (y :num)) (x :num))) (a :term))
        ((V :num->term) (y :num)))))))))) [1] by REWRITE_TAC [assign; valmod];
|miz}));;

let ASSIGN_TRIV = Miz3_inline.prove
 (`!x. (x |=> V x) = V`,
  ("@binding:Arithmetic/fol.ml:136:4:ASSIGN_TRIV:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  ((((=) :(num->term)->(num->term)->bool)
    ((((|=>) :num->term->num->term) (x :num))
     ((V :num->term) (x :num)))) (V :num->term)))) [1] by REWRITE_TAC [VALMOD_REPEAT; assign];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variables in a term and free variables in a formula.                      *)
(* ------------------------------------------------------------------------- *)

let FVT = new_recursive_definition term_RECURSION
  `(FVT Z = {}) /\
   (FVT (V n) = {n}) /\
   (FVT (Suc t) = FVT t) /\
   (FVT (s ++ t) = (FVT s) UNION (FVT t)) /\
   (FVT (s ** t) = (FVT s) UNION (FVT t))`;;

let FV = new_recursive_definition form_RECURSION
  `(FV False = {}) /\
   (FV True = {}) /\
   (FV (s === t) = (FVT s) UNION (FVT t)) /\
   (FV (s << t) = (FVT s) UNION (FVT t)) /\
   (FV (s <<= t) = (FVT s) UNION (FVT t)) /\
   (FV (Not p) = FV p) /\
   (FV (p && q) = (FV p) UNION (FV q)) /\
   (FV (p || q) = (FV p) UNION (FV q)) /\
   (FV (p --> q) = (FV p) UNION (FV q)) /\
   (FV (p <-> q) = (FV p) UNION (FV q)) /\
   (FV (!!x p) = (FV p) DELETE x) /\
   (FV (??x p) = (FV p) DELETE x)`;;

let FVT_FINITE = Miz3_inline.prove
 (`!t. FINITE(FVT t)`,
  ("@binding:Arithmetic/fol.ml:165:4:FVT_FINITE:0", {miz|!(t:term). (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (t:term)) [1]
proof
  (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (Z:term)) /\
  (!(a:num).
       (FINITE:(num->bool)->bool)
       ((FVT:term->num->bool) ((V:num->term) (a:num)))) /\
  (!(a:term).
       (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (a:term))
       ==> (FINITE:(num->bool)->bool)
           ((FVT:term->num->bool) ((Suc:term->term) (a:term)))) /\
  (!(a0:term) (a1:term).
       (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (a0:term)) /\
       (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (a1:term))
       ==> (FINITE:(num->bool)->bool)
           ((FVT:term->num->bool) ((a0:term) ++ (a1:term)))) /\
  (!(a0:term) (a1:term).
       (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (a0:term)) /\
       (FINITE:(num->bool)->bool) ((FVT:term->num->bool) (a1:term))
       ==> (FINITE:(num->bool)->bool)
           ((FVT:term->num->bool) ((a0:term) ** (a1:term)))) [2]
    by SIMP_TAC [FVT; FINITE_RULES; FINITE_INSERT; FINITE_UNION];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),2;
|miz}));;

let FV_FINITE = Miz3_inline.prove
 (`!p. FINITE(FV p)`,
  ("@binding:Arithmetic/fol.ml:170:4:FV_FINITE:0", {miz|!(p:form). (FINITE:(num->bool)->bool) ((FV:form->num->bool) (p:form)) [1]
proof
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool) ((FV :form->num->bool) (False :form))))
   ((((/\) :bool->bool->bool)
     ((FINITE :(num->bool)->bool) ((FV :form->num->bool) (True :form))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((FINITE :(num->bool)->bool)
           ((FV :form->num->bool)
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((FINITE :(num->bool)->bool)
            ((FV :form->num->bool)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((FINITE :(num->bool)->bool)
             ((FV :form->num->bool)
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((FINITE :(num->bool)->bool)
              ((FV :form->num->bool) (a :form))))
            ((FINITE :(num->bool)->bool)
             ((FV :form->num->bool) ((Not :form->form) (a :form))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((FV :form->num->bool) (a0 :form))))
                 ((FINITE :(num->bool)->bool)
                  ((FV :form->num->bool) (a1 :form)))))
               ((FINITE :(num->bool)->bool)
                ((FV :form->num->bool)
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((FV :form->num->bool) (a0 :form))))
                  ((FINITE :(num->bool)->bool)
                   ((FV :form->num->bool) (a1 :form)))))
                ((FINITE :(num->bool)->bool)
                 ((FV :form->num->bool)
                  ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((FV :form->num->bool) (a0 :form))))
                   ((FINITE :(num->bool)->bool)
                    ((FV :form->num->bool) (a1 :form)))))
                 ((FINITE :(num->bool)->bool)
                  ((FV :form->num->bool)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((FV :form->num->bool) (a0 :form))))
                    ((FINITE :(num->bool)->bool)
                     ((FV :form->num->bool) (a1 :form)))))
                  ((FINITE :(num->bool)->bool)
                   ((FV :form->num->bool)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((FV :form->num->bool) (a1 :form))))
                   ((FINITE :(num->bool)->bool)
                    ((FV :form->num->bool)
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((FV :form->num->bool) (a1 :form))))
                  ((FINITE :(num->bool)->bool)
                   ((FV :form->num->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [2]
    by SIMP_TAC [FV; FVT_FINITE; FINITE_RULES; FINITE_DELETE; FINITE_UNION];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Logical axioms.                                                           *)
(* ------------------------------------------------------------------------- *)

let axiom_RULES,axiom_INDUCT,axiom_CASES = new_inductive_definition
 `(!p q. axiom(p --> (q --> p))) /\
  (!p q r. axiom((p --> q --> r) --> (p --> q) --> (p --> r))) /\
  (!p. axiom(((p --> False) --> False) --> p)) /\
  (!x p q. axiom((!!x (p --> q)) --> (!!x p) --> (!!x q))) /\
  (!x p. ~(x IN FV p) ==> axiom(p --> !!x p)) /\
  (!x t. ~(x IN FVT t) ==> axiom(??x (V x === t))) /\
  (!t. axiom(t === t)) /\
  (!s t. axiom((s === t) --> (Suc s === Suc t))) /\
  (!s t u v. axiom(s === t --> u === v --> s ++ u === t ++ v)) /\
  (!s t u v. axiom(s === t --> u === v --> s ** u === t ** v)) /\
  (!s t u v. axiom(s === t --> u === v --> s === u --> t === v)) /\
  (!s t u v. axiom(s === t --> u === v --> s << u --> t << v)) /\
  (!s t u v. axiom(s === t --> u === v --> s <<= u --> t <<= v)) /\
  (!p q. axiom((p <-> q) --> p --> q)) /\
  (!p q. axiom((p <-> q) --> q --> p)) /\
  (!p q. axiom((p --> q) --> (q --> p) --> (p <-> q))) /\
  axiom(True <-> (False --> False)) /\
  (!p. axiom(Not p <-> (p --> False))) /\
  (!p q. axiom((p && q) <-> (p --> q --> False) --> False)) /\
  (!p q. axiom((p || q) <-> Not(Not p && Not q))) /\
  (!x p. axiom((??x p) <-> Not(!!x (Not p))))`;;

(* ------------------------------------------------------------------------- *)
(* Deducibility from additional set of nonlogical axioms.                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("|--",(11,"right"));;

let proves_RULES,proves_INDUCT,proves_CASES = new_inductive_definition
  `(!p. axiom p \/ p IN A ==> A |-- p) /\
   (!p q. A |-- (p --> q) /\ A |-- p ==> A |-- q) /\
   (!p x. A |-- p ==> A |-- (!!x p))`;;

(* ------------------------------------------------------------------------- *)
(* Some lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let TERMVAL_VALUATION = Miz3_inline.prove
 (`!t v v'. (!x. x IN FVT(t) ==> (v'(x) = v(x)))
            ==> (termval v' t = termval v t)`,
  ("@binding:Arithmetic/fol.ml:217:4:TERMVAL_VALUATION:0", {miz|!(t:term) (v:num->num) (v':num->num).
    (!(x:num).
         (x:num) IN (FVT:term->num->bool) (t:term)
         ==> (v':num->num) (x:num) = (v:num->num) (x:num))
    ==> (termval:(num->num)->term->num) (v':num->num) (t:term) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [1]
proof
  !(v':num->num) (v:num->num) (a:num).
      (!(x:num).
           (x:num) = (a:num)
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (v':num->num) (a:num) = (v:num->num) (a:num) [2]
  proof
    let v' v be num->num;
    let a be num;
    assume !(x:num).
               (x:num) = (a:num)
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
  !(v':num->num) (v:num->num) (a:term).
      (!(x:num).
           (x:num) IN (FVT:term->num->bool) (a:term)
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a:term))
      ==> (SUC:num->num)
          ((termval:(num->num)->term->num) (v':num->num) (a:term)) =
          (SUC:num->num)
          ((termval:(num->num)->term->num) (v:num->num) (a:term)) [4]
  proof
    let v' v be num->num;
    let a be term;
    assume !(x:num).
               (x:num) IN (FVT:term->num->bool) (a:term)
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [5];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a:term) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),6,5;
  !(v':num->num) (v:num->num) (a0:term) (a1:term).
      (!(x:num).
           (x:num) IN (FVT:term->num->bool) (a0:term) \/
           (x:num) IN (FVT:term->num->bool) (a1:term)
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a1:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a1:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a1:term))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a0:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a0:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a0:term))
      ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) +
          (termval:(num->num)->term->num) (v':num->num) (a1:term) =
          (termval:(num->num)->term->num) (v:num->num) (a0:term) +
          (termval:(num->num)->term->num) (v:num->num) (a1:term) [7]
  proof
    let v' v be num->num;
    let a0 a1 be term;
    assume !(x:num).
               (x:num) IN (FVT:term->num->bool) (a0:term) \/
               (x:num) IN (FVT:term->num->bool) (a1:term)
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [8];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a1:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a1:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a1:term) [9];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a0:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a0:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a0:term) [10];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),10,9,8;
  !(v':num->num) (v:num->num) (a0:term) (a1:term).
      (!(x:num).
           (x:num) IN (FVT:term->num->bool) (a0:term) \/
           (x:num) IN (FVT:term->num->bool) (a1:term)
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a1:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a1:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a1:term))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a0:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a0:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a0:term))
      ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) *
          (termval:(num->num)->term->num) (v':num->num) (a1:term) =
          (termval:(num->num)->term->num) (v:num->num) (a0:term) *
          (termval:(num->num)->term->num) (v:num->num) (a1:term) [11]
  proof
    let v' v be num->num;
    let a0 a1 be term;
    assume !(x:num).
               (x:num) IN (FVT:term->num->bool) (a0:term) \/
               (x:num) IN (FVT:term->num->bool) (a1:term)
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [12];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a1:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a1:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a1:term) [13];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FVT:term->num->bool) (a0:term)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (termval:(num->num)->term->num) (v':num->num)
                   (a0:term) =
                   (termval:(num->num)->term->num) (v:num->num)
                   (a0:term) [14];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),14,13,12;
  (!(a:num) (v:num->num) (v':num->num).
       (!(x:num).
            (x:num) = (a:num)
            ==> (v':num->num) (x:num) = (v:num->num) (x:num))
       ==> (v':num->num) (a:num) = (v:num->num) (a:num)) /\
  (!(a:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a:term) =
                (termval:(num->num)->term->num) (v:num->num) (a:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN (FVT:term->num->bool) (a:term)
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (SUC:num->num)
                    ((termval:(num->num)->term->num) (v':num->num)
                    (a:term)) =
                    (SUC:num->num)
                    ((termval:(num->num)->term->num) (v:num->num)
                    (a:term)))) /\
  (!(a0:term) (a1:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) =
                (termval:(num->num)->term->num) (v:num->num) (a0:term)) /\
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a1:term) =
                (termval:(num->num)->term->num) (v:num->num) (a1:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN (FVT:term->num->bool) (a0:term) \/
                     (x:num) IN (FVT:term->num->bool) (a1:term)
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (termval:(num->num)->term->num) (v':num->num)
                    (a0:term) +
                    (termval:(num->num)->term->num) (v':num->num)
                    (a1:term) =
                    (termval:(num->num)->term->num) (v:num->num)
                    (a0:term) +
                    (termval:(num->num)->term->num) (v:num->num)
                    (a1:term))) /\
  (!(a0:term) (a1:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) =
                (termval:(num->num)->term->num) (v:num->num) (a0:term)) /\
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a1:term) =
                (termval:(num->num)->term->num) (v:num->num) (a1:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN (FVT:term->num->bool) (a0:term) \/
                     (x:num) IN (FVT:term->num->bool) (a1:term)
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (termval:(num->num)->term->num) (v':num->num)
                    (a0:term) *
                    (termval:(num->num)->term->num) (v':num->num)
                    (a1:term) =
                    (termval:(num->num)->term->num) (v:num->num)
                    (a0:term) *
                    (termval:(num->num)->term->num) (v:num->num)
                    (a1:term))) [15]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,4,7,11;
  (!(v:num->num) (v':num->num).
       (!(x:num).
            (x:num) IN (FVT:term->num->bool) (Z:term)
            ==> (v':num->num) (x:num) = (v:num->num) (x:num))
       ==> (termval:(num->num)->term->num) (v':num->num) (Z:term) =
           (termval:(num->num)->term->num) (v:num->num) (Z:term)) /\
  (!(a:num) (v:num->num) (v':num->num).
       (!(x:num).
            (x:num) IN (FVT:term->num->bool) ((V:num->term) (a:num))
            ==> (v':num->num) (x:num) = (v:num->num) (x:num))
       ==> (termval:(num->num)->term->num) (v':num->num)
           ((V:num->term) (a:num)) =
           (termval:(num->num)->term->num) (v:num->num)
           ((V:num->term) (a:num))) /\
  (!(a:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a:term) =
                (termval:(num->num)->term->num) (v:num->num) (a:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((Suc:term->term) (a:term))
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (termval:(num->num)->term->num) (v':num->num)
                    ((Suc:term->term) (a:term)) =
                    (termval:(num->num)->term->num) (v:num->num)
                    ((Suc:term->term) (a:term)))) /\
  (!(a0:term) (a1:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) =
                (termval:(num->num)->term->num) (v:num->num) (a0:term)) /\
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a1:term) =
                (termval:(num->num)->term->num) (v:num->num) (a1:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((a0:term) ++ (a1:term))
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (termval:(num->num)->term->num) (v':num->num)
                    ((a0:term) ++ (a1:term)) =
                    (termval:(num->num)->term->num) (v:num->num)
                    ((a0:term) ++ (a1:term)))) /\
  (!(a0:term) (a1:term).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a0:term) =
                (termval:(num->num)->term->num) (v:num->num) (a0:term)) /\
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (termval:(num->num)->term->num) (v':num->num) (a1:term) =
                (termval:(num->num)->term->num) (v:num->num) (a1:term))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((a0:term) ** (a1:term))
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (termval:(num->num)->term->num) (v':num->num)
                    ((a0:term) ** (a1:term)) =
                    (termval:(num->num)->term->num) (v:num->num)
                    ((a0:term) ** (a1:term)))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termval; FVT; IN_INSERT; IN_UNION; NOT_IN_EMPTY]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),16;
|miz}));;

let HOLDS_VALUATION = Miz3_inline.prove
 (`!p v v'.
      (!x. x IN (FV p) ==> (v'(x) = v(x)))
      ==> (holds v' p <=> holds v p)`,
  ("@binding:Arithmetic/fol.ml:224:4:HOLDS_VALUATION:0", {miz|!(p:form) (v:num->num) (v':num->num).
    (!(x:num).
         (x:num) IN (FV:form->num->bool) (p:form)
         ==> (v':num->num) (x:num) = (v:num->num) (x:num))
    ==> (holds:(num->num)->form->bool) (v':num->num) (p:form) =
        (holds:(num->num)->form->bool) (v:num->num) (p:form) [1]
proof
  !(v':num->num) (v:num->num) (a0:num) (a1:form).
      (!(x:num).
           (x:num) IN (FV:form->num->bool) (a1:form) /\
           ~((x:num) = (a0:num))
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FV:form->num->bool) (a1:form)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (holds:(num->num)->form->bool) (v':num->num)
                   (a1:form) =
                   (holds:(num->num)->form->bool) (v:num->num)
                   (a1:form))
      ==> (!(a:num).
               (holds:(num->num)->form->bool)
               (\(y:num).
                    if (y:num) = (a0:num)
                    then (a:num)
                    else (v':num->num) (y:num))
               (a1:form)) =
          (!(a:num).
               (holds:(num->num)->form->bool)
               (\(y:num).
                    if (y:num) = (a0:num)
                    then (a:num)
                    else (v:num->num) (y:num))
               (a1:form)) [2]
  proof
    let v' v be num->num;
    let a0 be num;
    let a1 be form;
    assume !(x:num).
               (x:num) IN (FV:form->num->bool) (a1:form) /\
               ~((x:num) = (a0:num))
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [3];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FV:form->num->bool) (a1:form)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (holds:(num->num)->form->bool) (v':num->num)
                   (a1:form) =
                   (holds:(num->num)->form->bool) (v:num->num)
                   (a1:form) [4];
    !(a:num).
        (holds:(num->num)->form->bool)
        (\(y:num).
             if (y:num) = (a0:num)
             then (a:num)
             else (v':num->num) (y:num))
        (a1:form) =
        (holds:(num->num)->form->bool)
        (\(y:num).
             if (y:num) = (a0:num)
             then (a:num)
             else (v:num->num) (y:num))
        (a1:form) [5]
    proof
      let a be num;
      !(x:num).
          (x:num) IN (FV:form->num->bool) (a1:form)
          ==> (\(y:num).
                   if (y:num) = (a0:num)
                   then (a:num)
                   else (v':num->num) (y:num))
              (x:num) =
              (\(y:num).
                   if (y:num) = (a0:num)
                   then (a:num)
                   else (v:num->num) (y:num))
              (x:num) [6]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [])),4,3;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,6;
    (\(a:num).
         (holds:(num->num)->form->bool)
         (\(y:num).
              if (y:num) = (a0:num)
              then (a:num)
              else (v':num->num) (y:num))
         (a1:form)) =
    (\(a:num).
         (holds:(num->num)->form->bool)
         (\(y:num).
              if (y:num) = (a0:num)
              then (a:num)
              else (v:num->num) (y:num))
         (a1:form)) [7] by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,7;
  !(v':num->num) (v:num->num) (a0:num) (a1:form).
      (!(x:num).
           (x:num) IN (FV:form->num->bool) (a1:form) /\
           ~((x:num) = (a0:num))
           ==> (v':num->num) (x:num) = (v:num->num) (x:num))
      ==> (!(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FV:form->num->bool) (a1:form)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (holds:(num->num)->form->bool) (v':num->num)
                   (a1:form) =
                   (holds:(num->num)->form->bool) (v:num->num)
                   (a1:form))
      ==> (?(a:num).
               (holds:(num->num)->form->bool)
               (\(y:num).
                    if (y:num) = (a0:num)
                    then (a:num)
                    else (v':num->num) (y:num))
               (a1:form)) =
          (?(a:num).
               (holds:(num->num)->form->bool)
               (\(y:num).
                    if (y:num) = (a0:num)
                    then (a:num)
                    else (v:num->num) (y:num))
               (a1:form)) [8]
  proof
    let v' v be num->num;
    let a0 be num;
    let a1 be form;
    assume !(x:num).
               (x:num) IN (FV:form->num->bool) (a1:form) /\
               ~((x:num) = (a0:num))
               ==> (v':num->num) (x:num) = (v:num->num) (x:num) [9];
    assume !(v:num->num) (v':num->num).
               (!(x:num).
                    (x:num) IN (FV:form->num->bool) (a1:form)
                    ==> (v':num->num) (x:num) = (v:num->num) (x:num))
               ==> (holds:(num->num)->form->bool) (v':num->num)
                   (a1:form) =
                   (holds:(num->num)->form->bool) (v:num->num)
                   (a1:form) [10];
    !(a:num).
        (holds:(num->num)->form->bool)
        (\(y:num).
             if (y:num) = (a0:num)
             then (a:num)
             else (v':num->num) (y:num))
        (a1:form) =
        (holds:(num->num)->form->bool)
        (\(y:num).
             if (y:num) = (a0:num)
             then (a:num)
             else (v:num->num) (y:num))
        (a1:form) [11]
    proof
      let a be num;
      !(x:num).
          (x:num) IN (FV:form->num->bool) (a1:form)
          ==> (\(y:num).
                   if (y:num) = (a0:num)
                   then (a:num)
                   else (v':num->num) (y:num))
              (x:num) =
              (\(y:num).
                   if (y:num) = (a0:num)
                   then (a:num)
                   else (v:num->num) (y:num))
              (x:num) [12]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [])),10,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),10,9,12;
    (\(a:num).
         (holds:(num->num)->form->bool)
         (\(y:num).
              if (y:num) = (a0:num)
              then (a:num)
              else (v':num->num) (y:num))
         (a1:form)) =
    (\(a:num).
         (holds:(num->num)->form->bool)
         (\(y:num).
              if (y:num) = (a0:num)
              then (a:num)
              else (v:num->num) (y:num))
         (a1:form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),10,9,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),10,9,13;
  (!(a0:num) (a1:form).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FV:form->num->bool) (a1:form)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (holds:(num->num)->form->bool) (v':num->num) (a1:form) =
                (holds:(num->num)->form->bool) (v:num->num) (a1:form))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN (FV:form->num->bool) (a1:form) /\
                     ~((x:num) = (a0:num))
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (!(a:num).
                         (holds:(num->num)->form->bool)
                         (\(y:num).
                              if (y:num) = (a0:num)
                              then (a:num)
                              else (v':num->num) (y:num))
                         (a1:form)) =
                    (!(a:num).
                         (holds:(num->num)->form->bool)
                         (\(y:num).
                              if (y:num) = (a0:num)
                              then (a:num)
                              else (v:num->num) (y:num))
                         (a1:form)))) /\
  (!(a0:num) (a1:form).
       (!(v:num->num) (v':num->num).
            (!(x:num).
                 (x:num) IN (FV:form->num->bool) (a1:form)
                 ==> (v':num->num) (x:num) = (v:num->num) (x:num))
            ==> (holds:(num->num)->form->bool) (v':num->num) (a1:form) =
                (holds:(num->num)->form->bool) (v:num->num) (a1:form))
       ==> (!(v:num->num) (v':num->num).
                (!(x:num).
                     (x:num) IN (FV:form->num->bool) (a1:form) /\
                     ~((x:num) = (a0:num))
                     ==> (v':num->num) (x:num) = (v:num->num) (x:num))
                ==> (?(a:num).
                         (holds:(num->num)->form->bool)
                         (\(y:num).
                              if (y:num) = (a0:num)
                              then (a:num)
                              else (v':num->num) (y:num))
                         (a1:form)) =
                    (?(a:num).
                         (holds:(num->num)->form->bool)
                         (\(y:num).
                              if (y:num) = (a0:num)
                              then (a:num)
                              else (v:num->num) (y:num))
                         (a1:form)))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :((num->num)->bool)->bool)
             (\(v' :num->num).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                    ((v :num->num) (x :num)))))))
               ((((=) :bool->bool->bool)
                 (((holds :(num->num)->form->bool) (v' :num->num))
                  (a1 :form)))
                (((holds :(num->num)->form->bool) (v :num->num))
                 (a1 :form)))))))))
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((!) :((num->num)->bool)->bool)
            (\(v' :num->num).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                  ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                   ((v :num->num) (x :num)))))))
              ((((=) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(a :num).
                  (((holds :(num->num)->form->bool)
                    (((((|->) :num->num->(num->num)->num->num)
                       (a0 :num)) (a :num)) (v' :num->num)))
                   (a1 :form)))))
               (((!) :(num->bool)->bool)
                (\(a :num).
                 (((holds :(num->num)->form->bool)
                   (((((|->) :num->num->(num->num)->num->num)
                      (a0 :num)) (a :num)) (v :num->num))) (a1 :form))))))))))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((!) :((num->num)->bool)->bool)
            (\(v' :num->num).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form))))
                  ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                   ((v :num->num) (x :num)))))))
              ((((=) :bool->bool->bool)
                (((holds :(num->num)->form->bool) (v' :num->num))
                 (a1 :form)))
               (((holds :(num->num)->form->bool) (v :num->num))
                (a1 :form)))))))))
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :((num->num)->bool)->bool)
           (\(v' :num->num).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                 ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                  ((v :num->num) (x :num)))))))
             ((((=) :bool->bool->bool)
               (((?) :(num->bool)->bool)
                (\(a :num).
                 (((holds :(num->num)->form->bool)
                   (((((|->) :num->num->(num->num)->num->num)
                      (a0 :num)) (a :num)) (v' :num->num))) (a1 :form)))))
              (((?) :(num->bool)->bool)
               (\(a :num).
                (((holds :(num->num)->form->bool)
                  (((((|->) :num->num->(num->num)->num->num) (a0 :num))
                    (a :num)) (v :num->num))) (a1 :form)))))))))))))))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod]),14;
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((!) :((num->num)->bool)->bool)
           (\(v' :num->num).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (a0 :term))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) (a1 :term)))))
                 ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                  ((v :num->num) (x :num)))))))
             ((((=) :bool->bool->bool)
               ((((=) :num->num->bool)
                 (((termval :(num->num)->term->num) (v' :num->num))
                  (a0 :term)))
                (((termval :(num->num)->term->num) (v' :num->num))
                 (a1 :term))))
              ((((=) :num->num->bool)
                (((termval :(num->num)->term->num) (v :num->num))
                 (a0 :term)))
               (((termval :(num->num)->term->num) (v :num->num))
                (a1 :term))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         (((!) :((num->num)->bool)->bool)
          (\(v :num->num).
           (((!) :((num->num)->bool)->bool)
            (\(v' :num->num).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((\/) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (a0 :term))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (a1 :term)))))
                  ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                   ((v :num->num) (x :num)))))))
              ((((=) :bool->bool->bool)
                ((((<) :num->num->bool)
                  (((termval :(num->num)->term->num) (v' :num->num))
                   (a0 :term)))
                 (((termval :(num->num)->term->num) (v' :num->num))
                  (a1 :term))))
               ((((<) :num->num->bool)
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a0 :term)))
                (((termval :(num->num)->term->num) (v :num->num))
                 (a1 :term))))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :((num->num)->bool)->bool)
             (\(v' :num->num).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool) (a0 :term))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (a1 :term)))))
                   ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                    ((v :num->num) (x :num)))))))
               ((((=) :bool->bool->bool)
                 ((((<=) :num->num->bool)
                   (((termval :(num->num)->term->num) (v' :num->num))
                    (a0 :term)))
                  (((termval :(num->num)->term->num) (v' :num->num))
                   (a1 :term))))
                ((((<=) :num->num->bool)
                  (((termval :(num->num)->term->num) (v :num->num))
                   (a0 :term)))
                 (((termval :(num->num)->term->num) (v :num->num))
                  (a1 :term))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a :form).
         ((((==>) :bool->bool->bool)
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             (((!) :((num->num)->bool)->bool)
              (\(v' :num->num).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a :form))))
                    ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                     ((v :num->num) (x :num)))))))
                ((((=) :bool->bool->bool)
                  (((holds :(num->num)->form->bool) (v' :num->num))
                   (a :form)))
                 (((holds :(num->num)->form->bool) (v :num->num))
                  (a :form)))))))))
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :((num->num)->bool)->bool)
             (\(v' :num->num).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a :form))))
                   ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                    ((v :num->num) (x :num)))))))
               ((((=) :bool->bool->bool)
                 (((~) :bool->bool)
                  (((holds :(num->num)->form->bool) (v' :num->num))
                   (a :form))))
                (((~) :bool->bool)
                 (((holds :(num->num)->form->bool) (v :num->num))
                  (a :form)))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(v' :num->num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((=) :num->num->bool)
                           ((v' :num->num) (x :num)))
                          ((v :num->num) (x :num)))))))
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool)
                         (v' :num->num)) (a0 :form)))
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (a0 :form)))))))))
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 (((!) :((num->num)->bool)->bool)
                  (\(v' :num->num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form))))
                        ((((=) :num->num->bool)
                          ((v' :num->num) (x :num)))
                         ((v :num->num) (x :num)))))))
                    ((((=) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v' :num->num))
                       (a1 :form)))
                     (((holds :(num->num)->form->bool) (v :num->num))
                      (a1 :form))))))))))
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((!) :((num->num)->bool)->bool)
                (\(v' :num->num).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((\/) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form)))))
                      ((((=) :num->num->bool)
                        ((v' :num->num) (x :num)))
                       ((v :num->num) (x :num)))))))
                  ((((=) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v' :num->num))
                       (a0 :form)))
                     (((holds :(num->num)->form->bool) (v' :num->num))
                      (a1 :form))))
                   ((((/\) :bool->bool->bool)
                     (((holds :(num->num)->form->bool) (v :num->num))
                      (a0 :form)))
                    (((holds :(num->num)->form->bool) (v :num->num))
                     (a1 :form)))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a0 :form)))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a0 :form)))))))))
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(v' :num->num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((=) :num->num->bool)
                           ((v' :num->num) (x :num)))
                          ((v :num->num) (x :num)))))))
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool)
                         (v' :num->num)) (a1 :form)))
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (a1 :form))))))))))
              (((!) :((num->num)->bool)->bool)
               (\(v :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(v' :num->num).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((=) :num->num->bool)
                         ((v' :num->num) (x :num)))
                        ((v :num->num) (x :num)))))))
                   ((((=) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       (((holds :(num->num)->form->bool)
                         (v' :num->num)) (a0 :form)))
                      (((holds :(num->num)->form->bool) (v' :num->num))
                       (a1 :form))))
                    ((((\/) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (a0 :form)))
                     (((holds :(num->num)->form->bool) (v :num->num))
                      (a1 :form)))))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a0 :form)))
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a0 :form)))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a1 :form)))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a1 :form))))))))))
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 (((!) :((num->num)->bool)->bool)
                  (\(v' :num->num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((\/) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form)))))
                        ((((=) :num->num->bool)
                          ((v' :num->num) (x :num)))
                         ((v :num->num) (x :num)))))))
                    ((((=) :bool->bool->bool)
                      ((((==>) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a0 :form)))
                       (((holds :(num->num)->form->bool)
                         (v' :num->num)) (a1 :form))))
                     ((((==>) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a0 :form)))
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :num->num->bool)
                              ((v' :num->num) (x :num)))
                             ((v :num->num) (x :num)))))))
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v' :num->num)) (a0 :form)))
                         (((holds :(num->num)->form->bool)
                           (v :num->num)) (a0 :form)))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a1 :form)))
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a1 :form))))))))))
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(v' :num->num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form)))))
                         ((((=) :num->num->bool)
                           ((v' :num->num) (x :num)))
                          ((v :num->num) (x :num)))))))
                     ((((=) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a0 :form)))
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a1 :form))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a0 :form)))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(a0 :num).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a1 :form)))
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a1 :form)))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool) (x :num))
                              (a0 :num)))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(a :num).
                          (((holds :(num->num)->form->bool)
                            (((((|->) :num->num->(num->num)->num->num)
                               (a0 :num)) (a :num)) (v' :num->num)))
                           (a1 :form)))))
                       (((!) :(num->bool)->bool)
                        (\(a :num).
                         (((holds :(num->num)->form->bool)
                           (((((|->) :num->num->(num->num)->num->num)
                              (a0 :num)) (a :num)) (v :num->num)))
                          (a1 :form))))))))))))))))
           (((!) :(num->bool)->bool)
            (\(a0 :num).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a1 :form)))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a1 :form)))))))))
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(v' :num->num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (x :num))
                             (a0 :num)))))
                         ((((=) :num->num->bool)
                           ((v' :num->num) (x :num)))
                          ((v :num->num) (x :num)))))))
                     ((((=) :bool->bool->bool)
                       (((?) :(num->bool)->bool)
                        (\(a :num).
                         (((holds :(num->num)->form->bool)
                           (((((|->) :num->num->(num->num)->num->num)
                              (a0 :num)) (a :num)) (v' :num->num)))
                          (a1 :form)))))
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        (((holds :(num->num)->form->bool)
                          (((((|->) :num->num->(num->num)->num->num)
                             (a0 :num)) (a :num)) (v :num->num)))
                         (a1 :form)))))))))))))))))))))))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [TERMVAL_VALUATION]),15;
  ((((/\) :bool->bool->bool)
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :((num->num)->bool)->bool)
       (\(v' :num->num).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool) (False :form))))
             ((((=) :num->num->bool) ((v' :num->num) (x :num)))
              ((v :num->num) (x :num)))))))
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v' :num->num))
            (False :form)))
          (((holds :(num->num)->form->bool) (v :num->num))
           (False :form)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->num)->bool)->bool)
      (\(v :num->num).
       (((!) :((num->num)->bool)->bool)
        (\(v' :num->num).
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool) (True :form))))
              ((((=) :num->num->bool) ((v' :num->num) (x :num)))
               ((v :num->num) (x :num)))))))
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v' :num->num))
             (True :form)))
           (((holds :(num->num)->form->bool) (v :num->num))
            (True :form)))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            (((!) :((num->num)->bool)->bool)
             (\(v' :num->num).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term)))))
                   ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                    ((v :num->num) (x :num)))))))
               ((((=) :bool->bool->bool)
                 (((holds :(num->num)->form->bool) (v' :num->num))
                  ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                (((holds :(num->num)->form->bool) (v :num->num))
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             (((!) :((num->num)->bool)->bool)
              (\(v' :num->num).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool)
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term)))))
                    ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                     ((v :num->num) (x :num)))))))
                ((((=) :bool->bool->bool)
                  (((holds :(num->num)->form->bool) (v' :num->num))
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                 (((holds :(num->num)->form->bool) (v :num->num))
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :((num->num)->bool)->bool)
             (\(v :num->num).
              (((!) :((num->num)->bool)->bool)
               (\(v' :num->num).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))))
                     ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                      ((v :num->num) (x :num)))))))
                 ((((=) :bool->bool->bool)
                   (((holds :(num->num)->form->bool) (v' :num->num))
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                  (((holds :(num->num)->form->bool) (v :num->num))
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((!) :((num->num)->bool)->bool)
                (\(v' :num->num).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a :form))))
                      ((((=) :num->num->bool)
                        ((v' :num->num) (x :num)))
                       ((v :num->num) (x :num)))))))
                  ((((=) :bool->bool->bool)
                    (((holds :(num->num)->form->bool) (v' :num->num))
                     (a :form)))
                   (((holds :(num->num)->form->bool) (v :num->num))
                    (a :form)))))))))
            (((!) :((num->num)->bool)->bool)
             (\(v :num->num).
              (((!) :((num->num)->bool)->bool)
               (\(v' :num->num).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        ((Not :form->form) (a :form)))))
                     ((((=) :num->num->bool) ((v' :num->num) (x :num)))
                      ((v :num->num) (x :num)))))))
                 ((((=) :bool->bool->bool)
                   (((holds :(num->num)->form->bool) (v' :num->num))
                    ((Not :form->form) (a :form))))
                  (((holds :(num->num)->form->bool) (v :num->num))
                   ((Not :form->form) (a :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a0 :form)))
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a0 :form)))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num)) (a1 :form)))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (a1 :form))))))))))
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 (((!) :((num->num)->bool)->bool)
                  (\(v' :num->num).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        ((((=) :num->num->bool)
                          ((v' :num->num) (x :num)))
                         ((v :num->num) (x :num)))))))
                    ((((=) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v' :num->num))
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((holds :(num->num)->form->bool) (v :num->num))
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :num->num->bool)
                              ((v' :num->num) (x :num)))
                             ((v :num->num) (x :num)))))))
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v' :num->num)) (a0 :form)))
                         (((holds :(num->num)->form->bool)
                           (v :num->num)) (a0 :form)))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num)) (a1 :form)))
                        (((holds :(num->num)->form->bool)
                          (v :num->num)) (a1 :form))))))))))
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(v' :num->num).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         ((((=) :num->num->bool)
                           ((v' :num->num) (x :num)))
                          ((v :num->num) (x :num)))))))
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool)
                         (v' :num->num))
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))))
                      (((holds :(num->num)->form->bool) (v :num->num))
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      (((!) :((num->num)->bool)->bool)
                       (\(v' :num->num).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a0 :form))))
                             ((((=) :num->num->bool)
                               ((v' :num->num) (x :num)))
                              ((v :num->num) (x :num)))))))
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v' :num->num)) (a0 :form)))
                          (((holds :(num->num)->form->bool)
                            (v :num->num)) (a0 :form)))))))))
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((=) :num->num->bool)
                              ((v' :num->num) (x :num)))
                             ((v :num->num) (x :num)))))))
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v' :num->num)) (a1 :form)))
                         (((holds :(num->num)->form->bool)
                           (v :num->num)) (a1 :form))))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(v' :num->num).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form)))))
                          ((((=) :num->num->bool)
                            ((v' :num->num) (x :num)))
                           ((v :num->num) (x :num)))))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v' :num->num))
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       (((!) :((num->num)->bool)->bool)
                        (\(v' :num->num).
                         ((((==>) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((==>) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FV :form->num->bool) (a0 :form))))
                              ((((=) :num->num->bool)
                                ((v' :num->num) (x :num)))
                               ((v :num->num) (x :num)))))))
                          ((((=) :bool->bool->bool)
                            (((holds :(num->num)->form->bool)
                              (v' :num->num)) (a0 :form)))
                           (((holds :(num->num)->form->bool)
                             (v :num->num)) (a0 :form)))))))))
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      (((!) :((num->num)->bool)->bool)
                       (\(v' :num->num).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((=) :num->num->bool)
                               ((v' :num->num) (x :num)))
                              ((v :num->num) (x :num)))))))
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v' :num->num)) (a1 :form)))
                          (((holds :(num->num)->form->bool)
                            (v :num->num)) (a1 :form))))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              ((((<->) :form->form->form) (a0 :form))
                               (a1 :form)))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num))
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      (((!) :((num->num)->bool)->bool)
                       (\(v' :num->num).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((=) :num->num->bool)
                               ((v' :num->num) (x :num)))
                              ((v :num->num) (x :num)))))))
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v' :num->num)) (a1 :form)))
                          (((holds :(num->num)->form->bool)
                            (v :num->num)) (a1 :form)))))))))
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool)
                               (((!! :num->form->form) (a0 :num))
                                (a1 :form)))))
                            ((((=) :num->num->bool)
                              ((v' :num->num) (x :num)))
                             ((v :num->num) (x :num)))))))
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v' :num->num))
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((=) :num->num->bool)
                              ((v' :num->num) (x :num)))
                             ((v :num->num) (x :num)))))))
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v' :num->num)) (a1 :form)))
                         (((holds :(num->num)->form->bool)
                           (v :num->num)) (a1 :form)))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              (((?? :num->form->form) (a0 :num))
                               (a1 :form)))))
                           ((((=) :num->num->bool)
                             ((v' :num->num) (x :num)))
                            ((v :num->num) (x :num)))))))
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v' :num->num))
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))))
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))))))))))))))))))))))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; holds; IN_UNION; IN_DELETE]),16;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),17;
|miz}));;

let TERMVAL_VALMOD_OTHER = Miz3_inline.prove
 (`!v x a t. ~(x IN FVT t) ==> (termval ((x |-> a) v) t = termval v t)`,
  ("@binding:Arithmetic/fol.ml:235:4:TERMVAL_VALMOD_OTHER:0", {miz|(((!) :((num->num)->bool)->bool)
 (\(v :num->num).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(a :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (t :term)))))
         ((((=) :num->num->bool)
           (((termval :(num->num)->term->num)
             (((((|->) :num->num->(num->num)->num->num) (x :num))
               (a :num)) (v :num->num))) (t :term)))
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))))))))))) [1] by MESON_TAC [TERMVAL_VALUATION; VALMOD];
|miz}));;

let HOLDS_VALMOD_OTHER = Miz3_inline.prove
 (`!v x a p. ~(x IN FV p) ==> (holds ((x |-> a) v) p <=> holds v p)`,
  ("@binding:Arithmetic/fol.ml:239:4:HOLDS_VALMOD_OTHER:0", {miz|(((!) :((num->num)->bool)->bool)
 (\(v :num->num).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(a :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (p :form)))))
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool)
             (((((|->) :num->num->(num->num)->num->num) (x :num))
               (a :num)) (v :num->num))) (p :form)))
          (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))))))))))) [1] by MESON_TAC [HOLDS_VALUATION; VALMOD];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Proof of soundness.                                                       *)
(* ------------------------------------------------------------------------- *)

let AXIOMS_TRUE = Miz3_inline.prove
 (`!p. axiom p ==> arithtrue p`,
  ("@binding:Arithmetic/fol.ml:247:4:AXIOMS_TRUE:0", {miz|!(p:form).
    (axiom:form->bool) (p:form) ==> (arithtrue:form->bool) (p:form) [1]
proof
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((-->) :form->form->form) (p :form))
          ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [2]
  proof
    let v be num->num;
    let q p be form;
    (holds:(num->num)->form->bool) (v:num->num) (p:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (q:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (p:form) [3]
      by CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),3;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(r :form).
          (((holds :(num->num)->form->bool) (v :num->num))
           ((((-->) :form->form->form)
             ((((-->) :form->form->form) (p :form))
              ((((-->) :form->form->form) (q :form)) (r :form))))
            ((((-->) :form->form->form)
              ((((-->) :form->form->form) (p :form)) (q :form)))
             ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [4]
  proof
    let v be num->num;
    let q p r be form;
    ((holds:(num->num)->form->bool) (v:num->num) (p:form)
     ==> (holds:(num->num)->form->bool) (v:num->num) (q:form)
     ==> (holds:(num->num)->form->bool) (v:num->num) (r:form))
    ==> ((holds:(num->num)->form->bool) (v:num->num) (p:form)
         ==> (holds:(num->num)->form->bool) (v:num->num) (q:form))
    ==> (holds:(num->num)->form->bool) (v:num->num) (p:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (r:form) [5]
      from CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),5;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((holds :(num->num)->form->bool) (v :num->num))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (p :form)) (False :form)))
          (False :form))) (p :form))))))) [6]
  proof
    let v be num->num;
    let p be form;
  qed from REWRITE_TAC [holds];
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :(num->bool)->bool)
         (\(x :num).
          (((holds :(num->num)->form->bool) (v :num->num))
           ((((-->) :form->form->form)
             (((!! :num->form->form) (x :num))
              ((((-->) :form->form->form) (p :form)) (q :form))))
            ((((-->) :form->form->form)
              (((!! :num->form->form) (x :num)) (p :form)))
             (((!! :num->form->form) (x :num)) (q :form))))))))))))) [7]
  proof
    let v be num->num;
    let p q be form;
    let x be num;
    ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
    (\(a :num).
    ((((==>) :bool->bool->bool)
      (((holds :(num->num)->form->bool)
        (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
         (v :num->num))) (p :form)))
     (((holds :(num->num)->form->bool)
       (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
        (v :num->num))) (q :form))))))
    ((((==>) :bool->bool->bool)
    (((!) :(num->bool)->bool)
    (\(a :num).
     (((holds :(num->num)->form->bool)
       (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
        (v :num->num))) (p :form)))))
    (((!) :(num->bool)->bool)
    (\(a :num).
    (((holds :(num->num)->form->bool)
      (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
       (v :num->num))) (q :form)))))) [8] from SIMP_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),8;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (p :form)))))
         (((holds :(num->num)->form->bool) (v :num->num))
          ((((-->) :form->form->form) (p :form))
           (((!! :num->form->form) (x :num)) (p :form))))))))))) [9]
  proof
    let v be num->num;
    let x be num;
    let p be form;
    assume ~((x:num) IN (FV:form->num->bool) (p:form)) [10];
    (((!) :(num->bool)->bool)
     (\(a :num).
      ((((==>) :bool->bool->bool)
        (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
          (v :num->num))) (p :form))))) [11]
    proof
      let a be num;
      !(x':num).
          (x':num) IN (FV:form->num->bool) (p:form)
          ==> (v:num->num) (x':num) =
              (if (x':num) = (x:num)
               then (a:num)
               else (v:num->num) (x':num)) [12]
      proof
        let x' be num;
        (x':num) = (x:num)
        ==> (x':num) IN (FV:form->num->bool) (p:form)
        ==> (v:num->num) (x':num) = (a:num) [13]
        proof
          assume (x':num) = (x:num) [14];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),10,14;
        ~((x':num) = (x:num))
        ==> (x':num) IN (FV:form->num->bool) (p:form)
        ==> (v:num->num) (x':num) = (v:num->num) (x':num) [15]
        proof
          assume ~((x':num) = (x:num)) [16];
        qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),10,16;
      qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),10,13,15;
      (((!) :(num->bool)->bool)
       (\(x' :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (x' :num))
           ((FV :form->num->bool) (p :form))))
         ((((=) :num->num->bool) ((v :num->num) (x' :num)))
          ((((((|->) :num->num->(num->num)->num->num) (x :num))
             (a :num)) (v :num->num)) (x' :num)))))) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod]),10,12;
      ((((=) :bool->bool->bool)
        (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
          (v :num->num))) (p :form))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HOLDS_VALUATION),10,17;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),10,18;
    ((((==>) :bool->bool->bool)
      (((holds :(num->num)->form->bool) (v :num->num)) (p :form)))
     (((!) :(num->bool)->bool)
      (\(a :num).
       (((holds :(num->num)->form->bool)
         (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
          (v :num->num))) (p :form))))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM]),10,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [holds]),10,19;
  !(v:num->num) (x:num) (t:term).
      ~((x:num) IN (FVT:term->num->bool) (t:term))
      ==> (holds:(num->num)->form->bool) (v:num->num)
          ((?? :num->form->form) (x:num)
          ((V:num->term) (x:num) === (t:term))) [20]
  proof
    let v be num->num;
    let x be num;
    let t be term;
    assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [21];
    !(x':num).
        (x':num) IN (FVT:term->num->bool) (t:term)
        ==> (v:num->num) (x':num) =
            (\(y:num).
                 if (y:num) = (x:num)
                 then (termval:(num->num)->term->num) (v:num->num)
                      (t:term)
                 else (v:num->num) (y:num))
            (x':num) [22]
    proof
      let x' be num;
      (x':num) = (x:num)
      ==> (x':num) IN (FVT:term->num->bool) (t:term)
      ==> (v:num->num) (x':num) =
          (termval:(num->num)->term->num) (v:num->num) (t:term) [23]
      proof
        assume (x':num) = (x:num) [24];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),21,24;
      ~((x':num) = (x:num))
      ==> (x':num) IN (FVT:term->num->bool) (t:term)
      ==> (v:num->num) (x':num) = (v:num->num) (x':num) [25]
      proof
        assume ~((x':num) = (x:num)) [26];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),21,26;
      (x':num) IN (FVT:term->num->bool) (t:term)
      ==> (v:num->num) (x':num) =
          (if (x':num) = (x:num)
           then (termval:(num->num)->term->num) (v:num->num) (t:term)
           else (v:num->num) (x':num)) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),21,23,25;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),21,27;
    (termval:(num->num)->term->num) (v:num->num) (t:term) =
    (termval:(num->num)->term->num)
    (\(y:num).
         if (y:num) = (x:num)
         then (termval:(num->num)->term->num) (v:num->num) (t:term)
         else (v:num->num) (y:num))
    (t:term) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TERMVAL_VALUATION),21,22;
    ((((=) :num->num->bool)
      (((termval :(num->num)->term->num)
        (((((|->) :num->num->(num->num)->num->num) (x :num))
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
         (v :num->num))) ((V :num->term) (x :num))))
     (((termval :(num->num)->term->num)
       (((((|->) :num->num->(num->num)->num->num) (x :num))
         (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
        (v :num->num))) (t :term))) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [termval; valmod]),21,28;
    (((?) :(num->bool)->bool)
     (\(a :num).
      ((((=) :num->num->bool)
        (((termval :(num->num)->term->num)
          (((((|->) :num->num->(num->num)->num->num) (x :num))
            (a :num)) (v :num->num))) ((V :num->term) (x :num))))
       (((termval :(num->num)->term->num)
         (((((|->) :num->num->(num->num)->num->num) (x :num)) (a :num))
          (v :num->num))) (t :term))))) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "termval v t")),21,29;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [holds]),21,30;
  !(v:num->num) (t:term).
      (holds:(num->num)->form->bool) (v:num->num)
      ((t:term) === (t:term)) [31]
  proof
    let v be num->num;
    let t be term;
  qed from REWRITE_TAC [holds];
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (s :term)) (t :term)))
          ((((===) :term->term->form) ((Suc :term->term) (s :term)))
           ((Suc :term->term) (t :term))))))))))) [32]
  proof
    let v be num->num;
    let s t be term;
    (termval:(num->num)->term->num) (v:num->num) (s:term) =
    (termval:(num->num)->term->num) (v:num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v:num->num)
        ((Suc:term->term) (s:term)) =
        (termval:(num->num)->term->num) (v:num->num)
        ((Suc:term->term) (t:term)) [33] from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),33;
  (((!) :((num->num)->bool)->bool)
   (\(v' :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            (((holds :(num->num)->form->bool) (v' :num->num))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((===) :term->term->form)
                 ((((++) :term->term->term) (s :term)) (u :term)))
                ((((++) :term->term->term) (t :term)) (v :term)))))))))))))))) [34]
  proof
    let v' be num->num;
    let s u t v be term;
    (termval:(num->num)->term->num) (v':num->num) (s:term) =
    (termval:(num->num)->term->num) (v':num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (u:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term)
    ==> (termval:(num->num)->term->num) (v':num->num)
        ((s:term) ++ (u:term)) =
        (termval:(num->num)->term->num) (v':num->num)
        ((t:term) ++ (v:term)) [35] from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),35;
  (((!) :((num->num)->bool)->bool)
   (\(v' :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            (((holds :(num->num)->form->bool) (v' :num->num))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((===) :term->term->form)
                 ((((**) :term->term->term) (s :term)) (u :term)))
                ((((**) :term->term->term) (t :term)) (v :term)))))))))))))))) [36]
  proof
    let v' be num->num;
    let s u t v be term;
    (termval:(num->num)->term->num) (v':num->num) (s:term) =
    (termval:(num->num)->term->num) (v':num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (u:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term)
    ==> (termval:(num->num)->term->num) (v':num->num)
        ((s:term) ** (u:term)) =
        (termval:(num->num)->term->num) (v':num->num)
        ((t:term) ** (v:term)) [37] from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),37;
  (((!) :((num->num)->bool)->bool)
   (\(v' :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            (((holds :(num->num)->form->bool) (v' :num->num))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((-->) :form->form->form)
                 ((((===) :term->term->form) (s :term)) (u :term)))
                ((((===) :term->term->form) (t :term)) (v :term)))))))))))))))) [38]
  proof
    let v' be num->num;
    let s u t v be term;
    (termval:(num->num)->term->num) (v':num->num) (s:term) =
    (termval:(num->num)->term->num) (v':num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (u:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (s:term) =
        (termval:(num->num)->term->num) (v':num->num) (u:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (t:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term) [39]
      from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),39;
  (((!) :((num->num)->bool)->bool)
   (\(v' :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            (((holds :(num->num)->form->bool) (v' :num->num))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((-->) :form->form->form)
                 ((((<<) :term->term->form) (s :term)) (u :term)))
                ((((<<) :term->term->form) (t :term)) (v :term)))))))))))))))) [40]
  proof
    let v' be num->num;
    let s u t v be term;
    (termval:(num->num)->term->num) (v':num->num) (s:term) =
    (termval:(num->num)->term->num) (v':num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (u:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (s:term) <
        (termval:(num->num)->term->num) (v':num->num) (u:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (t:term) <
        (termval:(num->num)->term->num) (v':num->num) (v:term) [41]
      from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),41;
  (((!) :((num->num)->bool)->bool)
   (\(v' :num->num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            (((holds :(num->num)->form->bool) (v' :num->num))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((-->) :form->form->form)
                 ((((<<=) :term->term->form) (s :term)) (u :term)))
                ((((<<=) :term->term->form) (t :term)) (v :term)))))))))))))))) [42]
  proof
    let v' be num->num;
    let s u t v be term;
    (termval:(num->num)->term->num) (v':num->num) (s:term) =
    (termval:(num->num)->term->num) (v':num->num) (t:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (u:term) =
        (termval:(num->num)->term->num) (v':num->num) (v:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (s:term) <=
        (termval:(num->num)->term->num) (v':num->num) (u:term)
    ==> (termval:(num->num)->term->num) (v':num->num) (t:term) <=
        (termval:(num->num)->term->num) (v':num->num) (v:term) [43]
      from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),43;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((-->) :form->form->form)
           ((((<->) :form->form->form) (p :form)) (q :form)))
          ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [44]
  proof
    let v be num->num;
    let p q be form;
    (holds:(num->num)->form->bool) (v:num->num) (p:form) =
    (holds:(num->num)->form->bool) (v:num->num) (q:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (p:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (q:form) [45]
      from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),45;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((-->) :form->form->form)
           ((((<->) :form->form->form) (p :form)) (q :form)))
          ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [46]
  proof
    let v be num->num;
    let q p be form;
    (holds:(num->num)->form->bool) (v:num->num) (p:form) =
    (holds:(num->num)->form->bool) (v:num->num) (q:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (q:form)
    ==> (holds:(num->num)->form->bool) (v:num->num) (p:form) [47]
      from SIMP_TAC [termval];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),47;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (p :form)) (q :form)))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (q :form)) (p :form)))
           ((((<->) :form->form->form) (p :form)) (q :form))))))))))) [48]
  proof
    let v be num->num;
    let p q be form;
    ((holds:(num->num)->form->bool) (v:num->num) (p:form)
     ==> (holds:(num->num)->form->bool) (v:num->num) (q:form))
    ==> ((holds:(num->num)->form->bool) (v:num->num) (q:form)
         ==> (holds:(num->num)->form->bool) (v:num->num) (p:form))
    ==> (holds:(num->num)->form->bool) (v:num->num) (p:form) =
        (holds:(num->num)->form->bool) (v:num->num) (q:form) [49]
      from CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),49;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((holds :(num->num)->form->bool) (v :num->num))
     ((((<->) :form->form->form) (True :form))
      ((((-->) :form->form->form) (False :form)) (False :form)))))) [50]
  proof
    let v be num->num;
  qed from REWRITE_TAC [holds];
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((holds :(num->num)->form->bool) (v :num->num))
       ((((<->) :form->form->form) ((Not :form->form) (p :form)))
        ((((-->) :form->form->form) (p :form)) (False :form)))))))) [51]
  proof
    let v be num->num;
    let p be form;
  qed from REWRITE_TAC [holds];
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((<->) :form->form->form)
           ((((&&) :form->form->form) (p :form)) (q :form)))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form))
             ((((-->) :form->form->form) (q :form)) (False :form))))
           (False :form)))))))))) [52]
  proof
    let v be num->num;
    let p q be form;
    ((holds:(num->num)->form->bool) (v:num->num) (p:form) /\
     (holds:(num->num)->form->bool) (v:num->num) (q:form)) =
    ~((holds:(num->num)->form->bool) (v:num->num) (p:form)
      ==> ~(holds:(num->num)->form->bool) (v:num->num) (q:form)) [53]
      from CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),53;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((<->) :form->form->form)
           ((((||) :form->form->form) (p :form)) (q :form)))
          ((Not :form->form)
           ((((&&) :form->form->form) ((Not :form->form) (p :form)))
            ((Not :form->form) (q :form)))))))))))) [54]
  proof
    let v be num->num;
    let p q be form;
    ((holds:(num->num)->form->bool) (v:num->num) (p:form) \/
     (holds:(num->num)->form->bool) (v:num->num) (q:form)) =
    ~(~(holds:(num->num)->form->bool) (v:num->num) (p:form) /\
      ~(holds:(num->num)->form->bool) (v:num->num) (q:form)) [55]
      from CONV_TAC TAUT;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),55;
  (((!) :((num->num)->bool)->bool)
   (\(v :num->num).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((holds :(num->num)->form->bool) (v :num->num))
         ((((<->) :form->form->form)
           (((?? :num->form->form) (x :num)) (p :form)))
          ((Not :form->form)
           (((!! :num->form->form) (x :num))
            ((Not :form->form) (p :form)))))))))))) [56]
  proof
    let v be num->num;
    let x be num;
    let p be form;
    ((((=) :bool->bool->bool)
      (((?) :(num->bool)->bool)
       (\(a :num).
        (((holds :(num->num)->form->bool)
          (((((|->) :num->num->(num->num)->num->num) (x :num))
            (a :num)) (v :num->num))) (p :form)))))
     (((~) :bool->bool)
      (((!) :(num->bool)->bool)
       (\(a :num).
        (((~) :bool->bool)
         (((holds :(num->num)->form->bool)
           (((((|->) :num->num->(num->num)->num->num) (x :num))
             (a :num)) (v :num->num))) (p :form))))))) [57]
      from MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),57;
  ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((holds :(num->num)->form->bool) (v :num->num))
           ((((-->) :form->form->form) (p :form))
            ((((-->) :form->form->form) (q :form)) (p :form)))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(p :form).
       (((!) :(form->bool)->bool)
        (\(q :form).
         (((!) :(form->bool)->bool)
          (\(r :form).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             (((holds :(num->num)->form->bool) (v :num->num))
              ((((-->) :form->form->form)
                ((((-->) :form->form->form) (p :form))
                 ((((-->) :form->form->form) (q :form)) (r :form))))
               ((((-->) :form->form->form)
                 ((((-->) :form->form->form) (p :form)) (q :form)))
                ((((-->) :form->form->form) (p :form)) (r :form))))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          (((holds :(num->num)->form->bool) (v :num->num))
           ((((-->) :form->form->form)
             ((((-->) :form->form->form)
               ((((-->) :form->form->form) (p :form)) (False :form)))
              (False :form))) (p :form))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(x :num).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((holds :(num->num)->form->bool) (v :num->num))
                ((((-->) :form->form->form)
                  (((!! :num->form->form) (x :num))
                   ((((-->) :form->form->form) (p :form)) (q :form))))
                 ((((-->) :form->form->form)
                   (((!! :num->form->form) (x :num)) (p :form)))
                  (((!! :num->form->form) (x :num)) (q :form))))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x :num).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool) (p :form)))))
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((holds :(num->num)->form->bool) (v :num->num))
                ((((-->) :form->form->form) (p :form))
                 (((!! :num->form->form) (x :num)) (p :form))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(x :num).
           (((!) :(term->bool)->bool)
            (\(t :term).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))
              (((!) :((num->num)->bool)->bool)
               (\(v :num->num).
                (((holds :(num->num)->form->bool) (v :num->num))
                 (((?? :num->form->form) (x :num))
                  ((((===) :term->term->form)
                    ((V :num->term) (x :num))) (t :term))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(t :term).
            (((!) :((num->num)->bool)->bool)
             (\(v :num->num).
              (((holds :(num->num)->form->bool) (v :num->num))
               ((((===) :term->term->form) (t :term)) (t :term))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(s :term).
             (((!) :(term->bool)->bool)
              (\(t :term).
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 (((holds :(num->num)->form->bool) (v :num->num))
                  ((((-->) :form->form->form)
                    ((((===) :term->term->form) (s :term)) (t :term)))
                   ((((===) :term->term->form)
                     ((Suc :term->term) (s :term)))
                    ((Suc :term->term) (t :term))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(s :term).
              (((!) :(term->bool)->bool)
               (\(t :term).
                (((!) :(term->bool)->bool)
                 (\(u :term).
                  (((!) :(term->bool)->bool)
                   (\(v :term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v' :num->num).
                      (((holds :(num->num)->form->bool) (v' :num->num))
                       ((((-->) :form->form->form)
                         ((((===) :term->term->form) (s :term))
                          (t :term)))
                        ((((-->) :form->form->form)
                          ((((===) :term->term->form) (u :term))
                           (v :term)))
                         ((((===) :term->term->form)
                           ((((++) :term->term->term) (s :term))
                            (u :term)))
                          ((((++) :term->term->term) (t :term))
                           (v :term)))))))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(s :term).
               (((!) :(term->bool)->bool)
                (\(t :term).
                 (((!) :(term->bool)->bool)
                  (\(u :term).
                   (((!) :(term->bool)->bool)
                    (\(v :term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v' :num->num).
                       (((holds :(num->num)->form->bool)
                         (v' :num->num))
                        ((((-->) :form->form->form)
                          ((((===) :term->term->form) (s :term))
                           (t :term)))
                         ((((-->) :form->form->form)
                           ((((===) :term->term->form) (u :term))
                            (v :term)))
                          ((((===) :term->term->form)
                            ((((**) :term->term->term) (s :term))
                             (u :term)))
                           ((((**) :term->term->term) (t :term))
                            (v :term)))))))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(s :term).
                (((!) :(term->bool)->bool)
                 (\(t :term).
                  (((!) :(term->bool)->bool)
                   (\(u :term).
                    (((!) :(term->bool)->bool)
                     (\(v :term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v' :num->num).
                        (((holds :(num->num)->form->bool)
                          (v' :num->num))
                         ((((-->) :form->form->form)
                           ((((===) :term->term->form) (s :term))
                            (t :term)))
                          ((((-->) :form->form->form)
                            ((((===) :term->term->form) (u :term))
                             (v :term)))
                           ((((-->) :form->form->form)
                             ((((===) :term->term->form) (s :term))
                              (u :term)))
                            ((((===) :term->term->form) (t :term))
                             (v :term)))))))))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(term->bool)->bool)
                (\(s :term).
                 (((!) :(term->bool)->bool)
                  (\(t :term).
                   (((!) :(term->bool)->bool)
                    (\(u :term).
                     (((!) :(term->bool)->bool)
                      (\(v :term).
                       (((!) :((num->num)->bool)->bool)
                        (\(v' :num->num).
                         (((holds :(num->num)->form->bool)
                           (v' :num->num))
                          ((((-->) :form->form->form)
                            ((((===) :term->term->form) (s :term))
                             (t :term)))
                           ((((-->) :form->form->form)
                             ((((===) :term->term->form) (u :term))
                              (v :term)))
                            ((((-->) :form->form->form)
                              ((((<<) :term->term->form) (s :term))
                               (u :term)))
                             ((((<<) :term->term->form) (t :term))
                              (v :term)))))))))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(term->bool)->bool)
                 (\(s :term).
                  (((!) :(term->bool)->bool)
                   (\(t :term).
                    (((!) :(term->bool)->bool)
                     (\(u :term).
                      (((!) :(term->bool)->bool)
                       (\(v :term).
                        (((!) :((num->num)->bool)->bool)
                         (\(v' :num->num).
                          (((holds :(num->num)->form->bool)
                            (v' :num->num))
                           ((((-->) :form->form->form)
                             ((((===) :term->term->form) (s :term))
                              (t :term)))
                            ((((-->) :form->form->form)
                              ((((===) :term->term->form) (u :term))
                               (v :term)))
                             ((((-->) :form->form->form)
                               ((((<<=) :term->term->form) (s :term))
                                (u :term)))
                              ((((<<=) :term->term->form) (t :term))
                               (v :term)))))))))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       (((holds :(num->num)->form->bool) (v :num->num))
                        ((((-->) :form->form->form)
                          ((((<->) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form) (p :form))
                          (q :form)))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         ((((-->) :form->form->form)
                           ((((<->) :form->form->form) (p :form))
                            (q :form)))
                          ((((-->) :form->form->form) (q :form))
                           (p :form)))))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(p :form).
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       (((!) :((num->num)->bool)->bool)
                        (\(v :num->num).
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          ((((-->) :form->form->form)
                            ((((-->) :form->form->form) (p :form))
                             (q :form)))
                           ((((-->) :form->form->form)
                             ((((-->) :form->form->form) (q :form))
                              (p :form)))
                            ((((<->) :form->form->form) (p :form))
                             (q :form))))))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      (((holds :(num->num)->form->bool) (v :num->num))
                       ((((<->) :form->form->form) (True :form))
                        ((((-->) :form->form->form) (False :form))
                         (False :form)))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(form->bool)->bool)
                      (\(p :form).
                       (((!) :((num->num)->bool)->bool)
                        (\(v :num->num).
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          ((((<->) :form->form->form)
                            ((Not :form->form) (p :form)))
                           ((((-->) :form->form->form) (p :form))
                            (False :form)))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(form->bool)->bool)
                       (\(p :form).
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          (((!) :((num->num)->bool)->bool)
                           (\(v :num->num).
                            (((holds :(num->num)->form->bool)
                              (v :num->num))
                             ((((<->) :form->form->form)
                               ((((&&) :form->form->form) (p :form))
                                (q :form)))
                              ((((-->) :form->form->form)
                                ((((-->) :form->form->form) (p :form))
                                 ((((-->) :form->form->form) (q :form))
                                  (False :form)))) (False :form)))))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(form->bool)->bool)
                        (\(p :form).
                         (((!) :(form->bool)->bool)
                          (\(q :form).
                           (((!) :((num->num)->bool)->bool)
                            (\(v :num->num).
                             (((holds :(num->num)->form->bool)
                               (v :num->num))
                              ((((<->) :form->form->form)
                                ((((||) :form->form->form) (p :form))
                                 (q :form)))
                               ((Not :form->form)
                                ((((&&) :form->form->form)
                                  ((Not :form->form) (p :form)))
                                 ((Not :form->form) (q :form)))))))))))))
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        (((!) :(form->bool)->bool)
                         (\(p :form).
                          (((!) :((num->num)->bool)->bool)
                           (\(v :num->num).
                            (((holds :(num->num)->form->bool)
                              (v :num->num))
                             ((((<->) :form->form->form)
                               (((?? :num->form->form) (x :num))
                                (p :form)))
                              ((Not :form->form)
                               (((!! :num->form->form) (x :num))
                                ((Not :form->form) (p :form)))))))))))))))))))))))))))))))) [58]
    by MIZ3_HOL_BRANCHES [] 21 (REPEAT STRIP_TAC),2,4,6,7,9,20,31,32,34,36,38,40,42,44,46,48,50,51,52,54,56;
  ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((arithtrue :form->bool)
         ((((-->) :form->form->form) (p :form))
          ((((-->) :form->form->form) (q :form)) (p :form)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(form->bool)->bool)
      (\(p :form).
       (((!) :(form->bool)->bool)
        (\(q :form).
         (((!) :(form->bool)->bool)
          (\(r :form).
           ((arithtrue :form->bool)
            ((((-->) :form->form->form)
              ((((-->) :form->form->form) (p :form))
               ((((-->) :form->form->form) (q :form)) (r :form))))
             ((((-->) :form->form->form)
               ((((-->) :form->form->form) (p :form)) (q :form)))
              ((((-->) :form->form->form) (p :form)) (r :form))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((arithtrue :form->bool)
         ((((-->) :form->form->form)
           ((((-->) :form->form->form)
             ((((-->) :form->form->form) (p :form)) (False :form)))
            (False :form))) (p :form))))))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(x :num).
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((arithtrue :form->bool)
              ((((-->) :form->form->form)
                (((!! :num->form->form) (x :num))
                 ((((-->) :form->form->form) (p :form)) (q :form))))
               ((((-->) :form->form->form)
                 (((!! :num->form->form) (x :num)) (p :form)))
                (((!! :num->form->form) (x :num)) (q :form))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x :num).
          (((!) :(form->bool)->bool)
           (\(p :form).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool) (p :form)))))
             ((arithtrue :form->bool)
              ((((-->) :form->form->form) (p :form))
               (((!! :num->form->form) (x :num)) (p :form))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(x :num).
           (((!) :(term->bool)->bool)
            (\(t :term).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) (t :term)))))
              ((arithtrue :form->bool)
               (((?? :num->form->form) (x :num))
                ((((===) :term->term->form) ((V :num->term) (x :num)))
                 (t :term))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(term->bool)->bool)
           (\(t :term).
            ((arithtrue :form->bool)
             ((((===) :term->term->form) (t :term)) (t :term))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(s :term).
             (((!) :(term->bool)->bool)
              (\(t :term).
               ((arithtrue :form->bool)
                ((((-->) :form->form->form)
                  ((((===) :term->term->form) (s :term)) (t :term)))
                 ((((===) :term->term->form)
                   ((Suc :term->term) (s :term)))
                  ((Suc :term->term) (t :term))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(s :term).
              (((!) :(term->bool)->bool)
               (\(t :term).
                (((!) :(term->bool)->bool)
                 (\(u :term).
                  (((!) :(term->bool)->bool)
                   (\(v :term).
                    ((arithtrue :form->bool)
                     ((((-->) :form->form->form)
                       ((((===) :term->term->form) (s :term))
                        (t :term)))
                      ((((-->) :form->form->form)
                        ((((===) :term->term->form) (u :term))
                         (v :term)))
                       ((((===) :term->term->form)
                         ((((++) :term->term->term) (s :term))
                          (u :term)))
                        ((((++) :term->term->term) (t :term))
                         (v :term)))))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(s :term).
               (((!) :(term->bool)->bool)
                (\(t :term).
                 (((!) :(term->bool)->bool)
                  (\(u :term).
                   (((!) :(term->bool)->bool)
                    (\(v :term).
                     ((arithtrue :form->bool)
                      ((((-->) :form->form->form)
                        ((((===) :term->term->form) (s :term))
                         (t :term)))
                       ((((-->) :form->form->form)
                         ((((===) :term->term->form) (u :term))
                          (v :term)))
                        ((((===) :term->term->form)
                          ((((**) :term->term->term) (s :term))
                           (u :term)))
                         ((((**) :term->term->term) (t :term))
                          (v :term)))))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(term->bool)->bool)
               (\(s :term).
                (((!) :(term->bool)->bool)
                 (\(t :term).
                  (((!) :(term->bool)->bool)
                   (\(u :term).
                    (((!) :(term->bool)->bool)
                     (\(v :term).
                      ((arithtrue :form->bool)
                       ((((-->) :form->form->form)
                         ((((===) :term->term->form) (s :term))
                          (t :term)))
                        ((((-->) :form->form->form)
                          ((((===) :term->term->form) (u :term))
                           (v :term)))
                         ((((-->) :form->form->form)
                           ((((===) :term->term->form) (s :term))
                            (u :term)))
                          ((((===) :term->term->form) (t :term))
                           (v :term)))))))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(term->bool)->bool)
                (\(s :term).
                 (((!) :(term->bool)->bool)
                  (\(t :term).
                   (((!) :(term->bool)->bool)
                    (\(u :term).
                     (((!) :(term->bool)->bool)
                      (\(v :term).
                       ((arithtrue :form->bool)
                        ((((-->) :form->form->form)
                          ((((===) :term->term->form) (s :term))
                           (t :term)))
                         ((((-->) :form->form->form)
                           ((((===) :term->term->form) (u :term))
                            (v :term)))
                          ((((-->) :form->form->form)
                            ((((<<) :term->term->form) (s :term))
                             (u :term)))
                           ((((<<) :term->term->form) (t :term))
                            (v :term)))))))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(term->bool)->bool)
                 (\(s :term).
                  (((!) :(term->bool)->bool)
                   (\(t :term).
                    (((!) :(term->bool)->bool)
                     (\(u :term).
                      (((!) :(term->bool)->bool)
                       (\(v :term).
                        ((arithtrue :form->bool)
                         ((((-->) :form->form->form)
                           ((((===) :term->term->form) (s :term))
                            (t :term)))
                          ((((-->) :form->form->form)
                            ((((===) :term->term->form) (u :term))
                             (v :term)))
                           ((((-->) :form->form->form)
                             ((((<<=) :term->term->form) (s :term))
                              (u :term)))
                            ((((<<=) :term->term->form) (t :term))
                             (v :term)))))))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(form->bool)->bool)
                  (\(p :form).
                   (((!) :(form->bool)->bool)
                    (\(q :form).
                     ((arithtrue :form->bool)
                      ((((-->) :form->form->form)
                        ((((<->) :form->form->form) (p :form))
                         (q :form)))
                       ((((-->) :form->form->form) (p :form))
                        (q :form)))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(form->bool)->bool)
                   (\(p :form).
                    (((!) :(form->bool)->bool)
                     (\(q :form).
                      ((arithtrue :form->bool)
                       ((((-->) :form->form->form)
                         ((((<->) :form->form->form) (p :form))
                          (q :form)))
                        ((((-->) :form->form->form) (q :form))
                         (p :form)))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(form->bool)->bool)
                    (\(p :form).
                     (((!) :(form->bool)->bool)
                      (\(q :form).
                       ((arithtrue :form->bool)
                        ((((-->) :form->form->form)
                          ((((-->) :form->form->form) (p :form))
                           (q :form)))
                         ((((-->) :form->form->form)
                           ((((-->) :form->form->form) (q :form))
                            (p :form)))
                          ((((<->) :form->form->form) (p :form))
                           (q :form))))))))))
                  ((((/\) :bool->bool->bool)
                    ((arithtrue :form->bool)
                     ((((<->) :form->form->form) (True :form))
                      ((((-->) :form->form->form) (False :form))
                       (False :form)))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(form->bool)->bool)
                      (\(p :form).
                       ((arithtrue :form->bool)
                        ((((<->) :form->form->form)
                          ((Not :form->form) (p :form)))
                         ((((-->) :form->form->form) (p :form))
                          (False :form)))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(form->bool)->bool)
                       (\(p :form).
                        (((!) :(form->bool)->bool)
                         (\(q :form).
                          ((arithtrue :form->bool)
                           ((((<->) :form->form->form)
                             ((((&&) :form->form->form) (p :form))
                              (q :form)))
                            ((((-->) :form->form->form)
                              ((((-->) :form->form->form) (p :form))
                               ((((-->) :form->form->form) (q :form))
                                (False :form)))) (False :form)))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(form->bool)->bool)
                        (\(p :form).
                         (((!) :(form->bool)->bool)
                          (\(q :form).
                           ((arithtrue :form->bool)
                            ((((<->) :form->form->form)
                              ((((||) :form->form->form) (p :form))
                               (q :form)))
                             ((Not :form->form)
                              ((((&&) :form->form->form)
                                ((Not :form->form) (p :form)))
                               ((Not :form->form) (q :form)))))))))))
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        (((!) :(form->bool)->bool)
                         (\(p :form).
                          ((arithtrue :form->bool)
                           ((((<->) :form->form->form)
                             (((?? :num->form->form) (x :num))
                              (p :form)))
                            ((Not :form->form)
                             (((!! :num->form->form) (x :num))
                              ((Not :form->form) (p :form)))))))))))))))))))))))))))))) [59]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [arithtrue]),58;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC axiom_INDUCT),59;
|miz}));;

let THEOREMS_TRUE = Miz3_inline.prove
 (`!A p. (!q. q IN A ==> arithtrue q) /\ A |-- p ==> arithtrue p`,
  ("@binding:Arithmetic/fol.ml:277:4:THEOREMS_TRUE:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            ((((IN) :form->(form->bool)->bool) (q :form))
             (A :form->bool))) ((arithtrue :form->bool) (q :form))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
     ((arithtrue :form->bool) (p :form))))))) [1]
proof
  let A be form->bool;
  ((((==>) :bool->bool->bool)
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((IN) :form->(form->bool)->bool) (q :form)) (A :form->bool)))
       ((arithtrue :form->bool) (q :form))))))
   (((!) :(form->bool)->bool)
    (\(p :form).
     ((((==>) :bool->bool->bool)
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
      ((arithtrue :form->bool) (p :form)))))) [2]
  proof
    assume !(q:form).
               (q:form) IN (A:form->bool)
               ==> (arithtrue:form->bool) (q:form) [3];
    ((((/\) :bool->bool->bool)
    (((!) :(form->bool)->bool)
    (\(p :form).
    (((!) :(form->bool)->bool)
    (\(q :form).
    ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
    ((arithtrue :form->bool)
     ((((-->) :form->form->form) (p :form)) (q :form))))
    ((arithtrue :form->bool) (p :form))))
    ((arithtrue :form->bool) (q :form))))))))
    (((!) :(form->bool)->bool)
    (\(p :form).
    (((!) :(num->bool)->bool)
    (\(x :num).
    ((((==>) :bool->bool->bool) ((arithtrue :form->bool) (p :form)))
    ((arithtrue :form->bool) (((!! :num->form->form) (x :num)) (p :form))))))))) [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [holds; arithtrue]),3;
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool) ((axiom :form->bool) (p :form)))
         ((arithtrue :form->bool) (p :form))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(p :form).
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((arithtrue :form->bool)
                ((((-->) :form->form->form) (p :form)) (q :form))))
              ((arithtrue :form->bool) (p :form))))
            ((arithtrue :form->bool) (q :form))))))))
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((arithtrue :form->bool) (p :form)))
           ((arithtrue :form->bool)
            (((!! :num->form->form) (x :num)) (p :form)))))))))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN; AXIOMS_TRUE]),3,4;
    ((((/\) :bool->bool->bool)
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((axiom :form->bool) (p :form)))
           ((((IN) :form->(form->bool)->bool) (p :form))
            (A :form->bool)))) ((arithtrue :form->bool) (p :form))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(p :form).
         (((!) :(form->bool)->bool)
          (\(q :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((arithtrue :form->bool)
                ((((-->) :form->form->form) (p :form)) (q :form))))
              ((arithtrue :form->bool) (p :form))))
            ((arithtrue :form->bool) (q :form))))))))
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((arithtrue :form->bool) (p :form)))
           ((arithtrue :form->bool)
            (((!! :num->form->form) (x :num)) (p :form)))))))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [TAUT (parse_term "a \\/ b ==> c <=> (a ==> c) /\\ (b ==> c)")]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC proves_INDUCT),3,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Variant variables for use in renaming substitution.                       *)
(* ------------------------------------------------------------------------- *)

let MAX_SYM = Miz3_inline.prove
 (`!x y. MAX x y = MAX y x`,
  ("@binding:Arithmetic/fol.ml:289:4:MAX_SYM:0", {miz|!(x:num) (y:num).
    (MAX:num->num->num) (x:num) (y:num) =
    (MAX:num->num->num) (y:num) (x:num) [1] by ARITH_TAC;
|miz}));;

let MAX_ASSOC = Miz3_inline.prove
 (`!x y z. MAX x (MAX y z) = MAX (MAX x y) z`,
  ("@binding:Arithmetic/fol.ml:293:4:MAX_ASSOC:0", {miz|!(x:num) (y:num) (z:num).
    (MAX:num->num->num) (x:num) ((MAX:num->num->num) (y:num) (z:num)) =
    (MAX:num->num->num) ((MAX:num->num->num) (x:num) (y:num)) (z:num) [1] by ARITH_TAC;
|miz}));;

let SETMAX = new_definition
  `SETMAX s = ITSET MAX s 0`;;

let VARIANT = new_definition
  `VARIANT s = SETMAX s + 1`;;

let SETMAX_LEMMA = Miz3_inline.prove
 (`(SETMAX {} = 0) /\
   (!x s. FINITE s ==>
           (SETMAX (x INSERT s) = if x IN s then SETMAX s
                                  else MAX x (SETMAX s)))`,
  ("@binding:Arithmetic/fol.ml:303:4:SETMAX_LEMMA:0", {miz|(SETMAX:(num->bool)->num) {} = 0 /\
(!(x:num) (s:num->bool).
     (FINITE:(num->bool)->bool) (s:num->bool)
     ==> (SETMAX:(num->bool)->num) ((x:num) INSERT (s:num->bool)) =
         (if (x:num) IN (s:num->bool)
          then (SETMAX:(num->bool)->num) (s:num->bool)
          else (MAX:num->num->num) (x:num)
               ((SETMAX:(num->bool)->num) (s:num->bool)))) [1]
proof
  !(s:num) (x:num) (y:num).
      ~((x:num) = (y:num))
      ==> (if (x:num) <=
              (if (y:num) <= (s:num) then (s:num) else (y:num))
           then if (y:num) <= (s:num) then (s:num) else (y:num)
           else (x:num)) =
          (if (y:num) <=
              (if (x:num) <= (s:num) then (s:num) else (x:num))
           then if (x:num) <= (s:num) then (s:num) else (x:num)
           else (y:num)) [2]
  proof
    let s x y be num;
    (y:num) <= (x:num)
    ==> (x:num) <= (y:num)
    ==> (y:num) <= (s:num)
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [3]
    proof
      assume (y:num) <= (x:num) [4];
      assume (x:num) <= (y:num) [5];
      assume (y:num) <= (s:num) [6];
      assume (x:num) <= (s:num) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4;
    ~((y:num) <= (x:num))
    ==> (x:num) <= (y:num)
    ==> (y:num) <= (s:num)
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [8]
    proof
      assume ~((y:num) <= (x:num)) [9];
      assume (x:num) <= (y:num) [10];
      assume (y:num) <= (s:num) [11];
      assume (x:num) <= (s:num) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),12,11,10,9;
    (y:num) <= (x:num)
    ==> ~((x:num) <= (y:num))
    ==> (y:num) <= (s:num)
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [13]
    proof
      assume (y:num) <= (x:num) [14];
      assume ~((x:num) <= (y:num)) [15];
      assume (y:num) <= (s:num) [16];
      assume (x:num) <= (s:num) [17];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),17,16,15,14;
    ~((y:num) <= (x:num))
    ==> ~((x:num) <= (y:num))
    ==> (y:num) <= (s:num)
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [18]
    proof
      assume ~((y:num) <= (x:num)) [19];
      assume ~((x:num) <= (y:num)) [20];
      assume (y:num) <= (s:num) [21];
      assume (x:num) <= (s:num) [22];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),22,21,20,19;
    (y:num) <= (x:num)
    ==> (x:num) <= (y:num)
    ==> ~((y:num) <= (s:num))
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [23]
    proof
      assume (y:num) <= (x:num) [24];
      assume (x:num) <= (y:num) [25];
      assume ~((y:num) <= (s:num)) [26];
      assume (x:num) <= (s:num) [27];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),27,26,25,24;
    ~((y:num) <= (x:num))
    ==> (x:num) <= (y:num)
    ==> ~((y:num) <= (s:num))
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [28]
    proof
      assume ~((y:num) <= (x:num)) [29];
      assume (x:num) <= (y:num) [30];
      assume ~((y:num) <= (s:num)) [31];
      assume (x:num) <= (s:num) [32];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),32,31,30,29;
    (y:num) <= (x:num)
    ==> ~((x:num) <= (y:num))
    ==> ~((y:num) <= (s:num))
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [33]
    proof
      assume (y:num) <= (x:num) [34];
      assume ~((x:num) <= (y:num)) [35];
      assume ~((y:num) <= (s:num)) [36];
      assume (x:num) <= (s:num) [37];
      ~((x:num) = (y:num)) ==> (x:num) = (y:num) [38]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),37,36,35,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,36,35,34,38;
    ~((y:num) <= (x:num))
    ==> ~((x:num) <= (y:num))
    ==> ~((y:num) <= (s:num))
    ==> (x:num) <= (s:num)
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [39]
    proof
      assume ~((y:num) <= (x:num)) [40];
      assume ~((x:num) <= (y:num)) [41];
      assume ~((y:num) <= (s:num)) [42];
      assume (x:num) <= (s:num) [43];
      ~((x:num) = (y:num)) ==> (x:num) = (y:num) [44]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),43,42,41,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),43,42,41,40,44;
    (y:num) <= (x:num)
    ==> (x:num) <= (y:num)
    ==> (y:num) <= (s:num)
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [45]
    proof
      assume (y:num) <= (x:num) [46];
      assume (x:num) <= (y:num) [47];
      assume (y:num) <= (s:num) [48];
      assume ~((x:num) <= (s:num)) [49];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),49,48,47,46;
    ~((y:num) <= (x:num))
    ==> (x:num) <= (y:num)
    ==> (y:num) <= (s:num)
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [50]
    proof
      assume ~((y:num) <= (x:num)) [51];
      assume (x:num) <= (y:num) [52];
      assume (y:num) <= (s:num) [53];
      assume ~((x:num) <= (s:num)) [54];
      ~((x:num) = (y:num)) ==> (x:num) = (y:num) [55]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),54,53,52,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),54,53,52,51,55;
    (y:num) <= (x:num)
    ==> ~((x:num) <= (y:num))
    ==> (y:num) <= (s:num)
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [56]
    proof
      assume (y:num) <= (x:num) [57];
      assume ~((x:num) <= (y:num)) [58];
      assume (y:num) <= (s:num) [59];
      assume ~((x:num) <= (s:num)) [60];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),60,59,58,57;
    ~((y:num) <= (x:num))
    ==> ~((x:num) <= (y:num))
    ==> (y:num) <= (s:num)
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [61]
    proof
      assume ~((y:num) <= (x:num)) [62];
      assume ~((x:num) <= (y:num)) [63];
      assume (y:num) <= (s:num) [64];
      assume ~((x:num) <= (s:num)) [65];
      ~((x:num) = (y:num)) ==> (x:num) = (y:num) [66]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),65,64,63,62;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),65,64,63,62,66;
    (y:num) <= (x:num)
    ==> (x:num) <= (y:num)
    ==> ~((y:num) <= (s:num))
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [67]
    proof
      assume (y:num) <= (x:num) [68];
      assume (x:num) <= (y:num) [69];
      assume ~((y:num) <= (s:num)) [70];
      assume ~((x:num) <= (s:num)) [71];
      ~((x:num) = (y:num)) ==> (y:num) = (x:num) [72]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),71,70,69,68;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),71,70,69,68,72;
    ~((y:num) <= (x:num))
    ==> (x:num) <= (y:num)
    ==> ~((y:num) <= (s:num))
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [73]
    proof
      assume ~((y:num) <= (x:num)) [74];
      assume (x:num) <= (y:num) [75];
      assume ~((y:num) <= (s:num)) [76];
      assume ~((x:num) <= (s:num)) [77];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),77,76,75,74;
    (y:num) <= (x:num)
    ==> ~((x:num) <= (y:num))
    ==> ~((y:num) <= (s:num))
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [78]
    proof
      assume (y:num) <= (x:num) [79];
      assume ~((x:num) <= (y:num)) [80];
      assume ~((y:num) <= (s:num)) [81];
      assume ~((x:num) <= (s:num)) [82];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),82,81,80,79;
    ~((y:num) <= (x:num))
    ==> ~((x:num) <= (y:num))
    ==> ~((y:num) <= (s:num))
    ==> ~((x:num) <= (s:num))
    ==> ~((x:num) = (y:num))
    ==> (if (x:num) <=
            (if (y:num) <= (s:num) then (s:num) else (y:num))
         then if (y:num) <= (s:num) then (s:num) else (y:num)
         else (x:num)) =
        (if (y:num) <=
            (if (x:num) <= (s:num) then (s:num) else (x:num))
         then if (x:num) <= (s:num) then (s:num) else (x:num)
         else (y:num)) [83]
    proof
      assume ~((y:num) <= (x:num)) [84];
      assume ~((x:num) <= (y:num)) [85];
      assume ~((y:num) <= (s:num)) [86];
      assume ~((x:num) <= (s:num)) [87];
      ~((x:num) = (y:num)) ==> (x:num) = (y:num) [88]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS; LE_ANTISYM]),87,86,85,84;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),87,86,85,84,88;
  qed by MIZ3_HOL_BRANCHES [] 16 (MAP_EVERY ASM_CASES_TAC
  [parse_term "x:num <= s";
  parse_term "y:num <= s";
  parse_term "x:num <= y";
  parse_term "y <= x"]),3,8,13,18,23,28,33,39,45,50,56,61,67,73,78,83;
  !(x:num) (y:num) (s:num).
      ~((x:num) = (y:num))
      ==> (if (x:num) <=
              (if (y:num) <= (s:num) then (s:num) else (y:num))
           then if (y:num) <= (s:num) then (s:num) else (y:num)
           else (x:num)) =
          (if (y:num) <=
              (if (x:num) <= (s:num) then (s:num) else (x:num))
           then if (x:num) <= (s:num) then (s:num) else (x:num)
           else (y:num)) [89]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(x:num) (y:num) (s:num).
      ~((x:num) = (y:num))
      ==> (MAX:num->num->num) (x:num)
          ((MAX:num->num->num) (y:num) (s:num)) =
          (MAX:num->num->num) (y:num)
          ((MAX:num->num->num) (x:num) (s:num)) [90]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAX]),89;
  (ITSET:(num->num->num)->(num->bool)->num->num) (MAX:num->num->num) {}
  0 =
  0 /\
  (!(x:num) (s:num->bool).
       (FINITE:(num->bool)->bool) (s:num->bool)
       ==> (ITSET:(num->num->num)->(num->bool)->num->num)
           (MAX:num->num->num)
           ((x:num) INSERT (s:num->bool))
           0 =
           (if (x:num) IN (s:num->bool)
            then (ITSET:(num->num->num)->(num->bool)->num->num)
                 (MAX:num->num->num)
                 (s:num->bool)
                 0
            else (MAX:num->num->num) (x:num)
                 ((ITSET:(num->num->num)->(num->bool)->num->num)
                  (MAX:num->num->num)
                  (s:num->bool)
                 0))) [91]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_RECURSION),90;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SETMAX]),91;
|miz}));;

let SETMAX_MEMBER = Miz3_inline.prove
 (`!s. FINITE s ==> !x. x IN s ==> x <= SETMAX s`,
  ("@binding:Arithmetic/fol.ml:314:4:SETMAX_MEMBER:0", {miz|!(s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> (!(x:num).
             (x:num) IN (s:num->bool)
             ==> (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) [1]
proof
  !(x:num) (s:num->bool).
      (!(x:num).
           (x:num) IN (s:num->bool)
           ==> (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) /\
      ~((x:num) IN (s:num->bool)) /\
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (!(x':num).
               (x':num) = (x:num) \/ (x':num) IN (s:num->bool)
               ==> (x':num) <=
                   (SETMAX:(num->bool)->num)
                   ((x:num) INSERT (s:num->bool))) [2]
  proof
    let x be num;
    let s be num->bool;
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> ~((x:num) IN (s:num->bool))
    ==> (!(x:num).
             (x:num) IN (s:num->bool)
             ==> (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool))
    ==> (!(x':num).
             (x':num) = (x:num) \/ (x':num) IN (s:num->bool)
             ==> (x':num) <=
                 (SETMAX:(num->bool)->num)
                 ((x:num) INSERT (s:num->bool))) [3]
    proof
      assume (FINITE:(num->bool)->bool) (s:num->bool) [4];
      assume ~((x:num) IN (s:num->bool)) [5];
      assume !(x:num).
                 (x:num) IN (s:num->bool)
                 ==> (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool) [6];
      !(x':num).
          (x':num) = (x:num)
          ==> (x':num) <=
              (if (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
               then (SETMAX:(num->bool)->num) (s:num->bool)
               else (x:num)) [7]
      proof
        let x' be num;
        assume (x':num) = (x:num) [8];
        (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
        ==> (x':num) <= (SETMAX:(num->bool)->num) (s:num->bool) [9]
        proof
          assume (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),6,5,4,8,10;
        ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool))
        ==> (x':num) <= (x:num) [11]
        proof
          assume ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) [12];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LE_REFL]),6,5,4,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,8,9,11;
      !(x':num).
          (x':num) IN (s:num->bool)
          ==> (x':num) <=
              (if (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
               then (SETMAX:(num->bool)->num) (s:num->bool)
               else (x:num)) [13]
      proof
        let x' be num;
        assume (x':num) IN (s:num->bool) [14];
        (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
        ==> (x':num) <= (SETMAX:(num->bool)->num) (s:num->bool) [15]
        proof
          assume (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool) [16];
          (x':num) <= (SETMAX:(num->bool)->num) (s:num->bool) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS]),6,5,4,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),6,5,4,14,16,17;
        ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool))
        ==> (x':num) <= (x:num) [18]
        proof
          assume ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) [19];
          (x':num) <= (x:num) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_CASES; LE_TRANS]),6,5,4,14,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),6,5,4,14,19,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,14,15,18;
      !(x':num).
          (x':num) = (x:num) \/ (x':num) IN (s:num->bool)
          ==> (x':num) <=
              (if (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
               then (SETMAX:(num->bool)->num) (s:num->bool)
               else (x:num)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),6,5,4,7,13;
      !(x':num).
          (x':num) = (x:num) \/ (x':num) IN (s:num->bool)
          ==> (x':num) <=
              (MAX:num->num->num) (x:num)
              ((SETMAX:(num->bool)->num) (s:num->bool)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MAX]),6,5,4,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SETMAX_LEMMA]),6,5,4,22;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (!(x:num). (x:num) IN {} ==> (x:num) <= (SETMAX:(num->bool)->num) {}) /\
  (!(x:num) (s:num->bool).
       (!(x:num).
            (x:num) IN (s:num->bool)
            ==> (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) /\
       ~((x:num) IN (s:num->bool)) /\
       (FINITE:(num->bool)->bool) (s:num->bool)
       ==> (!(x':num).
                (x':num) IN (x:num) INSERT (s:num->bool)
                ==> (x':num) <=
                    (SETMAX:(num->bool)->num)
                    ((x:num) INSERT (s:num->bool)))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY; IN_INSERT]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),23;
|miz}));;

let SETMAX_THM = Miz3_inline.prove
 (`(SETMAX {} = 0) /\
   (!x s. FINITE s ==>
           (SETMAX (x INSERT s) = MAX x (SETMAX s)))`,
  ("@binding:Arithmetic/fol.ml:325:4:SETMAX_THM:0", {miz|(SETMAX:(num->bool)->num) {} = 0 /\
(!(x:num) (s:num->bool).
     (FINITE:(num->bool)->bool) (s:num->bool)
     ==> (SETMAX:(num->bool)->num) ((x:num) INSERT (s:num->bool)) =
         (MAX:num->num->num) (x:num)
         ((SETMAX:(num->bool)->num) (s:num->bool))) [1]
proof
  (SETMAX:(num->bool)->num) {} = 0 [2] by ASM_SIMP_TAC [SETMAX_LEMMA];
  !(x:num) (s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (SETMAX:(num->bool)->num) ((x:num) INSERT (s:num->bool)) =
          (MAX:num->num->num) (x:num)
          ((SETMAX:(num->bool)->num) (s:num->bool)) [3]
  proof
    let x be num;
    let s be num->bool;
    assume (FINITE:(num->bool)->bool) (s:num->bool) [4];
    (x:num) IN (s:num->bool)
    ==> (SETMAX:(num->bool)->num) (s:num->bool) =
        (MAX:num->num->num) (x:num)
        ((SETMAX:(num->bool)->num) (s:num->bool)) [5]
    proof
      assume (x:num) IN (s:num->bool) [6];
      (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
      ==> (SETMAX:(num->bool)->num) (s:num->bool) =
          (SETMAX:(num->bool)->num) (s:num->bool) [7]
      proof
        assume (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SETMAX_MEMBER]),4,6,8;
      ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool))
      ==> (SETMAX:(num->bool)->num) (s:num->bool) = (x:num) [9]
      proof
        assume ~((x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SETMAX_MEMBER]),4,6,10;
      (SETMAX:(num->bool)->num) (s:num->bool) =
      (if (x:num) <= (SETMAX:(num->bool)->num) (s:num->bool)
       then (SETMAX:(num->bool)->num) (s:num->bool)
       else (x:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,6,7,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MAX]),4,6,11;
    ~((x:num) IN (s:num->bool))
    ==> (MAX:num->num->num) (x:num)
        ((SETMAX:(num->bool)->num) (s:num->bool)) =
        (MAX:num->num->num) (x:num)
        ((SETMAX:(num->bool)->num) (s:num->bool)) [12]
    proof
      assume ~((x:num) IN (s:num->bool)) [13];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [MAX]),4,13;
    (if (x:num) IN (s:num->bool)
     then (SETMAX:(num->bool)->num) (s:num->bool)
     else (MAX:num->num->num) (x:num)
          ((SETMAX:(num->bool)->num) (s:num->bool))) =
    (MAX:num->num->num) (x:num)
    ((SETMAX:(num->bool)->num) (s:num->bool)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SETMAX_LEMMA]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
|miz}));;

let SETMAX_UNION = Miz3_inline.prove
 (`!s t. FINITE(s UNION t)
         ==> (SETMAX(s UNION t) = MAX (SETMAX s) (SETMAX t))`,
  ("@binding:Arithmetic/fol.ml:333:4:SETMAX_UNION:0", {miz|!(s:num->bool) (t:num->bool).
    (FINITE:(num->bool)->bool) ((s:num->bool) UNION (t:num->bool))
    ==> (SETMAX:(num->bool)->num) ((s:num->bool) UNION (t:num->bool)) =
        (MAX:num->num->num) ((SETMAX:(num->bool)->num) (s:num->bool))
        ((SETMAX:(num->bool)->num) (t:num->bool)) [1]
proof
  !(t:num->bool).
      (FINITE:(num->bool)->bool) (t:num->bool)
      ==> (!(s:num->bool).
               (FINITE:(num->bool)->bool) (s:num->bool)
               ==> (SETMAX:(num->bool)->num)
                   ((s:num->bool) UNION (t:num->bool)) =
                   (MAX:num->num->num)
                   ((SETMAX:(num->bool)->num) (s:num->bool))
                   ((SETMAX:(num->bool)->num) (t:num->bool))) [2]
  proof
    let t be num->bool;
    (FINITE:(num->bool)->bool) (t:num->bool)
    ==> (!(s:num->bool).
             (FINITE:(num->bool)->bool) (s:num->bool)
             ==> (SETMAX:(num->bool)->num)
                 ((s:num->bool) UNION (t:num->bool)) =
                 (MAX:num->num->num)
                 ((SETMAX:(num->bool)->num) (s:num->bool))
                 ((SETMAX:(num->bool)->num) (t:num->bool))) [3]
    proof
      assume (FINITE:(num->bool)->bool) (t:num->bool) [4];
      (SETMAX:(num->bool)->num) (t:num->bool) =
      (MAX:num->num->num) 0 ((SETMAX:(num->bool)->num) (t:num->bool)) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [MAX; LE_0]),4;
      !(x:num) (s:num->bool).
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> ~((x:num) IN (s:num->bool))
          ==> (SETMAX:(num->bool)->num)
              ((s:num->bool) UNION (t:num->bool)) =
              (MAX:num->num->num)
              ((SETMAX:(num->bool)->num) (s:num->bool))
              ((SETMAX:(num->bool)->num) (t:num->bool))
          ==> (SETMAX:(num->bool)->num)
              ((x:num) INSERT (s:num->bool) UNION (t:num->bool)) =
              (MAX:num->num->num)
              ((SETMAX:(num->bool)->num)
              ((x:num) INSERT (s:num->bool)))
              ((SETMAX:(num->bool)->num) (t:num->bool)) [6]
      proof
        let x be num;
        let s be num->bool;
        assume (FINITE:(num->bool)->bool) (s:num->bool) [7];
        assume ~((x:num) IN (s:num->bool)) [8];
        assume (SETMAX:(num->bool)->num)
               ((s:num->bool) UNION (t:num->bool)) =
               (MAX:num->num->num)
               ((SETMAX:(num->bool)->num) (s:num->bool))
               ((SETMAX:(num->bool)->num) (t:num->bool)) [9];
        (MAX:num->num->num) (x:num)
        ((MAX:num->num->num) ((SETMAX:(num->bool)->num) (s:num->bool))
        ((SETMAX:(num->bool)->num) (t:num->bool))) =
        (MAX:num->num->num)
        ((MAX:num->num->num) (x:num)
        ((SETMAX:(num->bool)->num) (s:num->bool)))
        ((SETMAX:(num->bool)->num) (t:num->bool)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [MAX_ASSOC]),4,9,8,7;
        (SETMAX:(num->bool)->num)
        ((x:num) INSERT ((s:num->bool) UNION (t:num->bool))) =
        (MAX:num->num->num)
        ((SETMAX:(num->bool)->num) ((x:num) INSERT (s:num->bool)))
        ((SETMAX:(num->bool)->num) (t:num->bool)) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [SETMAX_THM; FINITE_UNION]),4,9,8,7,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"(x INSERT s) UNION t = x INSERT (s UNION t)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]"),4,9,8,7,11;
      !(x:num) (s:num->bool).
          (SETMAX:(num->bool)->num) ((s:num->bool) UNION (t:num->bool)) =
          (MAX:num->num->num) ((SETMAX:(num->bool)->num) (s:num->bool))
          ((SETMAX:(num->bool)->num) (t:num->bool)) /\
          ~((x:num) IN (s:num->bool)) /\
          (FINITE:(num->bool)->bool) (s:num->bool)
          ==> (SETMAX:(num->bool)->num)
              ((x:num) INSERT (s:num->bool) UNION (t:num->bool)) =
              (MAX:num->num->num)
              ((SETMAX:(num->bool)->num)
              ((x:num) INSERT (s:num->bool)))
              ((SETMAX:(num->bool)->num) (t:num->bool)) [12]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,6;
      (SETMAX:(num->bool)->num) (t:num->bool) =
      (MAX:num->num->num) 0 ((SETMAX:(num->bool)->num) (t:num->bool)) /\
      (!(x:num) (s:num->bool).
           (SETMAX:(num->bool)->num)
           ((s:num->bool) UNION (t:num->bool)) =
           (MAX:num->num->num)
           ((SETMAX:(num->bool)->num) (s:num->bool))
           ((SETMAX:(num->bool)->num) (t:num->bool)) /\
           ~((x:num) IN (s:num->bool)) /\
           (FINITE:(num->bool)->bool) (s:num->bool)
           ==> (SETMAX:(num->bool)->num)
               ((x:num) INSERT (s:num->bool) UNION (t:num->bool)) =
               (MAX:num->num->num)
               ((SETMAX:(num->bool)->num)
               ((x:num) INSERT (s:num->bool)))
               ((SETMAX:(num->bool)->num) (t:num->bool))) [13]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,12;
      (SETMAX:(num->bool)->num) ({} UNION (t:num->bool)) =
      (MAX:num->num->num) ((SETMAX:(num->bool)->num) {})
      ((SETMAX:(num->bool)->num) (t:num->bool)) /\
      (!(x:num) (s:num->bool).
           (SETMAX:(num->bool)->num)
           ((s:num->bool) UNION (t:num->bool)) =
           (MAX:num->num->num)
           ((SETMAX:(num->bool)->num) (s:num->bool))
           ((SETMAX:(num->bool)->num) (t:num->bool)) /\
           ~((x:num) IN (s:num->bool)) /\
           (FINITE:(num->bool)->bool) (s:num->bool)
           ==> (SETMAX:(num->bool)->num)
               ((x:num) INSERT (s:num->bool) UNION (t:num->bool)) =
               (MAX:num->num->num)
               ((SETMAX:(num->bool)->num)
               ((x:num) INSERT (s:num->bool)))
               ((SETMAX:(num->bool)->num) (t:num->bool))) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNION_EMPTY; SETMAX_THM]),4,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,14;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!t. FINITE(t) ==> !s. FINITE(s) ==>\n                        (SETMAX(s UNION t) = MAX (SETMAX s) (SETMAX t))")
  (fun th -> MESON_TAC [th; FINITE_UNION])),2;
|miz}));;

let VARIANT_FINITE = Miz3_inline.prove
 (`!s:num->bool. FINITE(s) ==> ~(VARIANT(s) IN s)`,
  ("@binding:Arithmetic/fol.ml:348:4:VARIANT_FINITE:0", {miz|!(s:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool)
    ==> ~((VARIANT:(num->bool)->num) (s:num->bool) IN (s:num->bool)) [1]
proof
  !(s:num->bool).
      (FINITE:(num->bool)->bool) (s:num->bool)
      ==> ~((SETMAX:(num->bool)->num) (s:num->bool) + 1 IN
            (s:num->bool)) [2]
    by MESON_TAC [SETMAX_MEMBER; ARITH_RULE (parse_term "~(x + 1 <= x)")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VARIANT]),2;
|miz}));;

let VARIANT_THM = Miz3_inline.prove
 (`!p. ~(VARIANT(FV p) IN FV(p))`,
  ("@binding:Arithmetic/fol.ml:353:4:VARIANT_THM:0", {miz|!(p:form).
    ~((VARIANT:(num->bool)->num) ((FV:form->num->bool) (p:form)) IN
      (FV:form->num->bool) (p:form)) [1]
proof
  let p be form;
  (FINITE:(num->bool)->bool) ((FV:form->num->bool) (p:form)) [2]
    by REWRITE_TAC [FV_FINITE];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC VARIANT_FINITE),2;
|miz}));;

let NOT_IN_VARIANT = Miz3_inline.prove
 (`!s t. FINITE s /\ t SUBSET s ==> ~(VARIANT(s) IN t)`,
  ("@binding:Arithmetic/fol.ml:357:4:NOT_IN_VARIANT:0", {miz|!(s:num->bool) (t:num->bool).
    (FINITE:(num->bool)->bool) (s:num->bool) /\
    (t:num->bool) SUBSET (s:num->bool)
    ==> ~((VARIANT:(num->bool)->num) (s:num->bool) IN (t:num->bool)) [1] by MESON_TAC [SUBSET; VARIANT_FINITE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Substitution within terms.                                                *)
(* ------------------------------------------------------------------------- *)

let termsubst = new_recursive_definition term_RECURSION
 `(termsubst v Z = Z) /\
  (!x. termsubst v (V x) = v(x)) /\
  (!t. termsubst v (Suc t) = Suc(termsubst v t)) /\
  (!s t. termsubst v (s ++ t) = termsubst v s ++ termsubst v t) /\
  (!s t. termsubst v (s ** t) = termsubst v s ** termsubst v t)`;;

let TERMVAL_TERMSUBST = Miz3_inline.prove
 (`!v i t. termval v (termsubst i t) = termval (termval v o i) t`,
  ("@binding:Arithmetic/fol.ml:372:4:TERMVAL_TERMSUBST:0", {miz|!(v:num->num) (i:num->term) (t:term).
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (t:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (t:term) [1]
proof
  let v be num->num;
  !(i:num->term) (t:term).
      (termval:(num->num)->term->num) (v:num->num)
      ((termsubst:(num->term)->term->term) (i:num->term) (t:term)) =
      (termval:(num->num)->term->num)
      ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
      (t:term) [2]
  proof
    let i be num->term;
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (Z:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (Z:term) /\
    (!(a:num).
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((V:num->term) (a:num))) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    ((V:num->term) (a:num))) /\
    (!(a:term).
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (a:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (a:term)
    ==> (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((Suc:term->term) (a:term))) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    ((Suc:term->term) (a:term))) /\
    (!(a0:term) (a1:term).
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (a0:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (a0:term) /\
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (a1:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (a1:term)
    ==> (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((a0:term) ++ (a1:term))) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    ((a0:term) ++ (a1:term))) /\
    (!(a0:term) (a1:term).
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (a0:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (a0:term) /\
    (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term) (a1:term)) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (a1:term)
    ==> (termval:(num->num)->term->num) (v:num->num)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((a0:term) ** (a1:term))) =
    (termval:(num->num)->term->num)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    ((a0:term) ** (a1:term))) [3]
      by SIMP_TAC [termval; termsubst; o_THM];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let TERMSUBST_TERMSUBST = Miz3_inline.prove
 (`!i j t. termsubst j (termsubst i t) = termsubst (termsubst j o i) t`,
  ("@binding:Arithmetic/fol.ml:377:4:TERMSUBST_TERMSUBST:0", {miz|!(i:num->term) (j:num->term) (t:term).
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (t:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (t:term) [1]
proof
  let i be num->term;
  !(j:num->term) (t:term).
      (termsubst:(num->term)->term->term) (j:num->term)
      ((termsubst:(num->term)->term->term) (i:num->term) (t:term)) =
      (termsubst:(num->term)->term->term)
      ((termsubst:(num->term)->term->term) (j:num->term) o
       (i:num->term))
      (t:term) [2]
  proof
    let j be num->term;
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (Z:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (Z:term) /\
    (!(a:num).
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((V:num->term) (a:num))) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    ((V:num->term) (a:num))) /\
    (!(a:term).
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (a:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (a:term)
    ==> (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((Suc:term->term) (a:term))) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    ((Suc:term->term) (a:term))) /\
    (!(a0:term) (a1:term).
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (a0:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (a0:term) /\
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (a1:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (a1:term)
    ==> (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((a0:term) ++ (a1:term))) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    ((a0:term) ++ (a1:term))) /\
    (!(a0:term) (a1:term).
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (a0:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (a0:term) /\
    (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term) (a1:term)) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    (a1:term)
    ==> (termsubst:(num->term)->term->term) (j:num->term)
    ((termsubst:(num->term)->term->term) (i:num->term)
    ((a0:term) ** (a1:term))) =
    (termsubst:(num->term)->term->term)
    ((termsubst:(num->term)->term->term) (j:num->term) o (i:num->term))
    ((a0:term) ** (a1:term))) [3]
      by SIMP_TAC [termval; termsubst; o_THM];
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let TERMSUBST_TRIV = Miz3_inline.prove
 (`!t. termsubst V t = t`,
  ("@binding:Arithmetic/fol.ml:382:4:TERMSUBST_TRIV:0", {miz|!(t:term).
    (termsubst:(num->term)->term->term) (V:num->term) (t:term) =
    (t:term) [1]
proof
  (termsubst:(num->term)->term->term) (V:num->term) (Z:term) = (Z:term) /\
  (!(a:num).
       (termsubst:(num->term)->term->term) (V:num->term)
       ((V:num->term) (a:num)) =
       (V:num->term) (a:num)) /\
  (!(a:term).
       (termsubst:(num->term)->term->term) (V:num->term) (a:term) =
       (a:term)
       ==> (termsubst:(num->term)->term->term) (V:num->term)
           ((Suc:term->term) (a:term)) =
           (Suc:term->term) (a:term)) /\
  (!(a0:term) (a1:term).
       (termsubst:(num->term)->term->term) (V:num->term) (a0:term) =
       (a0:term) /\
       (termsubst:(num->term)->term->term) (V:num->term) (a1:term) =
       (a1:term)
       ==> (termsubst:(num->term)->term->term) (V:num->term)
           ((a0:term) ++ (a1:term)) =
           (a0:term) ++ (a1:term)) /\
  (!(a0:term) (a1:term).
       (termsubst:(num->term)->term->term) (V:num->term) (a0:term) =
       (a0:term) /\
       (termsubst:(num->term)->term->term) (V:num->term) (a1:term) =
       (a1:term)
       ==> (termsubst:(num->term)->term->term) (V:num->term)
           ((a0:term) ** (a1:term)) =
           (a0:term) ** (a1:term)) [2] by SIMP_TAC [termsubst];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),2;
|miz}));;

let TERMSUBST_EQ = Miz3_inline.prove
 (`!t v v'. (!x. x IN (FVT t) ==> (v'(x) = v(x)))
            ==> (termsubst v' t = termsubst v t)`,
  ("@binding:Arithmetic/fol.ml:386:4:TERMSUBST_EQ:0", {miz|!(t:term) (v:num->term) (v':num->term).
    (!(x:num).
         (x:num) IN (FVT:term->num->bool) (t:term)
         ==> (v':num->term) (x:num) = (v:num->term) (x:num))
    ==> (termsubst:(num->term)->term->term) (v':num->term) (t:term) =
        (termsubst:(num->term)->term->term) (v:num->term) (t:term) [1]
proof
  !(a:num) (v:num->term) (v':num->term).
      (!(x:num).
           (x:num) = (a:num)
           ==> (v':num->term) (a:num) = (v:num->term) (a:num))
      ==> (v':num->term) (a:num) = (v:num->term) (a:num) [2]
    by MESON_TAC [];
  (!(v:num->term) (v':num->term).
       (!(x:num).
            (x:num) IN (FVT:term->num->bool) (Z:term)
            ==> (v':num->term) (x:num) = (v:num->term) (x:num))
       ==> (termsubst:(num->term)->term->term) (v':num->term) (Z:term) =
           (termsubst:(num->term)->term->term) (v:num->term) (Z:term)) /\
  (!(a:num) (v:num->term) (v':num->term).
       (!(x:num).
            (x:num) IN (FVT:term->num->bool) ((V:num->term) (a:num))
            ==> (v':num->term) (x:num) = (v:num->term) (x:num))
       ==> (termsubst:(num->term)->term->term) (v':num->term)
           ((V:num->term) (a:num)) =
           (termsubst:(num->term)->term->term) (v:num->term)
           ((V:num->term) (a:num))) /\
  (!(a:term).
       (!(v:num->term) (v':num->term).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a:term)
                 ==> (v':num->term) (x:num) = (v:num->term) (x:num))
            ==> (termsubst:(num->term)->term->term) (v':num->term)
                (a:term) =
                (termsubst:(num->term)->term->term) (v:num->term)
                (a:term))
       ==> (!(v:num->term) (v':num->term).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((Suc:term->term) (a:term))
                     ==> (v':num->term) (x:num) = (v:num->term) (x:num))
                ==> (termsubst:(num->term)->term->term) (v':num->term)
                    ((Suc:term->term) (a:term)) =
                    (termsubst:(num->term)->term->term) (v:num->term)
                    ((Suc:term->term) (a:term)))) /\
  (!(a0:term) (a1:term).
       (!(v:num->term) (v':num->term).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->term) (x:num) = (v:num->term) (x:num))
            ==> (termsubst:(num->term)->term->term) (v':num->term)
                (a0:term) =
                (termsubst:(num->term)->term->term) (v:num->term)
                (a0:term)) /\
       (!(v:num->term) (v':num->term).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->term) (x:num) = (v:num->term) (x:num))
            ==> (termsubst:(num->term)->term->term) (v':num->term)
                (a1:term) =
                (termsubst:(num->term)->term->term) (v:num->term)
                (a1:term))
       ==> (!(v:num->term) (v':num->term).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((a0:term) ++ (a1:term))
                     ==> (v':num->term) (x:num) = (v:num->term) (x:num))
                ==> (termsubst:(num->term)->term->term) (v':num->term)
                    ((a0:term) ++ (a1:term)) =
                    (termsubst:(num->term)->term->term) (v:num->term)
                    ((a0:term) ++ (a1:term)))) /\
  (!(a0:term) (a1:term).
       (!(v:num->term) (v':num->term).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a0:term)
                 ==> (v':num->term) (x:num) = (v:num->term) (x:num))
            ==> (termsubst:(num->term)->term->term) (v':num->term)
                (a0:term) =
                (termsubst:(num->term)->term->term) (v:num->term)
                (a0:term)) /\
       (!(v:num->term) (v':num->term).
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (a1:term)
                 ==> (v':num->term) (x:num) = (v:num->term) (x:num))
            ==> (termsubst:(num->term)->term->term) (v':num->term)
                (a1:term) =
                (termsubst:(num->term)->term->term) (v:num->term)
                (a1:term))
       ==> (!(v:num->term) (v':num->term).
                (!(x:num).
                     (x:num) IN
                     (FVT:term->num->bool) ((a0:term) ** (a1:term))
                     ==> (v':num->term) (x:num) = (v:num->term) (x:num))
                ==> (termsubst:(num->term)->term->term) (v':num->term)
                    ((a0:term) ** (a1:term)) =
                    (termsubst:(num->term)->term->term) (v:num->term)
                    ((a0:term) ** (a1:term)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [termsubst; FVT; IN_SING; IN_UNION]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),3;
|miz}));;

let TERMSUBST_FVT = Miz3_inline.prove
 (`!t i. FVT(termsubst i t) = {x | ?y. y IN FVT(t) /\ x IN FVT(i y)}`,
  ("@binding:Arithmetic/fol.ml:392:4:TERMSUBST_FVT:0", {miz|!(t:term) (i:num->term).
    (FVT:term->num->bool)
    ((termsubst:(num->term)->term->term) (i:num->term) (t:term)) =
    {(x:num) | ?(y:num).
                   (y:num) IN (FVT:term->num->bool) (t:term) /\
                   (x:num) IN
                   (FVT:term->num->bool) ((i:num->term) (y:num))} [1]
proof
  (!(a:num) (i:num->term) (x:num).
       ((x:num) IN (FVT:term->num->bool) ((i:num->term) (a:num))) =
       (?(y:num).
            (y:num) = (a:num) /\
            (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
  (!(a0:term) (a1:term).
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a0:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a0:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a1:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a1:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num))))
       ==> (!(i:num->term) (x:num).
                ((x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 (a0:term)) \/
                 (x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 (a1:term))) =
                (?(y:num).
                     ((y:num) IN (FVT:term->num->bool) (a0:term) \/
                      (y:num) IN (FVT:term->num->bool) (a1:term)) /\
                     (x:num) IN
                     (FVT:term->num->bool) ((i:num->term) (y:num))))) [2]
    by MESON_TAC [];
  (!(i:num->term) (x:num).
       ((x:num) IN {}) =
       (?(y:num).
            (y:num) IN {} /\
            (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
  (!(a:num) (i:num->term) (x:num).
       ((x:num) IN (FVT:term->num->bool) ((i:num->term) (a:num))) =
       (?(y:num).
            (y:num) IN {(a:num)} /\
            (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
  (!(a0:term) (a1:term).
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a0:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a0:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a1:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a1:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num))))
       ==> (!(i:num->term) (x:num).
                ((x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 (a0:term)) UNION
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 (a1:term))) =
                (?(y:num).
                     (y:num) IN
                     (FVT:term->num->bool) (a0:term) UNION
                     (FVT:term->num->bool) (a1:term) /\
                     (x:num) IN
                     (FVT:term->num->bool) ((i:num->term) (y:num))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNION; IN_SING; NOT_IN_EMPTY]),2;
  (!(i:num->term) (x:num).
       ((x:num) IN
        (FVT:term->num->bool)
        ((termsubst:(num->term)->term->term) (i:num->term) (Z:term))) =
       (?(y:num).
            (y:num) IN (FVT:term->num->bool) (Z:term) /\
            (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
  (!(a:num) (i:num->term) (x:num).
       ((x:num) IN
        (FVT:term->num->bool)
        ((termsubst:(num->term)->term->term) (i:num->term)
        ((V:num->term) (a:num)))) =
       (?(y:num).
            (y:num) IN (FVT:term->num->bool) ((V:num->term) (a:num)) /\
            (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
  (!(a:term).
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num))))
       ==> (!(i:num->term) (x:num).
                ((x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 ((Suc:term->term) (a:term)))) =
                (?(y:num).
                     (y:num) IN
                     (FVT:term->num->bool) ((Suc:term->term) (a:term)) /\
                     (x:num) IN
                     (FVT:term->num->bool) ((i:num->term) (y:num))))) /\
  (!(a0:term) (a1:term).
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a0:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a0:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a1:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a1:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num))))
       ==> (!(i:num->term) (x:num).
                ((x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 ((a0:term) ++ (a1:term)))) =
                (?(y:num).
                     (y:num) IN
                     (FVT:term->num->bool) ((a0:term) ++ (a1:term)) /\
                     (x:num) IN
                     (FVT:term->num->bool) ((i:num->term) (y:num))))) /\
  (!(a0:term) (a1:term).
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a0:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a0:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
       (!(i:num->term) (x:num).
            ((x:num) IN
             (FVT:term->num->bool)
             ((termsubst:(num->term)->term->term) (i:num->term)
             (a1:term))) =
            (?(y:num).
                 (y:num) IN (FVT:term->num->bool) (a1:term) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((i:num->term) (y:num))))
       ==> (!(i:num->term) (x:num).
                ((x:num) IN
                 (FVT:term->num->bool)
                 ((termsubst:(num->term)->term->term) (i:num->term)
                 ((a0:term) ** (a1:term)))) =
                (?(y:num).
                     (y:num) IN
                     (FVT:term->num->bool) ((a0:term) ** (a1:term)) /\
                     (x:num) IN
                     (FVT:term->num->bool) ((i:num->term) (y:num))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FVT; termsubst]),3;
  !(t:term) (i:num->term) (x:num).
      ((x:num) IN
       (FVT:term->num->bool)
       ((termsubst:(num->term)->term->term) (i:num->term) (t:term))) =
      (?(y:num).
           (y:num) IN (FVT:term->num->bool) (t:term) /\
           (x:num) IN (FVT:term->num->bool) ((i:num->term) (y:num))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),5;
|miz}));;

let TERMSUBST_ASSIGN = Miz3_inline.prove
 (`!x s t. ~(x IN FVT t) ==> (termsubst (x |=> s) t = t)`,
  ("@binding:Arithmetic/fol.ml:398:4:TERMSUBST_ASSIGN:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) (t :term)))))
       ((((=) :term->term->bool)
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (x :num)) (s :term)))
          (t :term))) (t :term))))))))) [1]
proof
  let x be num;
  let s t be term;
  assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [2];
  !(x':num).
      (x':num) IN (FVT:term->num->bool) (t:term)
      ==> (if (x':num) = (x:num)
           then (s:term)
           else (V:num->term) (x':num)) =
          (V:num->term) (x':num) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),2;
  (((!) :(num->bool)->bool)
   (\(x' :num).
    ((((==>) :bool->bool->bool)
      ((((IN) :num->(num->bool)->bool) (x' :num))
       ((FVT :term->num->bool) (t :term))))
     ((((=) :term->term->bool)
       (((((|=>) :num->term->num->term) (x :num)) (s :term)) (x' :num)))
      ((V :num->term) (x' :num)))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ASSIGN]),2,3;
  ((((=) :term->term->bool)
    (((termsubst :(num->term)->term->term)
      ((((|=>) :num->term->num->term) (x :num)) (s :term))) (t :term)))
   (((termsubst :(num->term)->term->term) (V :num->term)) (t :term))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC TERMSUBST_EQ),2,4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM TERMSUBST_TRIV]),2,5;
|miz}));;

let TERMSUBST_TRIVIAL = Miz3_inline.prove
 (`!v t. (!x. x IN FVT t ==> v x = V x) ==> termsubst v t = t`,
  ("@binding:Arithmetic/fol.ml:404:4:TERMSUBST_TRIVIAL:0", {miz|!(v:num->term) (t:term).
    (!(x:num).
         (x:num) IN (FVT:term->num->bool) (t:term)
         ==> (v:num->term) (x:num) = (V:num->term) (x:num))
    ==> (termsubst:(num->term)->term->term) (v:num->term) (t:term) =
        (t:term) [1] by MESON_TAC [TERMSUBST_EQ; TERMSUBST_TRIV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Formula substitution --- somewhat less trivial.                           *)
(* ------------------------------------------------------------------------- *)

let formsubst = new_recursive_definition form_RECURSION
  `(formsubst v False = False) /\
   (formsubst v True = True) /\
   (formsubst v (s === t) = termsubst v s === termsubst v t) /\
   (formsubst v (s << t) = termsubst v s << termsubst v t) /\
   (formsubst v (s <<= t) = termsubst v s <<= termsubst v t) /\
   (formsubst v (Not p) = Not(formsubst v p)) /\
   (formsubst v (p && q) = formsubst v p && formsubst v q) /\
   (formsubst v (p || q) = formsubst v p || formsubst v q) /\
   (formsubst v (p --> q) = formsubst v p --> formsubst v q) /\
   (formsubst v (p <-> q) = formsubst v p <-> formsubst v q) /\
   (formsubst v (!!x q) =
        let z = if ?y. y IN FV(!!x q) /\ x IN FVT(v(y))
                then VARIANT(FV(formsubst ((x |-> V x) v) q)) else x in
        !!z (formsubst ((x |-> V(z)) v) q)) /\
   (formsubst v (??x q) =
        let z = if ?y. y IN FV(??x q) /\ x IN FVT(v(y))
                then VARIANT(FV(formsubst ((x |-> V x) v) q)) else x in
        ??z (formsubst ((x |-> V(z)) v) q))`;;

let FORMSUBST_PROPERTIES = Miz3_inline.prove
 (`!p. (!i. FV(formsubst i p) = {x | ?y. y IN FV(p) /\ x IN FVT(i y)}) /\
       (!i v. holds v (formsubst i p) = holds (termval v o i) p)`,
  ("@binding:Arithmetic/fol.ml:432:4:FORMSUBST_PROPERTIES:0", {miz|!(p:form).
    (!(i:num->term).
         (FV:form->num->bool)
         ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
         {(x:num) | ?(y:num).
                        (y:num) IN (FV:form->num->bool) (p:form) /\
                        (x:num) IN
                        (FVT:term->num->bool) ((i:num->term) (y:num))}) /\
    (!(i:num->term) (v:num->num).
         (holds:(num->num)->form->bool) (v:num->num)
         ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
         (holds:(num->num)->form->bool)
         ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
         (p:form)) [1]
proof
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((=) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form)))))
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FV :form->num->bool) (a1 :form))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             ((((=) :bool->bool->bool)
               (((holds :(num->num)->form->bool) (v :num->num))
                (((formsubst :(num->term)->form->form) (i :num->term))
                 (a1 :form))))
              (((holds :(num->num)->form->bool)
                ((((o) :(term->num)->(num->term)->num->num)
                  ((termval :(num->num)->term->num) (v :num->num)))
                 (i :num->term))) (a1 :form)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((=) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool)
                 (((LET :(num->form)->num->form)
                   (\(z :num).
                    ((LET_END :form->form)
                     (((!! :num->form->form) (z :num))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (z :num)))
                         (i :num->term))) (a1 :form))))))
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((FV :form->num->bool) (a1 :form)))
                           (a0 :num))))
                        ((((IN) :num->(num->bool)->bool) (a0 :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         (i :num->term))) (a1 :form))))) (a0 :num))))))
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((DELETE) :(num->bool)->num->num->bool)
                     ((FV :form->num->bool) (a1 :form))) (a0 :num))))
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((!! :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (i :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((DELETE) :(num->bool)->num->num->bool)
                          ((FV :form->num->bool) (a1 :form)))
                         (a0 :num))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (i :num->term))) (a1 :form))))) (a0 :num)))))
             (((!) :(num->bool)->bool)
              (\(a :num).
               (((holds :(num->num)->form->bool)
                 (((((|->) :num->num->(num->num)->num->num) (a0 :num))
                   (a :num))
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (i :num->term)))) (a1 :form))))))))))))))) [2] by thenl_
  (then_
     (then_
        (then_
           (thenl_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (MAP_EVERY X_GEN_TAC
                                   [parse_term "x:num"; parse_term "p:form"])
                                STRIP_TAC) (REWRITE_TAC [AND_FORALL_THM]))
                          (X_GEN_TAC (parse_term "i:num->term"))) LET_TAC)
                    (CONV_TAC (TOP_DEPTH_CONV let_CONV)))
                 (SUBGOAL_THEN
                    (parse_term
                       "~(?y. y IN (FV(p) DELETE x) /\\ z IN FVT(i y))")
                    ASSUME_TAC))
              [then_
                 (then_
                    (then_
                       (then_
                          (then_ (then_ (EXPAND_TAC "z") COND_CASES_TAC)
                             (ASM_REWRITE_TAC []))
                          (MP_TAC
                             (SPEC (parse_term "formsubst ((x |-> V x) i) p")
                                VARIANT_THM)))
                       (ASM_REWRITE_TAC [valmod; IN_DELETE; CONTRAPOS_THM]))
                    (MATCH_MP_TAC MONO_EXISTS)) (SIMP_TAC []);
              ALL_TAC]) CONJ_TAC) GEN_TAC)
     (ASM_REWRITE_TAC [FV; IN_DELETE; holds]))
  [then_
     (then_
        (then_
           (then_ (REWRITE_TAC [LEFT_AND_EXISTS_THM; valmod]) AP_TERM_TAC)
           ABS_TAC) COND_CASES_TAC) (ASM_MESON_TAC [FVT; IN_SING; IN_DELETE]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (then_ (then_ AP_TERM_TAC ABS_TAC)
                                  (MATCH_MP_TAC HOLDS_VALUATION)) GEN_TAC)
                            (REWRITE_TAC [valmod; o_DEF])) COND_CASES_TAC)
                      (ASM_REWRITE_TAC [termval])) DISCH_TAC)
                (MATCH_MP_TAC TERMVAL_VALUATION)) GEN_TAC) (REWRITE_TAC []))
       COND_CASES_TAC) (ASM_MESON_TAC [IN_DELETE])];
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((=) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form)))))
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FV :form->num->bool) (a1 :form))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             ((((=) :bool->bool->bool)
               (((holds :(num->num)->form->bool) (v :num->num))
                (((formsubst :(num->term)->form->form) (i :num->term))
                 (a1 :form))))
              (((holds :(num->num)->form->bool)
                ((((o) :(term->num)->(num->term)->num->num)
                  ((termval :(num->num)->term->num) (v :num->num)))
                 (i :num->term))) (a1 :form)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((=) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool)
                 (((LET :(num->form)->num->form)
                   (\(z :num).
                    ((LET_END :form->form)
                     (((?? :num->form->form) (z :num))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (z :num)))
                         (i :num->term))) (a1 :form))))))
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((FV :form->num->bool) (a1 :form)))
                           (a0 :num))))
                        ((((IN) :num->(num->bool)->bool) (a0 :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         (i :num->term))) (a1 :form))))) (a0 :num))))))
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((((DELETE) :(num->bool)->num->num->bool)
                     ((FV :form->num->bool) (a1 :form))) (a0 :num))))
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->num)->bool)->bool)
           (\(v :num->num).
            ((((=) :bool->bool->bool)
              (((holds :(num->num)->form->bool) (v :num->num))
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((?? :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (i :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((((DELETE) :(num->bool)->num->num->bool)
                          ((FV :form->num->bool) (a1 :form)))
                         (a0 :num))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (i :num->term))) (a1 :form))))) (a0 :num)))))
             (((?) :(num->bool)->bool)
              (\(a :num).
               (((holds :(num->num)->form->bool)
                 (((((|->) :num->num->(num->num)->num->num) (a0 :num))
                   (a :num))
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (i :num->term)))) (a1 :form))))))))))))))) [3] from thenl_
  (then_
     (then_
        (then_
           (thenl_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (MAP_EVERY X_GEN_TAC
                                   [parse_term "x:num"; parse_term "p:form"])
                                STRIP_TAC) (REWRITE_TAC [AND_FORALL_THM]))
                          (X_GEN_TAC (parse_term "i:num->term"))) LET_TAC)
                    (CONV_TAC (TOP_DEPTH_CONV let_CONV)))
                 (SUBGOAL_THEN
                    (parse_term
                       "~(?y. y IN (FV(p) DELETE x) /\\ z IN FVT(i y))")
                    ASSUME_TAC))
              [then_
                 (then_
                    (then_
                       (then_
                          (then_ (then_ (EXPAND_TAC "z") COND_CASES_TAC)
                             (ASM_REWRITE_TAC []))
                          (MP_TAC
                             (SPEC (parse_term "formsubst ((x |-> V x) i) p")
                                VARIANT_THM)))
                       (ASM_REWRITE_TAC [valmod; IN_DELETE; CONTRAPOS_THM]))
                    (MATCH_MP_TAC MONO_EXISTS)) (SIMP_TAC []);
              ALL_TAC]) CONJ_TAC) GEN_TAC)
     (ASM_REWRITE_TAC [FV; IN_DELETE; holds]))
  [then_
     (then_
        (then_
           (then_ (REWRITE_TAC [LEFT_AND_EXISTS_THM; valmod]) AP_TERM_TAC)
           ABS_TAC) COND_CASES_TAC) (ASM_MESON_TAC [FVT; IN_SING; IN_DELETE]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (then_
                      (then_
                         (then_
                            (then_
                               (then_ (then_ AP_TERM_TAC ABS_TAC)
                                  (MATCH_MP_TAC HOLDS_VALUATION)) GEN_TAC)
                            (REWRITE_TAC [valmod; o_DEF])) COND_CASES_TAC)
                      (ASM_REWRITE_TAC [termval])) DISCH_TAC)
                (MATCH_MP_TAC TERMVAL_VALUATION)) GEN_TAC) (REWRITE_TAC []))
       COND_CASES_TAC) (ASM_MESON_TAC [IN_DELETE])];
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((=) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a1 :form)))))
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FV :form->num->bool) (a1 :form))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               ((((=) :bool->bool->bool)
                 (((holds :(num->num)->form->bool) (v :num->num))
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form))))
                (((holds :(num->num)->form->bool)
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (i :num->term))) (a1 :form)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :(num->bool)->bool)
              (\(x :num).
               ((((=) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FV :form->num->bool)
                   (((LET :(num->form)->num->form)
                     (\(z :num).
                      ((LET_END :form->form)
                       (((!! :num->form->form) (z :num))
                        (((formsubst :(num->term)->form->form)
                          (((((|->) :num->term->(num->term)->num->term)
                             (a0 :num)) ((V :num->term) (z :num)))
                           (i :num->term))) (a1 :form))))))
                    ((((COND :bool->num->num->num)
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((((DELETE) :(num->bool)->num->num->bool)
                              ((FV :form->num->bool) (a1 :form)))
                             (a0 :num))))
                          ((((IN) :num->(num->bool)->bool) (a0 :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num))))))))
                      ((VARIANT :(num->bool)->num)
                       ((FV :form->num->bool)
                        (((formsubst :(num->term)->form->form)
                          (((((|->) :num->term->(num->term)->num->term)
                             (a0 :num)) ((V :num->term) (a0 :num)))
                           (i :num->term))) (a1 :form))))) (a0 :num))))))
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((DELETE) :(num->bool)->num->num->bool)
                       ((FV :form->num->bool) (a1 :form))) (a0 :num))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->num)->bool)->bool)
             (\(v :num->num).
              ((((=) :bool->bool->bool)
                (((holds :(num->num)->form->bool) (v :num->num))
                 (((LET :(num->form)->num->form)
                   (\(z :num).
                    ((LET_END :form->form)
                     (((!! :num->form->form) (z :num))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (z :num)))
                         (i :num->term))) (a1 :form))))))
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((FV :form->num->bool) (a1 :form)))
                           (a0 :num))))
                        ((((IN) :num->(num->bool)->bool) (a0 :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         (i :num->term))) (a1 :form))))) (a0 :num)))))
               (((!) :(num->bool)->bool)
                (\(a :num).
                 (((holds :(num->num)->form->bool)
                   (((((|->) :num->num->(num->num)->num->num)
                      (a0 :num)) (a :num))
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (i :num->term)))) (a1 :form))))))))))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :(num->bool)->bool)
              (\(x :num).
               ((((=) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a1 :form)))))
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FV :form->num->bool) (a1 :form))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->num)->bool)->bool)
             (\(v :num->num).
              ((((=) :bool->bool->bool)
                (((holds :(num->num)->form->bool) (v :num->num))
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  (a1 :form))))
               (((holds :(num->num)->form->bool)
                 ((((o) :(term->num)->(num->term)->num->num)
                   ((termval :(num->num)->term->num) (v :num->num)))
                  (i :num->term))) (a1 :form)))))))))
        ((((/\) :bool->bool->bool)
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((=) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool)
                  (((LET :(num->form)->num->form)
                    (\(z :num).
                     ((LET_END :form->form)
                      (((?? :num->form->form) (z :num))
                       (((formsubst :(num->term)->form->form)
                         (((((|->) :num->term->(num->term)->num->term)
                            (a0 :num)) ((V :num->term) (z :num)))
                          (i :num->term))) (a1 :form))))))
                   ((((COND :bool->num->num->num)
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((((DELETE) :(num->bool)->num->num->bool)
                             ((FV :form->num->bool) (a1 :form)))
                            (a0 :num))))
                         ((((IN) :num->(num->bool)->bool) (a0 :num))
                          ((FVT :term->num->bool)
                           ((i :num->term) (y :num))))))))
                     ((VARIANT :(num->bool)->num)
                      ((FV :form->num->bool)
                       (((formsubst :(num->term)->form->form)
                         (((((|->) :num->term->(num->term)->num->term)
                            (a0 :num)) ((V :num->term) (a0 :num)))
                          (i :num->term))) (a1 :form))))) (a0 :num))))))
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((((DELETE) :(num->bool)->num->num->bool)
                      ((FV :form->num->bool) (a1 :form))) (a0 :num))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->num)->bool)->bool)
            (\(v :num->num).
             ((((=) :bool->bool->bool)
               (((holds :(num->num)->form->bool) (v :num->num))
                (((LET :(num->form)->num->form)
                  (\(z :num).
                   ((LET_END :form->form)
                    (((?? :num->form->form) (z :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (z :num)))
                        (i :num->term))) (a1 :form))))))
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((DELETE) :(num->bool)->num->num->bool)
                           ((FV :form->num->bool) (a1 :form)))
                          (a0 :num))))
                       ((((IN) :num->(num->bool)->bool) (a0 :num))
                        ((FVT :term->num->bool)
                         ((i :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        (i :num->term))) (a1 :form))))) (a0 :num)))))
              (((?) :(num->bool)->bool)
               (\(a :num).
                (((holds :(num->num)->form->bool)
                  (((((|->) :num->num->(num->num)->num->num) (a0 :num))
                    (a :num))
                   ((((o) :(term->num)->(num->term)->num->num)
                     ((termval :(num->num)->term->num) (v :num->num)))
                    (i :num->term)))) (a1 :form)))))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,3;
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((=) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FVT :term->num->bool) (a0 :term))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((i :num->term) (y :num))))))))
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FVT :term->num->bool) (a1 :term))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((/\) :bool->bool->bool)
                 ((((\/) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FVT :term->num->bool) (a0 :term))))
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((FVT :term->num->bool) (a1 :term)))))
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((=) :bool->bool->bool)
               ((((\/) :bool->bool->bool)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FVT :term->num->bool) (a0 :term))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((i :num->term) (y :num))))))))
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FVT :term->num->bool) (a1 :term))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FVT :term->num->bool) (a0 :term))))
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FVT :term->num->bool) (a1 :term)))))
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((=) :bool->bool->bool)
                ((((\/) :bool->bool->bool)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((FVT :term->num->bool) (a0 :term))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num))))))))
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FVT :term->num->bool) (a1 :term))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((\/) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FVT :term->num->bool) (a0 :term))))
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FVT :term->num->bool) (a1 :term)))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a :form).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((=) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a :form)))))
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((FV :form->num->bool) (a :form))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num)))))))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->num)->bool)->bool)
               (\(v :num->num).
                ((((=) :bool->bool->bool)
                  (((holds :(num->num)->form->bool) (v :num->num))
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a :form))))
                 (((holds :(num->num)->form->bool)
                   ((((o) :(term->num)->(num->term)->num->num)
                     ((termval :(num->num)->term->num) (v :num->num)))
                    (i :num->term))) (a :form)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((=) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a :form)))))
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FV :form->num->bool) (a :form))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               ((((=) :bool->bool->bool)
                 (((~) :bool->bool)
                  (((holds :(num->num)->form->bool) (v :num->num))
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a :form)))))
                (((~) :bool->bool)
                 (((holds :(num->num)->form->bool)
                   ((((o) :(term->num)->(num->term)->num->num)
                     ((termval :(num->num)->term->num) (v :num->num)))
                    (i :num->term))) (a :form)))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((=) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))))
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num)))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form))))
                      (((holds :(num->num)->form->bool)
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num))) (i :num->term))) (a0 :form)))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((=) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))))
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FVT :term->num->bool)
                           ((i :num->term) (y :num)))))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    ((((=) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form))))
                     (((holds :(num->num)->form->bool)
                       ((((o) :(term->num)->(num->term)->num->num)
                         ((termval :(num->num)->term->num)
                          (v :num->num))) (i :num->term))) (a1 :form))))))))))
             ((((/\) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((=) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))))
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FVT :term->num->bool)
                         ((i :num->term) (y :num)))))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  ((((=) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form))))
                     (((holds :(num->num)->form->bool) (v :num->num))
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form)))))
                   ((((/\) :bool->bool->bool)
                     (((holds :(num->num)->form->bool)
                       ((((o) :(term->num)->(num->term)->num->num)
                         ((termval :(num->num)->term->num)
                          (v :num->num))) (i :num->term))) (a0 :form)))
                    (((holds :(num->num)->form->bool)
                      ((((o) :(term->num)->(num->term)->num->num)
                        ((termval :(num->num)->term->num)
                         (v :num->num))) (i :num->term))) (a1 :form)))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form)))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form))))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a0 :form)))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((=) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form)))))
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num)))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      (((holds :(num->num)->form->bool)
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num))) (i :num->term))) (a1 :form))))))))))
              ((((/\) :bool->bool->bool)
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((=) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))))
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((\/) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form)))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num)))))))))))))
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->num)->bool)->bool)
                  (\(v :num->num).
                   ((((=) :bool->bool->bool)
                     ((((\/) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form))))
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form)))))
                    ((((\/) :bool->bool->bool)
                      (((holds :(num->num)->form->bool)
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num))) (i :num->term))) (a0 :form)))
                     (((holds :(num->num)->form->bool)
                       ((((o) :(term->num)->(num->term)->num->num)
                         ((termval :(num->num)->term->num)
                          (v :num->num))) (i :num->term))) (a1 :form)))))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form)))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a0 :form)))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a1 :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((=) :bool->bool->bool)
                       ((((\/) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form)))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form))))))
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((/\) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a1 :form)))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FVT :term->num->bool)
                           ((i :num->term) (y :num)))))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    ((((=) :bool->bool->bool)
                      ((((==>) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form))))
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form)))))
                     ((((==>) :bool->bool->bool)
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a0 :form)))
                      (((holds :(num->num)->form->bool)
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num))) (i :num->term))) (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (i :num->term)) (a0 :form)))))
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (y :num))
                               ((FV :form->num->bool) (a0 :form))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool)
                               ((i :num->term) (y :num)))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v :num->num))
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form))))
                         (((holds :(num->num)->form->bool)
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term)))
                          (a0 :form)))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a1 :form)))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a1 :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((=) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form)))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form))))))
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a1 :form)))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num)))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     ((((=) :bool->bool->bool)
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form))))
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))))
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a0 :form)))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(a0 :num).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a1 :form)))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a1 :form)))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((LET :(num->form)->num->form)
                             (\(z :num).
                              ((LET_END :form->form)
                               (((!! :num->form->form) (z :num))
                                (((formsubst :(num->term)->form->form)
                                  (((((|->) :num->term->(num->term)->num->term)
                                     (a0 :num))
                                    ((V :num->term) (z :num)))
                                   (i :num->term))) (a1 :form))))))
                            ((((COND :bool->num->num->num)
                               (((?) :(num->bool)->bool)
                                (\(y :num).
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (y :num))
                                    ((((DELETE) :(num->bool)->num->num->bool)
                                      ((FV :form->num->bool)
                                       (a1 :form))) (a0 :num))))
                                  ((((IN) :num->(num->bool)->bool)
                                    (a0 :num))
                                   ((FVT :term->num->bool)
                                    ((i :num->term) (y :num))))))))
                              ((VARIANT :(num->bool)->num)
                               ((FV :form->num->bool)
                                (((formsubst :(num->term)->form->form)
                                  (((((|->) :num->term->(num->term)->num->term)
                                     (a0 :num))
                                    ((V :num->term) (a0 :num)))
                                   (i :num->term))) (a1 :form)))))
                             (a0 :num))))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((FV :form->num->bool) (a1 :form)))
                              (a0 :num))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((LET :(num->form)->num->form)
                           (\(z :num).
                            ((LET_END :form->form)
                             (((!! :num->form->form) (z :num))
                              (((formsubst :(num->term)->form->form)
                                (((((|->) :num->term->(num->term)->num->term)
                                   (a0 :num))
                                  ((V :num->term) (z :num)))
                                 (i :num->term))) (a1 :form))))))
                          ((((COND :bool->num->num->num)
                             (((?) :(num->bool)->bool)
                              (\(y :num).
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (y :num))
                                  ((((DELETE) :(num->bool)->num->num->bool)
                                    ((FV :form->num->bool) (a1 :form)))
                                   (a0 :num))))
                                ((((IN) :num->(num->bool)->bool)
                                  (a0 :num))
                                 ((FVT :term->num->bool)
                                  ((i :num->term) (y :num))))))))
                            ((VARIANT :(num->bool)->num)
                             ((FV :form->num->bool)
                              (((formsubst :(num->term)->form->form)
                                (((((|->) :num->term->(num->term)->num->term)
                                   (a0 :num))
                                  ((V :num->term) (a0 :num)))
                                 (i :num->term))) (a1 :form)))))
                           (a0 :num)))))
                       (((!) :(num->bool)->bool)
                        (\(a :num).
                         (((holds :(num->num)->form->bool)
                           (((((|->) :num->num->(num->num)->num->num)
                              (a0 :num)) (a :num))
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num))) (i :num->term))))
                          (a1 :form))))))))))))))))
           (((!) :(num->bool)->bool)
            (\(a0 :num).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a1 :form)))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((=) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((LET :(num->form)->num->form)
                            (\(z :num).
                             ((LET_END :form->form)
                              (((?? :num->form->form) (z :num))
                               (((formsubst :(num->term)->form->form)
                                 (((((|->) :num->term->(num->term)->num->term)
                                    (a0 :num))
                                   ((V :num->term) (z :num)))
                                  (i :num->term))) (a1 :form))))))
                           ((((COND :bool->num->num->num)
                              (((?) :(num->bool)->bool)
                               (\(y :num).
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (y :num))
                                   ((((DELETE) :(num->bool)->num->num->bool)
                                     ((FV :form->num->bool) (a1 :form)))
                                    (a0 :num))))
                                 ((((IN) :num->(num->bool)->bool)
                                   (a0 :num))
                                  ((FVT :term->num->bool)
                                   ((i :num->term) (y :num))))))))
                             ((VARIANT :(num->bool)->num)
                              ((FV :form->num->bool)
                               (((formsubst :(num->term)->form->form)
                                 (((((|->) :num->term->(num->term)->num->term)
                                    (a0 :num))
                                   ((V :num->term) (a0 :num)))
                                  (i :num->term))) (a1 :form)))))
                            (a0 :num))))))
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((((DELETE) :(num->bool)->num->num->bool)
                              ((FV :form->num->bool) (a1 :form)))
                             (a0 :num))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num)))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((LET :(num->form)->num->form)
                          (\(z :num).
                           ((LET_END :form->form)
                            (((?? :num->form->form) (z :num))
                             (((formsubst :(num->term)->form->form)
                               (((((|->) :num->term->(num->term)->num->term)
                                  (a0 :num)) ((V :num->term) (z :num)))
                                (i :num->term))) (a1 :form))))))
                         ((((COND :bool->num->num->num)
                            (((?) :(num->bool)->bool)
                             (\(y :num).
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (y :num))
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((FV :form->num->bool) (a1 :form)))
                                  (a0 :num))))
                               ((((IN) :num->(num->bool)->bool)
                                 (a0 :num))
                                ((FVT :term->num->bool)
                                 ((i :num->term) (y :num))))))))
                           ((VARIANT :(num->bool)->num)
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (((((|->) :num->term->(num->term)->num->term)
                                  (a0 :num))
                                 ((V :num->term) (a0 :num)))
                                (i :num->term))) (a1 :form)))))
                          (a0 :num)))))
                      (((?) :(num->bool)->bool)
                       (\(a :num).
                        (((holds :(num->num)->form->bool)
                          (((((|->) :num->num->(num->num)->num->num)
                             (a0 :num)) (a :num))
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term))))
                         (a1 :form)))))))))))))))))))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (thenl_ CONJ_TAC [MESON_TAC []; ALL_TAC])),4;
  ((((/\) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      (((!) :((num->term)->bool)->bool)
       (\(i :num->term).
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((=) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FV :form->num->bool)
              (((formsubst :(num->term)->form->form) (i :num->term))
               (False :form)))))
           (((?) :(num->bool)->bool)
            (\(y :num).
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((FV :form->num->bool) (False :form))))
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
     (((!) :((num->term)->bool)->bool)
      (\(i :num->term).
       (((!) :((num->num)->bool)->bool)
        (\(v :num->num).
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v :num->num))
            (((formsubst :(num->term)->form->form) (i :num->term))
             (False :form))))
          (((holds :(num->num)->form->bool)
            ((((o) :(term->num)->(num->term)->num->num)
              ((termval :(num->num)->term->num) (v :num->num)))
             (i :num->term))) (False :form)))))))))
   ((((/\) :bool->bool->bool)
     ((((/\) :bool->bool->bool)
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :(num->bool)->bool)
          (\(x :num).
           ((((=) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool)
               (((formsubst :(num->term)->form->form) (i :num->term))
                (True :form)))))
            (((?) :(num->bool)->bool)
             (\(y :num).
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (y :num))
                 ((FV :form->num->bool) (True :form))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
      (((!) :((num->term)->bool)->bool)
       (\(i :num->term).
        (((!) :((num->num)->bool)->bool)
         (\(v :num->num).
          ((((=) :bool->bool->bool)
            (((holds :(num->num)->form->bool) (v :num->num))
             (((formsubst :(num->term)->form->form) (i :num->term))
              (True :form))))
           (((holds :(num->num)->form->bool)
             ((((o) :(term->num)->(num->term)->num->num)
               ((termval :(num->num)->term->num) (v :num->num)))
              (i :num->term))) (True :form)))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((/\) :bool->bool->bool)
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((=) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term))
                     ((((===) :term->term->form) (a0 :term))
                      (a1 :term))))))
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FV :form->num->bool)
                       ((((===) :term->term->form) (a0 :term))
                        (a1 :term)))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((i :num->term) (y :num)))))))))))))
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               ((((=) :bool->bool->bool)
                 (((holds :(num->num)->form->bool) (v :num->num))
                  (((formsubst :(num->term)->form->form)
                    (i :num->term))
                   ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
                (((holds :(num->num)->form->bool)
                  ((((o) :(term->num)->(num->term)->num->num)
                    ((termval :(num->num)->term->num) (v :num->num)))
                   (i :num->term)))
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((/\) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((=) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term))
                      ((((<<) :term->term->form) (a0 :term))
                       (a1 :term))))))
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((FV :form->num->bool)
                        ((((<<) :term->term->form) (a0 :term))
                         (a1 :term)))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num)))))))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->num)->bool)->bool)
               (\(v :num->num).
                ((((=) :bool->bool->bool)
                  (((holds :(num->num)->form->bool) (v :num->num))
                   (((formsubst :(num->term)->form->form)
                     (i :num->term))
                    ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
                 (((holds :(num->num)->form->bool)
                   ((((o) :(term->num)->(num->term)->num->num)
                     ((termval :(num->num)->term->num) (v :num->num)))
                    (i :num->term)))
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((/\) :bool->bool->bool)
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((=) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term))
                       ((((<<=) :term->term->form) (a0 :term))
                        (a1 :term))))))
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool)
                         ((((<<=) :term->term->form) (a0 :term))
                          (a1 :term)))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num)))))))))))))
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 ((((=) :bool->bool->bool)
                   (((holds :(num->num)->form->bool) (v :num->num))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term))
                     ((((<<=) :term->term->form) (a0 :term))
                      (a1 :term)))))
                  (((holds :(num->num)->form->bool)
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (i :num->term)))
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((=) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a :form)))))
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (a :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FVT :term->num->bool)
                         ((i :num->term) (y :num)))))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->num)->bool)->bool)
                 (\(v :num->num).
                  ((((=) :bool->bool->bool)
                    (((holds :(num->num)->form->bool) (v :num->num))
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a :form))))
                   (((holds :(num->num)->form->bool)
                     ((((o) :(term->num)->(num->term)->num->num)
                       ((termval :(num->num)->term->num) (v :num->num)))
                      (i :num->term))) (a :form)))))))))
            ((((/\) :bool->bool->bool)
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((=) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) ((Not :form->form) (a :form))))))
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool)
                         ((Not :form->form) (a :form)))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num)))))))))))))
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->num)->bool)->bool)
                (\(v :num->num).
                 ((((=) :bool->bool->bool)
                   (((holds :(num->num)->form->bool) (v :num->num))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) ((Not :form->form) (a :form)))))
                  (((holds :(num->num)->form->bool)
                    ((((o) :(term->num)->(num->term)->num->num)
                      ((termval :(num->num)->term->num) (v :num->num)))
                     (i :num->term))) ((Not :form->form) (a :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form)))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a0 :form)))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        (a1 :form))))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((=) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term))
                          ((((&&) :form->form->form) (a0 :form))
                           (a1 :form))))))
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool)
                            ((((&&) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FVT :term->num->bool)
                           ((i :num->term) (y :num)))))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->num)->bool)->bool)
                   (\(v :num->num).
                    ((((=) :bool->bool->bool)
                      (((holds :(num->num)->form->bool) (v :num->num))
                       (((formsubst :(num->term)->form->form)
                         (i :num->term))
                        ((((&&) :form->form->form) (a0 :form))
                         (a1 :form)))))
                     (((holds :(num->num)->form->bool)
                       ((((o) :(term->num)->(num->term)->num->num)
                         ((termval :(num->num)->term->num)
                          (v :num->num))) (i :num->term)))
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (i :num->term)) (a0 :form)))))
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (y :num))
                               ((FV :form->num->bool) (a0 :form))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool)
                               ((i :num->term) (y :num)))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v :num->num))
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form))))
                         (((holds :(num->num)->form->bool)
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term)))
                          (a0 :form)))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a1 :form)))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (a1 :form))))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((=) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term))
                           ((((||) :form->form->form) (a0 :form))
                            (a1 :form))))))
                       (((?) :(num->bool)->bool)
                        (\(y :num).
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool)
                             ((((||) :form->form->form) (a0 :form))
                              (a1 :form)))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FVT :term->num->bool)
                            ((i :num->term) (y :num)))))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->num)->bool)->bool)
                    (\(v :num->num).
                     ((((=) :bool->bool->bool)
                       (((holds :(num->num)->form->bool) (v :num->num))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term))
                         ((((||) :form->form->form) (a0 :form))
                          (a1 :form)))))
                      (((holds :(num->num)->form->bool)
                        ((((o) :(term->num)->(num->term)->num->num)
                          ((termval :(num->num)->term->num)
                           (v :num->num))) (i :num->term)))
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((!) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((=) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              (((formsubst :(num->term)->form->form)
                                (i :num->term)) (a0 :form)))))
                           (((?) :(num->bool)->bool)
                            (\(y :num).
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (y :num))
                                ((FV :form->num->bool) (a0 :form))))
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool)
                                ((i :num->term) (y :num)))))))))))))
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->num)->bool)->bool)
                        (\(v :num->num).
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v :num->num))
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form))))
                          (((holds :(num->num)->form->bool)
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num))) (i :num->term)))
                           (a0 :form)))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (i :num->term)) (a1 :form)))))
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (y :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool)
                               ((i :num->term) (y :num)))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v :num->num))
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form))))
                         (((holds :(num->num)->form->bool)
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term)))
                          (a1 :form))))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((=) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term))
                            ((((-->) :form->form->form) (a0 :form))
                             (a1 :form))))))
                        (((?) :(num->bool)->bool)
                         (\(y :num).
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (y :num))
                             ((FV :form->num->bool)
                              ((((-->) :form->form->form) (a0 :form))
                               (a1 :form)))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FVT :term->num->bool)
                             ((i :num->term) (y :num)))))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->num)->bool)->bool)
                     (\(v :num->num).
                      ((((=) :bool->bool->bool)
                        (((holds :(num->num)->form->bool)
                          (v :num->num))
                         (((formsubst :(num->term)->form->form)
                           (i :num->term))
                          ((((-->) :form->form->form) (a0 :form))
                           (a1 :form)))))
                       (((holds :(num->num)->form->bool)
                         ((((o) :(term->num)->(num->term)->num->num)
                           ((termval :(num->num)->term->num)
                            (v :num->num))) (i :num->term)))
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       (((!) :((num->term)->bool)->bool)
                        (\(i :num->term).
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((=) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool)
                               (((formsubst :(num->term)->form->form)
                                 (i :num->term)) (a0 :form)))))
                            (((?) :(num->bool)->bool)
                             (\(y :num).
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (y :num))
                                 ((FV :form->num->bool) (a0 :form))))
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool)
                                 ((i :num->term) (y :num)))))))))))))
                      (((!) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((!) :((num->num)->bool)->bool)
                         (\(v :num->num).
                          ((((=) :bool->bool->bool)
                            (((holds :(num->num)->form->bool)
                              (v :num->num))
                             (((formsubst :(num->term)->form->form)
                               (i :num->term)) (a0 :form))))
                           (((holds :(num->num)->form->bool)
                             ((((o) :(term->num)->(num->term)->num->num)
                               ((termval :(num->num)->term->num)
                                (v :num->num))) (i :num->term)))
                            (a0 :form)))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((=) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              (((formsubst :(num->term)->form->form)
                                (i :num->term)) (a1 :form)))))
                           (((?) :(num->bool)->bool)
                            (\(y :num).
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (y :num))
                                ((FV :form->num->bool) (a1 :form))))
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool)
                                ((i :num->term) (y :num)))))))))))))
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->num)->bool)->bool)
                        (\(v :num->num).
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v :num->num))
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a1 :form))))
                          (((holds :(num->num)->form->bool)
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num))) (i :num->term)))
                           (a1 :form))))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term))
                             ((((<->) :form->form->form) (a0 :form))
                              (a1 :form))))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool)
                               ((((<->) :form->form->form) (a0 :form))
                                (a1 :form)))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term))
                           ((((<->) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      (((!) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((=) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              (((formsubst :(num->term)->form->form)
                                (i :num->term)) (a1 :form)))))
                           (((?) :(num->bool)->bool)
                            (\(y :num).
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (y :num))
                                ((FV :form->num->bool) (a1 :form))))
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool)
                                ((i :num->term) (y :num)))))))))))))
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->num)->bool)->bool)
                        (\(v :num->num).
                         ((((=) :bool->bool->bool)
                           (((holds :(num->num)->form->bool)
                             (v :num->num))
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a1 :form))))
                          (((holds :(num->num)->form->bool)
                            ((((o) :(term->num)->(num->term)->num->num)
                              ((termval :(num->num)->term->num)
                               (v :num->num))) (i :num->term)))
                           (a1 :form)))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (i :num->term))
                              (((!! :num->form->form) (a0 :num))
                               (a1 :form))))))
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (y :num))
                               ((FV :form->num->bool)
                                (((!! :num->form->form) (a0 :num))
                                 (a1 :form)))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool)
                               ((i :num->term) (y :num)))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v :num->num))
                           (((formsubst :(num->term)->form->form)
                             (i :num->term))
                            (((!! :num->form->form) (a0 :num))
                             (a1 :form)))))
                         (((holds :(num->num)->form->bool)
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term)))
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (i :num->term)) (a1 :form)))))
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (y :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool)
                               ((i :num->term) (y :num)))))))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->num)->bool)->bool)
                       (\(v :num->num).
                        ((((=) :bool->bool->bool)
                          (((holds :(num->num)->form->bool)
                            (v :num->num))
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form))))
                         (((holds :(num->num)->form->bool)
                           ((((o) :(term->num)->(num->term)->num->num)
                             ((termval :(num->num)->term->num)
                              (v :num->num))) (i :num->term)))
                          (a1 :form)))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term))
                             (((?? :num->form->form) (a0 :num))
                              (a1 :form))))))
                         (((?) :(num->bool)->bool)
                          (\(y :num).
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (y :num))
                              ((FV :form->num->bool)
                               (((?? :num->form->form) (a0 :num))
                                (a1 :form)))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool)
                              ((i :num->term) (y :num)))))))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->num)->bool)->bool)
                      (\(v :num->num).
                       ((((=) :bool->bool->bool)
                         (((holds :(num->num)->form->bool)
                           (v :num->num))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term))
                           (((?? :num->form->form) (a0 :num))
                            (a1 :form)))))
                        (((holds :(num->num)->form->bool)
                          ((((o) :(term->num)->(num->term)->num->num)
                            ((termval :(num->num)->term->num)
                             (v :num->num))) (i :num->term)))
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))))))))))))))))))))))) [6] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FV;
  holds;
  formsubst;
  TERMSUBST_FVT;
  IN_ELIM_THM;
  NOT_IN_EMPTY;
  IN_UNION;
  TERMVAL_TERMSUBST]),5;
  !(p:form).
      (!(i:num->term) (x:num).
           ((x:num) IN
            (FV:form->num->bool)
            ((formsubst:(num->term)->form->form) (i:num->term)
            (p:form))) =
           (?(y:num).
                (y:num) IN (FV:form->num->bool) (p:form) /\
                (x:num) IN
                (FVT:term->num->bool) ((i:num->term) (y:num)))) /\
      (!(i:num->term) (v:num->num).
           (holds:(num->num)->form->bool) (v:num->num)
           ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
           (holds:(num->num)->form->bool)
           ((termval:(num->num)->term->num) (v:num->num) o
            (i:num->term))
           (p:form)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),7;
|miz}));;

let FORMSUBST_FV = Miz3_inline.prove
 (`!p i. FV(formsubst i p) = {x | ?y. y IN FV(p) /\ x IN FVT(i y)}`,
  ("@binding:Arithmetic/fol.ml:459:4:FORMSUBST_FV:0", {miz|!(p:form) (i:num->term).
    (FV:form->num->bool)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    {(x:num) | ?(y:num).
                   (y:num) IN (FV:form->num->bool) (p:form) /\
                   (x:num) IN
                   (FVT:term->num->bool) ((i:num->term) (y:num))} [1] by REWRITE_TAC [FORMSUBST_PROPERTIES];
|miz}));;

let HOLDS_FORMSUBST = Miz3_inline.prove
 (`!p i v. holds v (formsubst i p) <=> holds (termval v o i) p`,
  ("@binding:Arithmetic/fol.ml:463:4:HOLDS_FORMSUBST:0", {miz|!(p:form) (i:num->term) (v:num->num).
    (holds:(num->num)->form->bool) (v:num->num)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (holds:(num->num)->form->bool)
    ((termval:(num->num)->term->num) (v:num->num) o (i:num->term))
    (p:form) [1] by REWRITE_TAC [FORMSUBST_PROPERTIES];
|miz}));;

let FORMSUBST_EQ = Miz3_inline.prove
 (`!p i j. (!x. x IN FV(p) ==> (i(x) = j(x)))
           ==> (formsubst i p = formsubst j p)`,
  ("@binding:Arithmetic/fol.ml:467:4:FORMSUBST_EQ:0", {miz|!(p:form) (i:num->term) (j:num->term).
    (!(x:num).
         (x:num) IN (FV:form->num->bool) (p:form)
         ==> (i:num->term) (x:num) = (j:num->term) (x:num))
    ==> (formsubst:(num->term)->form->form) (i:num->term) (p:form) =
        (formsubst:(num->term)->form->form) (j:num->term) (p:form) [1]
proof
  ((((/\) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :(term->bool)->bool)
                 (\(a0 :term).
                  (((!) :(term->bool)->bool)
                   (\(a1 :term).
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((\/) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (a0 :term))))
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (a1 :term)))))
                             ((((=) :term->term->bool)
                               ((i :num->term) (x :num)))
                              ((j :num->term) (x :num)))))))
                         ((((=) :form->form->bool)
                           ((((===) :term->term->form)
                             (((termsubst :(num->term)->term->term)
                               (i :num->term)) (a0 :term)))
                            (((termsubst :(num->term)->term->term)
                              (i :num->term)) (a1 :term))))
                          ((((===) :term->term->form)
                            (((termsubst :(num->term)->term->term)
                              (j :num->term)) (a0 :term)))
                           (((termsubst :(num->term)->term->term)
                             (j :num->term)) (a1 :term))))))))))))))
               (((!) :(term->bool)->bool)
                (\(a0 :term).
                 (((!) :(term->bool)->bool)
                  (\(a1 :term).
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((\/) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (a0 :term))))
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (a1 :term)))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          ((((<<) :term->term->form)
                            (((termsubst :(num->term)->term->term)
                              (i :num->term)) (a0 :term)))
                           (((termsubst :(num->term)->term->term)
                             (i :num->term)) (a1 :term))))
                         ((((<<) :term->term->form)
                           (((termsubst :(num->term)->term->term)
                             (j :num->term)) (a0 :term)))
                          (((termsubst :(num->term)->term->term)
                            (j :num->term)) (a1 :term)))))))))))))))
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((\/) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FVT :term->num->bool) (a0 :term))))
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FVT :term->num->bool) (a1 :term)))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        ((((<<=) :term->term->form)
                          (((termsubst :(num->term)->term->term)
                            (i :num->term)) (a0 :term)))
                         (((termsubst :(num->term)->term->term)
                           (i :num->term)) (a1 :term))))
                       ((((<<=) :term->term->form)
                         (((termsubst :(num->term)->term->term)
                           (j :num->term)) (a0 :term)))
                        (((termsubst :(num->term)->term->term)
                          (j :num->term)) (a1 :term)))))))))))))))
           (((!) :(form->bool)->bool)
            (\(a :form).
             ((((==>) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a :form))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a :form)))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a :form))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     ((Not :form->form)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a :form))))
                    ((Not :form->form)
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a :form))))))))))))))
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a0 :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a1 :form))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     ((((&&) :form->form->form)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form))))
                    ((((&&) :form->form->form)
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a1 :form))))))))))))))))
       (((!) :(form->bool)->bool)
        (\(a0 :form).
         (((!) :(form->bool)->bool)
          (\(a1 :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a0 :form)))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a1 :form)))
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a1 :form))))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a0 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a1 :form)))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   ((((||) :form->form->form)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a0 :form)))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a1 :form))))
                  ((((||) :form->form->form)
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a0 :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a1 :form))))))))))))))))
     (((!) :(form->bool)->bool)
      (\(a0 :form).
       (((!) :(form->bool)->bool)
        (\(a1 :form).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a0 :form))))
                      ((((=) :term->term->bool)
                        ((i :num->term) (x :num)))
                       ((j :num->term) (x :num)))))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a0 :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a0 :form)))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a1 :form))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a1 :form)))
                  (((formsubst :(num->term)->form->form)
                    (j :num->term)) (a1 :form))))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a0 :form))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 ((((-->) :form->form->form)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a0 :form)))
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form))))
                ((((-->) :form->form->form)
                  (((formsubst :(num->term)->form->form)
                    (j :num->term)) (a0 :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a1 :form))))))))))))))))
   (((!) :(form->bool)->bool)
    (\(a0 :form).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->term)->bool)->bool)
              (\(j :num->term).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a0 :form))))
                    ((((=) :term->term->bool)
                      ((i :num->term) (x :num)))
                     ((j :num->term) (x :num)))))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a0 :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a0 :form)))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  (a1 :form)))
                (((formsubst :(num->term)->form->form) (j :num->term))
                 (a1 :form))))))))))
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a0 :form))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form)))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               ((((<->) :form->form->form)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  (a0 :form)))
                (((formsubst :(num->term)->form->form) (i :num->term))
                 (a1 :form))))
              ((((<->) :form->form->form)
                (((formsubst :(num->term)->form->form) (j :num->term))
                 (a0 :form)))
               (((formsubst :(num->term)->form->form) (j :num->term))
                (a1 :form))))))))))))))) [2] by MESON_TAC [TERMSUBST_EQ];
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool) (p :form))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((formsubst :(num->term)->form->form) (i :num->term))
                (p :form)))
              (((formsubst :(num->term)->form->form) (j :num->term))
               (p :form)))))))))
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :((num->term)->bool)->bool)
          (\(j :num->term).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(x' :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x' :num))
                    ((FV :form->num->bool) (p :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (x' :num)) (x :num)))))
                ((((=) :term->term->bool) ((i :num->term) (x' :num)))
                 ((j :num->term) (x' :num)))))))
            ((((=) :form->form->bool)
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((!! :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (z :num)))
                      (i :num->term))) (p :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (p :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (x :num)))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (x :num)))
                      (i :num->term))) (p :form))))) (x :num))))
             (((LET :(num->form)->num->form)
               (\(z :num).
                ((LET_END :form->form)
                 (((!! :num->form->form) (z :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (z :num)))
                     (j :num->term))) (p :form))))))
              ((((COND :bool->num->num->num)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool) (p :form))))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool) (y :num)) (x :num)))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((j :num->term) (y :num))))))))
                ((VARIANT :(num->bool)->num)
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (x :num)))
                     (j :num->term))) (p :form))))) (x :num)))))))))))))) [3]
  proof
    let p be form;
    let x be num;
  qed from thenl_
  (then_
     (then_
        (thenl_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_ DISCH_TAC
                             (MAP_EVERY X_GEN_TAC
                                [parse_term "i:num->term";
                                parse_term "j:num->term"])) DISCH_TAC)
                       (REWRITE_TAC [LET_DEF; LET_END_DEF; form_INJ]))
                    (MATCH_MP_TAC
                       (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))))
                 (SIMP_TAC [])) CONJ_TAC)
           [ALL_TAC;
           then_
             (then_
                (then_ (DISCH_THEN (K ALL_TAC)) (FIRST_ASSUM MATCH_MP_TAC))
                (REWRITE_TAC [valmod])) (ASM_SIMP_TAC [])]) AP_THM_TAC)
     BINOP_TAC)
  [ASM_MESON_TAC [];
  then_
    (then_ (then_ (then_ AP_TERM_TAC AP_TERM_TAC) (FIRST_ASSUM MATCH_MP_TAC))
       (REWRITE_TAC [valmod])) (ASM_MESON_TAC [])];
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool) (a1 :form))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((formsubst :(num->term)->form->form) (i :num->term))
                (a1 :form)))
              (((formsubst :(num->term)->form->form) (j :num->term))
               (a1 :form)))))))))
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :((num->term)->bool)->bool)
          (\(j :num->term).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(x :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                ((((=) :term->term->bool) ((i :num->term) (x :num)))
                 ((j :num->term) (x :num)))))))
            ((((=) :form->form->bool)
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((!! :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (z :num)))
                      (i :num->term))) (a1 :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (a1 :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                     ((((IN) :num->(num->bool)->bool) (a0 :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      (i :num->term))) (a1 :form))))) (a0 :num))))
             (((LET :(num->form)->num->form)
               (\(z :num).
                ((LET_END :form->form)
                 (((!! :num->form->form) (z :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (z :num)))
                     (j :num->term))) (a1 :form))))))
              ((((COND :bool->num->num->num)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool) (a1 :form))))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                    ((((IN) :num->(num->bool)->bool) (a0 :num))
                     ((FVT :term->num->bool) ((j :num->term) (y :num))))))))
                ((VARIANT :(num->bool)->num)
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     (j :num->term))) (a1 :form))))) (a0 :num)))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),3;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool) (p :form))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((formsubst :(num->term)->form->form) (i :num->term))
                (p :form)))
              (((formsubst :(num->term)->form->form) (j :num->term))
               (p :form)))))))))
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :((num->term)->bool)->bool)
          (\(j :num->term).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(x' :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x' :num))
                    ((FV :form->num->bool) (p :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (x' :num)) (x :num)))))
                ((((=) :term->term->bool) ((i :num->term) (x' :num)))
                 ((j :num->term) (x' :num)))))))
            ((((=) :form->form->bool)
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((?? :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (z :num)))
                      (i :num->term))) (p :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (p :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (x :num)))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (x :num)))
                      (i :num->term))) (p :form))))) (x :num))))
             (((LET :(num->form)->num->form)
               (\(z :num).
                ((LET_END :form->form)
                 (((?? :num->form->form) (z :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (z :num)))
                     (j :num->term))) (p :form))))))
              ((((COND :bool->num->num->num)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool) (p :form))))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool) (y :num)) (x :num)))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((j :num->term) (y :num))))))))
                ((VARIANT :(num->bool)->num)
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (x :num)))
                     (j :num->term))) (p :form))))) (x :num)))))))))))))) [5]
  proof
    let p be form;
    let x be num;
  qed from thenl_
  (then_
     (then_
        (thenl_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_ DISCH_TAC
                             (MAP_EVERY X_GEN_TAC
                                [parse_term "i:num->term";
                                parse_term "j:num->term"])) DISCH_TAC)
                       (REWRITE_TAC [LET_DEF; LET_END_DEF; form_INJ]))
                    (MATCH_MP_TAC
                       (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))))
                 (SIMP_TAC [])) CONJ_TAC)
           [ALL_TAC;
           then_
             (then_
                (then_ (DISCH_THEN (K ALL_TAC)) (FIRST_ASSUM MATCH_MP_TAC))
                (REWRITE_TAC [valmod])) (ASM_SIMP_TAC [])]) AP_THM_TAC)
     BINOP_TAC)
  [ASM_MESON_TAC [];
  then_
    (then_ (then_ (then_ AP_TERM_TAC AP_TERM_TAC) (FIRST_ASSUM MATCH_MP_TAC))
       (REWRITE_TAC [valmod])) (ASM_MESON_TAC [])];
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool) (a1 :form))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((formsubst :(num->term)->form->form) (i :num->term))
                (a1 :form)))
              (((formsubst :(num->term)->form->form) (j :num->term))
               (a1 :form)))))))))
       (((!) :((num->term)->bool)->bool)
        (\(i :num->term).
         (((!) :((num->term)->bool)->bool)
          (\(j :num->term).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(x :num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                ((((=) :term->term->bool) ((i :num->term) (x :num)))
                 ((j :num->term) (x :num)))))))
            ((((=) :form->form->bool)
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((?? :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (z :num)))
                      (i :num->term))) (a1 :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (a1 :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                     ((((IN) :num->(num->bool)->bool) (a0 :num))
                      ((FVT :term->num->bool)
                       ((i :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      (i :num->term))) (a1 :form))))) (a0 :num))))
             (((LET :(num->form)->num->form)
               (\(z :num).
                ((LET_END :form->form)
                 (((?? :num->form->form) (z :num))
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (z :num)))
                     (j :num->term))) (a1 :form))))))
              ((((COND :bool->num->num->num)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool) (a1 :form))))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                    ((((IN) :num->(num->bool)->bool) (a0 :num))
                     ((FVT :term->num->bool) ((j :num->term) (y :num))))))))
                ((VARIANT :(num->bool)->num)
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (a0 :num)) ((V :num->term) (a0 :num)))
                     (j :num->term))) (a1 :form))))) (a0 :num)))))))))))))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),5;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  (a1 :form)))
                (((formsubst :(num->term)->form->form) (j :num->term))
                 (a1 :form)))))))))
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->term)->bool)->bool)
            (\(j :num->term).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                  ((((=) :term->term->bool) ((i :num->term) (x :num)))
                   ((j :num->term) (x :num)))))))
              ((((=) :form->form->bool)
                (((LET :(num->form)->num->form)
                  (\(z :num).
                   ((LET_END :form->form)
                    (((!! :num->form->form) (z :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (z :num)))
                        (i :num->term))) (a1 :form))))))
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form))))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                       ((((IN) :num->(num->bool)->bool) (a0 :num))
                        ((FVT :term->num->bool)
                         ((i :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        (i :num->term))) (a1 :form))))) (a0 :num))))
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((!! :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (j :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((FV :form->num->bool) (a1 :form))))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((j :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (j :num->term))) (a1 :form))))) (a0 :num)))))))))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->term)->bool)->bool)
            (\(j :num->term).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form))))
                  ((((=) :term->term->bool) ((i :num->term) (x :num)))
                   ((j :num->term) (x :num)))))))
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form) (i :num->term))
                 (a1 :form)))
               (((formsubst :(num->term)->form->form) (j :num->term))
                (a1 :form)))))))))
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((?? :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (i :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((FV :form->num->bool) (a1 :form))))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (i :num->term))) (a1 :form))))) (a0 :num))))
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((?? :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (z :num)))
                      (j :num->term))) (a1 :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (a1 :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                     ((((IN) :num->(num->bool)->bool) (a0 :num))
                      ((FVT :term->num->bool)
                       ((j :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      (j :num->term))) (a1 :form))))) (a0 :num))))))))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,6;
  ((((/\) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(term->bool)->bool)
                   (\(a0 :term).
                    (((!) :(term->bool)->bool)
                     (\(a1 :term).
                      (((!) :((num->term)->bool)->bool)
                       (\(i :num->term).
                        (((!) :((num->term)->bool)->bool)
                         (\(j :num->term).
                          ((((==>) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((==>) :bool->bool->bool)
                                ((((\/) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (a0 :term))))
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (a1 :term)))))
                               ((((=) :term->term->bool)
                                 ((i :num->term) (x :num)))
                                ((j :num->term) (x :num)))))))
                           ((((=) :form->form->bool)
                             ((((===) :term->term->form)
                               (((termsubst :(num->term)->term->term)
                                 (i :num->term)) (a0 :term)))
                              (((termsubst :(num->term)->term->term)
                                (i :num->term)) (a1 :term))))
                            ((((===) :term->term->form)
                              (((termsubst :(num->term)->term->term)
                                (j :num->term)) (a0 :term)))
                             (((termsubst :(num->term)->term->term)
                               (j :num->term)) (a1 :term))))))))))))))
                 (((!) :(term->bool)->bool)
                  (\(a0 :term).
                   (((!) :(term->bool)->bool)
                    (\(a1 :term).
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->term)->bool)->bool)
                        (\(j :num->term).
                         ((((==>) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((==>) :bool->bool->bool)
                               ((((\/) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (a0 :term))))
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (a1 :term)))))
                              ((((=) :term->term->bool)
                                ((i :num->term) (x :num)))
                               ((j :num->term) (x :num)))))))
                          ((((=) :form->form->bool)
                            ((((<<) :term->term->form)
                              (((termsubst :(num->term)->term->term)
                                (i :num->term)) (a0 :term)))
                             (((termsubst :(num->term)->term->term)
                               (i :num->term)) (a1 :term))))
                           ((((<<) :term->term->form)
                             (((termsubst :(num->term)->term->term)
                               (j :num->term)) (a0 :term)))
                            (((termsubst :(num->term)->term->term)
                              (j :num->term)) (a1 :term)))))))))))))))
               (((!) :(term->bool)->bool)
                (\(a0 :term).
                 (((!) :(term->bool)->bool)
                  (\(a1 :term).
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((\/) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FVT :term->num->bool) (a0 :term))))
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FVT :term->num->bool) (a1 :term)))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          ((((<<=) :term->term->form)
                            (((termsubst :(num->term)->term->term)
                              (i :num->term)) (a0 :term)))
                           (((termsubst :(num->term)->term->term)
                             (i :num->term)) (a1 :term))))
                         ((((<<=) :term->term->form)
                           (((termsubst :(num->term)->term->term)
                             (j :num->term)) (a0 :term)))
                          (((termsubst :(num->term)->term->term)
                            (j :num->term)) (a1 :term)))))))))))))))
             (((!) :(form->bool)->bool)
              (\(a :form).
               ((((==>) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       ((Not :form->form)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a :form))))
                      ((Not :form->form)
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a :form))))))))))))))
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a0 :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a1 :form))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form)))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       ((((&&) :form->form->form)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      ((((&&) :form->form->form)
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form))))))))))))))))
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a0 :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a1 :form))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     ((((||) :form->form->form)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form))))
                    ((((||) :form->form->form)
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a1 :form))))))))))))))))
       (((!) :(form->bool)->bool)
        (\(a0 :form).
         (((!) :(form->bool)->bool)
          (\(a1 :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a0 :form)))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a1 :form)))
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a1 :form))))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a0 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a1 :form)))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   ((((-->) :form->form->form)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a0 :form)))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a1 :form))))
                  ((((-->) :form->form->form)
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a0 :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a1 :form))))))))))))))))
     (((!) :(form->bool)->bool)
      (\(a0 :form).
       (((!) :(form->bool)->bool)
        (\(a1 :form).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a0 :form))))
                      ((((=) :term->term->bool)
                        ((i :num->term) (x :num)))
                       ((j :num->term) (x :num)))))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a0 :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a0 :form)))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a1 :form))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a1 :form)))
                  (((formsubst :(num->term)->form->form)
                    (j :num->term)) (a1 :form))))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a0 :form))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 ((((<->) :form->form->form)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) (a0 :form)))
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form))))
                ((((<->) :form->form->form)
                  (((formsubst :(num->term)->form->form)
                    (j :num->term)) (a0 :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a1 :form))))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(a0 :num).
       (((!) :(form->bool)->bool)
        (\(a1 :form).
         ((((==>) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->term)->bool)->bool)
              (\(j :num->term).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    ((((=) :term->term->bool)
                      ((i :num->term) (x :num)))
                     ((j :num->term) (x :num)))))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a1 :form)))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a1 :form))))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((LET :(num->form)->num->form)
                   (\(z :num).
                    ((LET_END :form->form)
                     (((!! :num->form->form) (z :num))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (z :num)))
                         (i :num->term))) (a1 :form))))))
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a1 :form))))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                        ((((IN) :num->(num->bool)->bool) (a0 :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         (i :num->term))) (a1 :form))))) (a0 :num))))
                (((LET :(num->form)->num->form)
                  (\(z :num).
                   ((LET_END :form->form)
                    (((!! :num->form->form) (z :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (z :num)))
                        (j :num->term))) (a1 :form))))))
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form))))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                       ((((IN) :num->(num->bool)->bool) (a0 :num))
                        ((FVT :term->num->bool)
                         ((j :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        (j :num->term))) (a1 :form))))) (a0 :num)))))))))))))))
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  (a1 :form)))
                (((formsubst :(num->term)->form->form) (j :num->term))
                 (a1 :form)))))))))
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->term)->bool)->bool)
            (\(j :num->term).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                  ((((=) :term->term->bool) ((i :num->term) (x :num)))
                   ((j :num->term) (x :num)))))))
              ((((=) :form->form->bool)
                (((LET :(num->form)->num->form)
                  (\(z :num).
                   ((LET_END :form->form)
                    (((?? :num->form->form) (z :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (z :num)))
                        (i :num->term))) (a1 :form))))))
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form))))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                       ((((IN) :num->(num->bool)->bool) (a0 :num))
                        ((FVT :term->num->bool)
                         ((i :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        (i :num->term))) (a1 :form))))) (a0 :num))))
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((?? :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (j :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((FV :form->num->bool) (a1 :form))))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((j :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (j :num->term))) (a1 :form))))) (a0 :num)))))))))))))))) [8]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,7;
  ((((/\) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :(term->bool)->bool)
                     (\(a0 :term).
                      (((!) :(term->bool)->bool)
                       (\(a1 :term).
                        (((!) :((num->term)->bool)->bool)
                         (\(i :num->term).
                          (((!) :((num->term)->bool)->bool)
                           (\(j :num->term).
                            ((((==>) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(x :num).
                                ((((==>) :bool->bool->bool)
                                  ((((\/) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (x :num))
                                     ((FVT :term->num->bool)
                                      (a0 :term))))
                                   ((((IN) :num->(num->bool)->bool)
                                     (x :num))
                                    ((FVT :term->num->bool) (a1 :term)))))
                                 ((((=) :term->term->bool)
                                   ((i :num->term) (x :num)))
                                  ((j :num->term) (x :num)))))))
                             ((((=) :form->form->bool)
                               ((((===) :term->term->form)
                                 (((termsubst :(num->term)->term->term)
                                   (i :num->term)) (a0 :term)))
                                (((termsubst :(num->term)->term->term)
                                  (i :num->term)) (a1 :term))))
                              ((((===) :term->term->form)
                                (((termsubst :(num->term)->term->term)
                                  (j :num->term)) (a0 :term)))
                               (((termsubst :(num->term)->term->term)
                                 (j :num->term)) (a1 :term))))))))))))))
                   (((!) :(term->bool)->bool)
                    (\(a0 :term).
                     (((!) :(term->bool)->bool)
                      (\(a1 :term).
                       (((!) :((num->term)->bool)->bool)
                        (\(i :num->term).
                         (((!) :((num->term)->bool)->bool)
                          (\(j :num->term).
                           ((((==>) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(x :num).
                               ((((==>) :bool->bool->bool)
                                 ((((\/) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (x :num))
                                    ((FVT :term->num->bool) (a0 :term))))
                                  ((((IN) :num->(num->bool)->bool)
                                    (x :num))
                                   ((FVT :term->num->bool) (a1 :term)))))
                                ((((=) :term->term->bool)
                                  ((i :num->term) (x :num)))
                                 ((j :num->term) (x :num)))))))
                            ((((=) :form->form->bool)
                              ((((<<) :term->term->form)
                                (((termsubst :(num->term)->term->term)
                                  (i :num->term)) (a0 :term)))
                               (((termsubst :(num->term)->term->term)
                                 (i :num->term)) (a1 :term))))
                             ((((<<) :term->term->form)
                               (((termsubst :(num->term)->term->term)
                                 (j :num->term)) (a0 :term)))
                              (((termsubst :(num->term)->term->term)
                                (j :num->term)) (a1 :term)))))))))))))))
                 (((!) :(term->bool)->bool)
                  (\(a0 :term).
                   (((!) :(term->bool)->bool)
                    (\(a1 :term).
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->term)->bool)->bool)
                        (\(j :num->term).
                         ((((==>) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((==>) :bool->bool->bool)
                               ((((\/) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((FVT :term->num->bool) (a0 :term))))
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((FVT :term->num->bool) (a1 :term)))))
                              ((((=) :term->term->bool)
                                ((i :num->term) (x :num)))
                               ((j :num->term) (x :num)))))))
                          ((((=) :form->form->bool)
                            ((((<<=) :term->term->form)
                              (((termsubst :(num->term)->term->term)
                                (i :num->term)) (a0 :term)))
                             (((termsubst :(num->term)->term->term)
                               (i :num->term)) (a1 :term))))
                           ((((<<=) :term->term->form)
                             (((termsubst :(num->term)->term->term)
                               (j :num->term)) (a0 :term)))
                            (((termsubst :(num->term)->term->term)
                              (j :num->term)) (a1 :term)))))))))))))))
               (((!) :(form->bool)->bool)
                (\(a :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         ((Not :form->form)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a :form))))
                        ((Not :form->form)
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a :form))))))))))))))
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->term)->bool)->bool)
                        (\(j :num->term).
                         ((((==>) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((==>) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FV :form->num->bool) (a0 :form))))
                              ((((=) :term->term->bool)
                                ((i :num->term) (x :num)))
                               ((j :num->term) (x :num)))))))
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form)))
                           (((formsubst :(num->term)->form->form)
                             (j :num->term)) (a0 :form)))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((=) :term->term->bool)
                               ((i :num->term) (x :num)))
                              ((j :num->term) (x :num)))))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))
                          (((formsubst :(num->term)->form->form)
                            (j :num->term)) (a1 :form))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((\/) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a0 :form))))
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form)))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         ((((&&) :form->form->form)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form)))
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form))))
                        ((((&&) :form->form->form)
                          (((formsubst :(num->term)->form->form)
                            (j :num->term)) (a0 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a1 :form))))))))))))))))
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a0 :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a1 :form))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form)))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       ((((||) :form->form->form)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      ((((||) :form->form->form)
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form))))))))))))))))
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a0 :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a1 :form))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     ((((-->) :form->form->form)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form))))
                    ((((-->) :form->form->form)
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a1 :form))))))))))))))))
       (((!) :(form->bool)->bool)
        (\(a0 :form).
         (((!) :(form->bool)->bool)
          (\(a1 :form).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a0 :form)))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a1 :form)))
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a1 :form))))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((\/) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a0 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a1 :form)))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   ((((<->) :form->form->form)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a0 :form)))
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a1 :form))))
                  ((((<->) :form->form->form)
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a0 :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a1 :form))))))))))))))))
     (((!) :(num->bool)->bool)
      (\(a0 :num).
       (((!) :(form->bool)->bool)
        (\(a1 :form).
         ((((==>) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->term)->bool)->bool)
              (\(j :num->term).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    ((((=) :term->term->bool)
                      ((i :num->term) (x :num)))
                     ((j :num->term) (x :num)))))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a1 :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a1 :form)))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a1 :form))))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((LET :(num->form)->num->form)
                   (\(z :num).
                    ((LET_END :form->form)
                     (((!! :num->form->form) (z :num))
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (z :num)))
                         (i :num->term))) (a1 :form))))))
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (y :num))
                            ((FV :form->num->bool) (a1 :form))))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                        ((((IN) :num->(num->bool)->bool) (a0 :num))
                         ((FVT :term->num->bool)
                          ((i :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (a0 :num)) ((V :num->term) (a0 :num)))
                         (i :num->term))) (a1 :form))))) (a0 :num))))
                (((LET :(num->form)->num->form)
                  (\(z :num).
                   ((LET_END :form->form)
                    (((!! :num->form->form) (z :num))
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (z :num)))
                        (j :num->term))) (a1 :form))))))
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((FV :form->num->bool) (a1 :form))))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                       ((((IN) :num->(num->bool)->bool) (a0 :num))
                        ((FVT :term->num->bool)
                         ((j :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (a0 :num)) ((V :num->term) (a0 :num)))
                        (j :num->term))) (a1 :form))))) (a0 :num))))))))))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->term)->bool)->bool)
            (\(j :num->term).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool) (a1 :form))))
                  ((((=) :term->term->bool) ((i :num->term) (x :num)))
                   ((j :num->term) (x :num)))))))
              ((((=) :form->form->bool)
                (((formsubst :(num->term)->form->form) (i :num->term))
                 (a1 :form)))
               (((formsubst :(num->term)->form->form) (j :num->term))
                (a1 :form)))))))))
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a1 :form))))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (x :num)) (a0 :num)))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               (((LET :(num->form)->num->form)
                 (\(z :num).
                  ((LET_END :form->form)
                   (((?? :num->form->form) (z :num))
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (z :num)))
                       (i :num->term))) (a1 :form))))))
                ((((COND :bool->num->num->num)
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((FV :form->num->bool) (a1 :form))))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                      ((((IN) :num->(num->bool)->bool) (a0 :num))
                       ((FVT :term->num->bool)
                        ((i :num->term) (y :num))))))))
                  ((VARIANT :(num->bool)->num)
                   ((FV :form->num->bool)
                    (((formsubst :(num->term)->form->form)
                      (((((|->) :num->term->(num->term)->num->term)
                         (a0 :num)) ((V :num->term) (a0 :num)))
                       (i :num->term))) (a1 :form))))) (a0 :num))))
              (((LET :(num->form)->num->form)
                (\(z :num).
                 ((LET_END :form->form)
                  (((?? :num->form->form) (z :num))
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (z :num)))
                      (j :num->term))) (a1 :form))))))
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (a1 :form))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                     ((((IN) :num->(num->bool)->bool) (a0 :num))
                      ((FVT :term->num->bool)
                       ((j :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (a0 :num)) ((V :num->term) (a0 :num)))
                      (j :num->term))) (a1 :form))))) (a0 :num))))))))))))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [GSYM CONJ_ASSOC]),8;
  ((((/\) :bool->bool->bool)
    (((!) :(term->bool)->bool)
     (\(a0 :term).
      (((!) :(term->bool)->bool)
       (\(a1 :term).
        (((!) :((num->term)->bool)->bool)
         (\(i :num->term).
          (((!) :((num->term)->bool)->bool)
           (\(j :num->term).
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  ((((\/) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (a0 :term))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) (a1 :term)))))
                 ((((=) :term->term->bool) ((i :num->term) (x :num)))
                  ((j :num->term) (x :num)))))))
             ((((=) :form->form->bool)
               ((((===) :term->term->form)
                 (((termsubst :(num->term)->term->term) (i :num->term))
                  (a0 :term)))
                (((termsubst :(num->term)->term->term) (i :num->term))
                 (a1 :term))))
              ((((===) :term->term->form)
                (((termsubst :(num->term)->term->term) (j :num->term))
                 (a0 :term)))
               (((termsubst :(num->term)->term->term) (j :num->term))
                (a1 :term))))))))))))))
   ((((/\) :bool->bool->bool)
     (((!) :(term->bool)->bool)
      (\(a0 :term).
       (((!) :(term->bool)->bool)
        (\(a1 :term).
         (((!) :((num->term)->bool)->bool)
          (\(i :num->term).
           (((!) :((num->term)->bool)->bool)
            (\(j :num->term).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((\/) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (a0 :term))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) (a1 :term)))))
                  ((((=) :term->term->bool) ((i :num->term) (x :num)))
                   ((j :num->term) (x :num)))))))
              ((((=) :form->form->bool)
                ((((<<) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    (i :num->term)) (a0 :term)))
                 (((termsubst :(num->term)->term->term) (i :num->term))
                  (a1 :term))))
               ((((<<) :term->term->form)
                 (((termsubst :(num->term)->term->term) (j :num->term))
                  (a0 :term)))
                (((termsubst :(num->term)->term->term) (j :num->term))
                 (a1 :term))))))))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FVT :term->num->bool) (a0 :term))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool) (a1 :term)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 ((((<<=) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     (i :num->term)) (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    (i :num->term)) (a1 :term))))
                ((((<<=) :term->term->form)
                  (((termsubst :(num->term)->term->term)
                    (j :num->term)) (a0 :term)))
                 (((termsubst :(num->term)->term->term) (j :num->term))
                  (a1 :term))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(form->bool)->bool)
        (\(a :form).
         ((((==>) :bool->bool->bool)
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->term)->bool)->bool)
              (\(j :num->term).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a :form))))
                    ((((=) :term->term->bool)
                      ((i :num->term) (x :num)))
                     ((j :num->term) (x :num)))))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a :form)))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a :form)))))))))
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool) (a :form))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 ((Not :form->form)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a :form))))
                ((Not :form->form)
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  (a :form)))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(a0 :form).
          (((!) :(form->bool)->bool)
           (\(a1 :form).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a0 :form)))))))))
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a1 :form))))))))))
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((\/) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form)))))
                      ((((=) :term->term->bool)
                        ((i :num->term) (x :num)))
                       ((j :num->term) (x :num)))))))
                  ((((=) :form->form->bool)
                    ((((&&) :form->form->form)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (i :num->term)) (a1 :form))))
                   ((((&&) :form->form->form)
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a0 :form)))
                    (((formsubst :(num->term)->form->form)
                      (j :num->term)) (a1 :form)))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a0 :form).
           (((!) :(form->bool)->bool)
            (\(a1 :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a0 :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a1 :form))))))))))
              (((!) :((num->term)->bool)->bool)
               (\(i :num->term).
                (((!) :((num->term)->bool)->bool)
                 (\(j :num->term).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((\/) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a0 :form))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a1 :form)))))
                       ((((=) :term->term->bool)
                         ((i :num->term) (x :num)))
                        ((j :num->term) (x :num)))))))
                   ((((=) :form->form->bool)
                     ((((||) :form->form->form)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form))))
                    ((((||) :form->form->form)
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a0 :form)))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term)) (a1 :form)))))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a0 :form)))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form))))))))))
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((\/) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a0 :form))))
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool) (a1 :form)))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      ((((-->) :form->form->form)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form))))
                     ((((-->) :form->form->form)
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a0 :form)))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term)) (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a0 :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a1 :form))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((\/) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form)))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       ((((<->) :form->form->form)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      ((((<->) :form->form->form)
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a0 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(a0 :num).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a1 :form)))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool) (x :num))
                              (a0 :num)))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((LET :(num->form)->num->form)
                          (\(z :num).
                           ((LET_END :form->form)
                            (((!! :num->form->form) (z :num))
                             (((formsubst :(num->term)->form->form)
                               (((((|->) :num->term->(num->term)->num->term)
                                  (a0 :num)) ((V :num->term) (z :num)))
                                (i :num->term))) (a1 :form))))))
                         ((((COND :bool->num->num->num)
                            (((?) :(num->bool)->bool)
                             (\(y :num).
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (y :num))
                                   ((FV :form->num->bool) (a1 :form))))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool) (y :num))
                                   (a0 :num)))))
                               ((((IN) :num->(num->bool)->bool)
                                 (a0 :num))
                                ((FVT :term->num->bool)
                                 ((i :num->term) (y :num))))))))
                           ((VARIANT :(num->bool)->num)
                            ((FV :form->num->bool)
                             (((formsubst :(num->term)->form->form)
                               (((((|->) :num->term->(num->term)->num->term)
                                  (a0 :num))
                                 ((V :num->term) (a0 :num)))
                                (i :num->term))) (a1 :form)))))
                          (a0 :num))))
                       (((LET :(num->form)->num->form)
                         (\(z :num).
                          ((LET_END :form->form)
                           (((!! :num->form->form) (z :num))
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (z :num)))
                               (j :num->term))) (a1 :form))))))
                        ((((COND :bool->num->num->num)
                           (((?) :(num->bool)->bool)
                            (\(y :num).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (y :num))
                                  ((FV :form->num->bool) (a1 :form))))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool) (y :num))
                                  (a0 :num)))))
                              ((((IN) :num->(num->bool)->bool)
                                (a0 :num))
                               ((FVT :term->num->bool)
                                ((j :num->term) (y :num))))))))
                          ((VARIANT :(num->bool)->num)
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (a0 :num)))
                               (j :num->term))) (a1 :form)))))
                         (a0 :num)))))))))))))))
           (((!) :(num->bool)->bool)
            (\(a0 :num).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form)))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool) (x :num))
                             (a0 :num)))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((LET :(num->form)->num->form)
                         (\(z :num).
                          ((LET_END :form->form)
                           (((?? :num->form->form) (z :num))
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (z :num)))
                               (i :num->term))) (a1 :form))))))
                        ((((COND :bool->num->num->num)
                           (((?) :(num->bool)->bool)
                            (\(y :num).
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (y :num))
                                  ((FV :form->num->bool) (a1 :form))))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool) (y :num))
                                  (a0 :num)))))
                              ((((IN) :num->(num->bool)->bool)
                                (a0 :num))
                               ((FVT :term->num->bool)
                                ((i :num->term) (y :num))))))))
                          ((VARIANT :(num->bool)->num)
                           ((FV :form->num->bool)
                            (((formsubst :(num->term)->form->form)
                              (((((|->) :num->term->(num->term)->num->term)
                                 (a0 :num)) ((V :num->term) (a0 :num)))
                               (i :num->term))) (a1 :form)))))
                         (a0 :num))))
                      (((LET :(num->form)->num->form)
                        (\(z :num).
                         ((LET_END :form->form)
                          (((?? :num->form->form) (z :num))
                           (((formsubst :(num->term)->form->form)
                             (((((|->) :num->term->(num->term)->num->term)
                                (a0 :num)) ((V :num->term) (z :num)))
                              (j :num->term))) (a1 :form))))))
                       ((((COND :bool->num->num->num)
                          (((?) :(num->bool)->bool)
                           (\(y :num).
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (y :num))
                                 ((FV :form->num->bool) (a1 :form))))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool) (y :num))
                                 (a0 :num)))))
                             ((((IN) :num->(num->bool)->bool)
                               (a0 :num))
                              ((FVT :term->num->bool)
                               ((j :num->term) (y :num))))))))
                         ((VARIANT :(num->bool)->num)
                          ((FV :form->num->bool)
                           (((formsubst :(num->term)->form->form)
                             (((((|->) :num->term->(num->term)->num->term)
                                (a0 :num)) ((V :num->term) (a0 :num)))
                              (j :num->term))) (a1 :form)))))
                        (a0 :num))))))))))))))))))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJ_ASSOC]),9;
  ((((/\) :bool->bool->bool)
    (((!) :((num->term)->bool)->bool)
     (\(i :num->term).
      (((!) :((num->term)->bool)->bool)
       (\(j :num->term).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool) (False :form))))
             ((((=) :term->term->bool) ((i :num->term) (x :num)))
              ((j :num->term) (x :num)))))))
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form) (i :num->term))
            (False :form)))
          (((formsubst :(num->term)->form->form) (j :num->term))
           (False :form)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->term)->bool)->bool)
      (\(i :num->term).
       (((!) :((num->term)->bool)->bool)
        (\(j :num->term).
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool) (True :form))))
              ((((=) :term->term->bool) ((i :num->term) (x :num)))
               ((j :num->term) (x :num)))))))
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form) (i :num->term))
             (True :form)))
           (((formsubst :(num->term)->form->form) (j :num->term))
            (True :form)))))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            (((!) :((num->term)->bool)->bool)
             (\(j :num->term).
              ((((==>) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool)
                      ((((===) :term->term->form) (a0 :term))
                       (a1 :term)))))
                   ((((=) :term->term->bool) ((i :num->term) (x :num)))
                    ((j :num->term) (x :num)))))))
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  ((((===) :term->term->form) (a0 :term)) (a1 :term))))
                (((formsubst :(num->term)->form->form) (j :num->term))
                 ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             (((!) :((num->term)->bool)->bool)
              (\(j :num->term).
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool)
                       ((((<<) :term->term->form) (a0 :term))
                        (a1 :term)))))
                    ((((=) :term->term->bool)
                      ((i :num->term) (x :num)))
                     ((j :num->term) (x :num)))))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term))
                   ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
                 (((formsubst :(num->term)->form->form) (j :num->term))
                  ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        ((((<<=) :term->term->form) (a0 :term))
                         (a1 :term)))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term))
                    ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
                  (((formsubst :(num->term)->form->form)
                    (j :num->term))
                   ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               (((!) :((num->term)->bool)->bool)
                (\(j :num->term).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a :form))))
                      ((((=) :term->term->bool)
                        ((i :num->term) (x :num)))
                       ((j :num->term) (x :num)))))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term)) (a :form)))
                   (((formsubst :(num->term)->form->form)
                     (j :num->term)) (a :form)))))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              (((!) :((num->term)->bool)->bool)
               (\(j :num->term).
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        ((Not :form->form) (a :form)))))
                     ((((=) :term->term->bool)
                       ((i :num->term) (x :num)))
                      ((j :num->term) (x :num)))))))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (i :num->term)) ((Not :form->form) (a :form))))
                  (((formsubst :(num->term)->form->form)
                    (j :num->term)) ((Not :form->form) (a :form)))))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a0 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a0 :form)))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool) (a1 :form))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form)))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term)) (a1 :form))))))))))
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 (((!) :((num->term)->bool)->bool)
                  (\(j :num->term).
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool)
                           ((((&&) :form->form->form) (a0 :form))
                            (a1 :form)))))
                        ((((=) :term->term->bool)
                          ((i :num->term) (x :num)))
                         ((j :num->term) (x :num)))))))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term))
                       ((((&&) :form->form->form) (a0 :form))
                        (a1 :form))))
                     (((formsubst :(num->term)->form->form)
                       (j :num->term))
                      ((((&&) :form->form->form) (a0 :form))
                       (a1 :form)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a0 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a0 :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool) (a1 :form))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form)))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term)) (a1 :form))))))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  (((!) :((num->term)->bool)->bool)
                   (\(j :num->term).
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (x :num))
                           ((FV :form->num->bool)
                            ((((||) :form->form->form) (a0 :form))
                             (a1 :form)))))
                         ((((=) :term->term->bool)
                           ((i :num->term) (x :num)))
                          ((j :num->term) (x :num)))))))
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term))
                        ((((||) :form->form->form) (a0 :form))
                         (a1 :form))))
                      (((formsubst :(num->term)->form->form)
                        (j :num->term))
                       ((((||) :form->form->form) (a0 :form))
                        (a1 :form)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a0 :form))))
                             ((((=) :term->term->bool)
                               ((i :num->term) (x :num)))
                              ((j :num->term) (x :num)))))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a0 :form)))
                          (((formsubst :(num->term)->form->form)
                            (j :num->term)) (a0 :form)))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a1 :form))))))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   (((!) :((num->term)->bool)->bool)
                    (\(j :num->term).
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (x :num))
                            ((FV :form->num->bool)
                             ((((-->) :form->form->form) (a0 :form))
                              (a1 :form)))))
                          ((((=) :term->term->bool)
                            ((i :num->term) (x :num)))
                           ((j :num->term) (x :num)))))))
                      ((((=) :form->form->bool)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term))
                         ((((-->) :form->form->form) (a0 :form))
                          (a1 :form))))
                       (((formsubst :(num->term)->form->form)
                         (j :num->term))
                        ((((-->) :form->form->form) (a0 :form))
                         (a1 :form)))))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       (((!) :((num->term)->bool)->bool)
                        (\(j :num->term).
                         ((((==>) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((==>) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (x :num))
                                ((FV :form->num->bool) (a0 :form))))
                              ((((=) :term->term->bool)
                                ((i :num->term) (x :num)))
                               ((j :num->term) (x :num)))))))
                          ((((=) :form->form->bool)
                            (((formsubst :(num->term)->form->form)
                              (i :num->term)) (a0 :form)))
                           (((formsubst :(num->term)->form->form)
                             (j :num->term)) (a0 :form)))))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((=) :term->term->bool)
                               ((i :num->term) (x :num)))
                              ((j :num->term) (x :num)))))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))
                          (((formsubst :(num->term)->form->form)
                            (j :num->term)) (a1 :form))))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              ((((<->) :form->form->form) (a0 :form))
                               (a1 :form)))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term))
                          ((((<->) :form->form->form) (a0 :form))
                           (a1 :form))))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term))
                         ((((<->) :form->form->form) (a0 :form))
                          (a1 :form)))))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      (((!) :((num->term)->bool)->bool)
                       (\(j :num->term).
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((==>) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (x :num))
                               ((FV :form->num->bool) (a1 :form))))
                             ((((=) :term->term->bool)
                               ((i :num->term) (x :num)))
                              ((j :num->term) (x :num)))))))
                         ((((=) :form->form->bool)
                           (((formsubst :(num->term)->form->form)
                             (i :num->term)) (a1 :form)))
                          (((formsubst :(num->term)->form->form)
                            (j :num->term)) (a1 :form)))))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool)
                               (((!! :num->form->form) (a0 :num))
                                (a1 :form)))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term))
                           (((!! :num->form->form) (a0 :num))
                            (a1 :form))))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term))
                          (((!! :num->form->form) (a0 :num))
                           (a1 :form)))))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     (((!) :((num->term)->bool)->bool)
                      (\(j :num->term).
                       ((((==>) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((FV :form->num->bool) (a1 :form))))
                            ((((=) :term->term->bool)
                              ((i :num->term) (x :num)))
                             ((j :num->term) (x :num)))))))
                        ((((=) :form->form->bool)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a1 :form)))
                         (((formsubst :(num->term)->form->form)
                           (j :num->term)) (a1 :form)))))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    (((!) :((num->term)->bool)->bool)
                     (\(j :num->term).
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((FV :form->num->bool)
                              (((?? :num->form->form) (a0 :num))
                               (a1 :form)))))
                           ((((=) :term->term->bool)
                             ((i :num->term) (x :num)))
                            ((j :num->term) (x :num)))))))
                       ((((=) :form->form->bool)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term))
                          (((?? :num->form->form) (a0 :num))
                           (a1 :form))))
                        (((formsubst :(num->term)->form->form)
                          (j :num->term))
                         (((?? :num->form->form) (a0 :num)) (a1 :form))))))))))))))))))))))))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; formsubst; IN_UNION; IN_DELETE]),10;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),11;
|miz}));;

let FORMSUBST_TRIV = Miz3_inline.prove
 (`!p. formsubst V p = p`,
  ("@binding:Arithmetic/fol.ml:488:4:FORMSUBST_TRIV:0", {miz|!(p:form).
    (formsubst:(num->term)->form->form) (V:num->term) (p:form) =
    (p:form) [1]
proof
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((=) :form->form->bool)
          (((formsubst :(num->term)->form->form) (V :num->term))
           (a1 :form))) (a1 :form)))
       ((((=) :form->form->bool)
         (((LET :(num->form)->num->form)
           (\(z :num).
            ((LET_END :form->form)
             (((!! :num->form->form) (z :num))
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term)
                   (a0 :num)) ((V :num->term) (z :num)))
                 (V :num->term))) (a1 :form))))))
          ((((COND :bool->num->num->num)
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FV :form->num->bool) (a1 :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                ((((=) :num->num->bool) (a0 :num)) (y :num))))))
            ((VARIANT :(num->bool)->num)
             ((FV :form->num->bool)
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term)
                   (a0 :num)) ((V :num->term) (a0 :num)))
                 (V :num->term))) (a1 :form))))) (a0 :num))))
        (((!! :num->form->form) (a0 :num)) (a1 :form)))))))) [2]
  proof
    let a0 be num;
    let a1 be form;
    assume (formsubst:(num->term)->form->form) (V:num->term) (a1:form) =
           (a1:form) [3];
    ((((==>) :bool->bool->bool)
      (((?) :(num->bool)->bool)
       (\(y :num).
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (y :num))
             ((FV :form->num->bool) (a1 :form))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (y :num)) (a0 :num)))))
         ((((=) :num->num->bool) (a0 :num)) (y :num))))))
     ((((=) :form->form->bool)
       (((LET :(num->form)->num->form)
         (\(z :num).
          ((LET_END :form->form)
           (((!! :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a0 :num))
                ((V :num->term) (z :num))) (V :num->term))) (a1 :form))))))
        ((VARIANT :(num->bool)->num)
         ((FV :form->num->bool)
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term) (a0 :num))
              ((V :num->term) (a0 :num))) (V :num->term))) (a1 :form))))))
      (((!! :num->form->form) (a0 :num)) (a1 :form)))) [4]
    proof
      assume ?(y:num).
                 ((y:num) IN (FV:form->num->bool) (a1:form) /\
                  ~((y:num) = (a0:num))) /\
                 (a0:num) = (y:num) [5];
      ((((=) :form->form->bool)
        (((!! :num->form->form)
          ((VARIANT :(num->bool)->num)
           ((FV :form->num->bool) (a1 :form))))
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (a0 :num))
             ((V :num->term)
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool) (a1 :form))))) (V :num->term)))
          (a1 :form)))) (((!! :num->form->form) (a0 :num)) (a1 :form))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; VALMOD_REPEAT]),3,5,6;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(num->bool)->bool)
        (\(y :num).
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (y :num))
              ((FV :form->num->bool) (a1 :form))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (y :num)) (a0 :num)))))
          ((((=) :num->num->bool) (a0 :num)) (y :num)))))))
     ((((=) :form->form->bool)
       (((LET :(num->form)->num->form)
         (\(z :num).
          ((LET_END :form->form)
           (((!! :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a0 :num))
                ((V :num->term) (z :num))) (V :num->term))) (a1 :form))))))
        (a0 :num))) (((!! :num->form->form) (a0 :num)) (a1 :form)))) [7]
    proof
      assume ~(?(y:num).
                   ((y:num) IN (FV:form->num->bool) (a1:form) /\
                    ~((y:num) = (a0:num))) /\
                   (a0:num) = (y:num)) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; VALMOD_REPEAT]),3,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,7;
  (((!) :(num->bool)->bool)
   (\(a0 :num).
    (((!) :(form->bool)->bool)
     (\(a1 :form).
      ((((==>) :bool->bool->bool)
        ((((=) :form->form->bool)
          (((formsubst :(num->term)->form->form) (V :num->term))
           (a1 :form))) (a1 :form)))
       ((((=) :form->form->bool)
         (((LET :(num->form)->num->form)
           (\(z :num).
            ((LET_END :form->form)
             (((?? :num->form->form) (z :num))
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term)
                   (a0 :num)) ((V :num->term) (z :num)))
                 (V :num->term))) (a1 :form))))))
          ((((COND :bool->num->num->num)
             (((?) :(num->bool)->bool)
              (\(y :num).
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FV :form->num->bool) (a1 :form))))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                ((((=) :num->num->bool) (a0 :num)) (y :num))))))
            ((VARIANT :(num->bool)->num)
             ((FV :form->num->bool)
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term)
                   (a0 :num)) ((V :num->term) (a0 :num)))
                 (V :num->term))) (a1 :form))))) (a0 :num))))
        (((?? :num->form->form) (a0 :num)) (a1 :form)))))))) [9]
  proof
    let a0 be num;
    let a1 be form;
    assume (formsubst:(num->term)->form->form) (V:num->term) (a1:form) =
           (a1:form) [10];
    ((((==>) :bool->bool->bool)
      (((?) :(num->bool)->bool)
       (\(y :num).
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (y :num))
             ((FV :form->num->bool) (a1 :form))))
           (((~) :bool->bool)
            ((((=) :num->num->bool) (y :num)) (a0 :num)))))
         ((((=) :num->num->bool) (a0 :num)) (y :num))))))
     ((((=) :form->form->bool)
       (((LET :(num->form)->num->form)
         (\(z :num).
          ((LET_END :form->form)
           (((?? :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a0 :num))
                ((V :num->term) (z :num))) (V :num->term))) (a1 :form))))))
        ((VARIANT :(num->bool)->num)
         ((FV :form->num->bool)
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term) (a0 :num))
              ((V :num->term) (a0 :num))) (V :num->term))) (a1 :form))))))
      (((?? :num->form->form) (a0 :num)) (a1 :form)))) [11]
    proof
      assume ?(y:num).
                 ((y:num) IN (FV:form->num->bool) (a1:form) /\
                  ~((y:num) = (a0:num))) /\
                 (a0:num) = (y:num) [12];
      ((((=) :form->form->bool)
        (((?? :num->form->form)
          ((VARIANT :(num->bool)->num)
           ((FV :form->num->bool) (a1 :form))))
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (a0 :num))
             ((V :num->term)
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool) (a1 :form))))) (V :num->term)))
          (a1 :form)))) (((?? :num->form->form) (a0 :num)) (a1 :form))) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; VALMOD_REPEAT]),10,12,13;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(num->bool)->bool)
        (\(y :num).
         ((((/\) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (y :num))
              ((FV :form->num->bool) (a1 :form))))
            (((~) :bool->bool)
             ((((=) :num->num->bool) (y :num)) (a0 :num)))))
          ((((=) :num->num->bool) (a0 :num)) (y :num)))))))
     ((((=) :form->form->bool)
       (((LET :(num->form)->num->form)
         (\(z :num).
          ((LET_END :form->form)
           (((?? :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (a0 :num))
                ((V :num->term) (z :num))) (V :num->term))) (a1 :form))))))
        (a0 :num))) (((?? :num->form->form) (a0 :num)) (a1 :form)))) [14]
    proof
      assume ~(?(y:num).
                   ((y:num) IN (FV:form->num->bool) (a1:form) /\
                    ~((y:num) = (a0:num))) /\
                   (a0:num) = (y:num)) [15];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [LET_DEF; LET_END_DEF; VALMOD_REPEAT]),10,15;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),10,11,14;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form) (V :num->term))
             (a1 :form))) (a1 :form)))
         ((((=) :form->form->bool)
           (((LET :(num->form)->num->form)
             (\(z :num).
              ((LET_END :form->form)
               (((!! :num->form->form) (z :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (z :num)))
                   (V :num->term))) (a1 :form))))))
            ((((COND :bool->num->num->num)
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((FV :form->num->bool) (a1 :form))))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                  ((((=) :num->num->bool) (a0 :num)) (y :num))))))
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (a0 :num)))
                   (V :num->term))) (a1 :form))))) (a0 :num))))
          (((!! :num->form->form) (a0 :num)) (a1 :form)))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form) (V :num->term))
            (a1 :form))) (a1 :form)))
        ((((=) :form->form->bool)
          (((LET :(num->form)->num->form)
            (\(z :num).
             ((LET_END :form->form)
              (((?? :num->form->form) (z :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (z :num)))
                  (V :num->term))) (a1 :form))))))
           ((((COND :bool->num->num->num)
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((FV :form->num->bool) (a1 :form))))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (y :num)) (a0 :num)))))
                 ((((=) :num->num->bool) (a0 :num)) (y :num))))))
             ((VARIANT :(num->bool)->num)
              ((FV :form->num->bool)
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (a0 :num)))
                  (V :num->term))) (a1 :form))))) (a0 :num))))
         (((?? :num->form->form) (a0 :num)) (a1 :form))))))))) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(a0 :num).
      (((!) :(form->bool)->bool)
       (\(a1 :form).
        ((((==>) :bool->bool->bool)
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form) (V :num->term))
             (a1 :form))) (a1 :form)))
         ((((=) :form->form->bool)
           (((LET :(num->form)->num->form)
             (\(z :num).
              ((LET_END :form->form)
               (((!! :num->form->form) (z :num))
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (z :num)))
                   (V :num->term))) (a1 :form))))))
            ((((COND :bool->num->num->num)
               (((?) :(num->bool)->bool)
                (\(y :num).
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (y :num))
                    ((FV :form->num->bool)
                     (((!! :num->form->form) (a0 :num)) (a1 :form)))))
                  ((((IN) :num->(num->bool)->bool) (a0 :num))
                   ((FVT :term->num->bool) ((V :num->term) (y :num))))))))
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (a0 :num)) ((V :num->term) (a0 :num)))
                   (V :num->term))) (a1 :form))))) (a0 :num))))
          (((!! :num->form->form) (a0 :num)) (a1 :form)))))))))
   (((!) :(num->bool)->bool)
    (\(a0 :num).
     (((!) :(form->bool)->bool)
      (\(a1 :form).
       ((((==>) :bool->bool->bool)
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form) (V :num->term))
            (a1 :form))) (a1 :form)))
        ((((=) :form->form->bool)
          (((LET :(num->form)->num->form)
            (\(z :num).
             ((LET_END :form->form)
              (((?? :num->form->form) (z :num))
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (z :num)))
                  (V :num->term))) (a1 :form))))))
           ((((COND :bool->num->num->num)
              (((?) :(num->bool)->bool)
               (\(y :num).
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (y :num))
                   ((FV :form->num->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))))
                 ((((IN) :num->(num->bool)->bool) (a0 :num))
                  ((FVT :term->num->bool) ((V :num->term) (y :num))))))))
             ((VARIANT :(num->bool)->num)
              ((FV :form->num->bool)
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (a0 :num)) ((V :num->term) (a0 :num)))
                  (V :num->term))) (a1 :form))))) (a0 :num))))
         (((?? :num->form->form) (a0 :num)) (a1 :form))))))))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FVT; IN_SING; FV; IN_DELETE]),16;
  ((((/\) :bool->bool->bool)
    ((((=) :form->form->bool)
      (((formsubst :(num->term)->form->form) (V :num->term))
       (False :form))) (False :form)))
   ((((/\) :bool->bool->bool)
     ((((=) :form->form->bool)
       (((formsubst :(num->term)->form->form) (V :num->term))
        (True :form))) (True :form)))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((((=) :form->form->bool)
            (((formsubst :(num->term)->form->form) (V :num->term))
             ((((===) :term->term->form) (a0 :term)) (a1 :term))))
           ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form) (V :num->term))
              ((((<<) :term->term->form) (a0 :term)) (a1 :term))))
            ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((=) :form->form->bool)
              (((formsubst :(num->term)->form->form) (V :num->term))
               ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))
             ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((((=) :form->form->bool)
               (((formsubst :(num->term)->form->form) (V :num->term))
                (a :form))) (a :form)))
            ((((=) :form->form->bool)
              (((formsubst :(num->term)->form->form) (V :num->term))
               ((Not :form->form) (a :form))))
             ((Not :form->form) (a :form)))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (V :num->term)) (a0 :form))) (a0 :form)))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (V :num->term)) (a1 :form))) (a1 :form))))
               ((((=) :form->form->bool)
                 (((formsubst :(num->term)->form->form) (V :num->term))
                  ((((&&) :form->form->form) (a0 :form)) (a1 :form))))
                ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (V :num->term)) (a0 :form))) (a0 :form)))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (V :num->term)) (a1 :form))) (a1 :form))))
                ((((=) :form->form->bool)
                  (((formsubst :(num->term)->form->form)
                    (V :num->term))
                   ((((||) :form->form->form) (a0 :form)) (a1 :form))))
                 ((((||) :form->form->form) (a0 :form)) (a1 :form)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (V :num->term)) (a0 :form))) (a0 :form)))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (V :num->term)) (a1 :form))) (a1 :form))))
                 ((((=) :form->form->bool)
                   (((formsubst :(num->term)->form->form)
                     (V :num->term))
                    ((((-->) :form->form->form) (a0 :form)) (a1 :form))))
                  ((((-->) :form->form->form) (a0 :form)) (a1 :form)))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :form->form->bool)
                       (((formsubst :(num->term)->form->form)
                         (V :num->term)) (a0 :form))) (a0 :form)))
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (V :num->term)) (a1 :form))) (a1 :form))))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (V :num->term))
                     ((((<->) :form->form->form) (a0 :form))
                      (a1 :form))))
                   ((((<->) :form->form->form) (a0 :form)) (a1 :form)))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((((=) :form->form->bool)
                      (((formsubst :(num->term)->form->form)
                        (V :num->term)) (a1 :form))) (a1 :form)))
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (V :num->term))
                      (((!! :num->form->form) (a0 :num)) (a1 :form))))
                    (((!! :num->form->form) (a0 :num)) (a1 :form)))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((=) :form->form->bool)
                     (((formsubst :(num->term)->form->form)
                       (V :num->term)) (a1 :form))) (a1 :form)))
                  ((((=) :form->form->bool)
                    (((formsubst :(num->term)->form->form)
                      (V :num->term))
                     (((?? :num->form->form) (a0 :num)) (a1 :form))))
                   (((?? :num->form->form) (a0 :num)) (a1 :form))))))))))))))))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [formsubst; TERMSUBST_TRIV]),17;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),18;
|miz}));;

let FORMSUBST_TRIVIAL = Miz3_inline.prove
 (`!v p. (!x. x IN FV(p) ==> v x = V x) ==> formsubst v p = p`,
  ("@binding:Arithmetic/fol.ml:497:4:FORMSUBST_TRIVIAL:0", {miz|!(v:num->term) (p:form).
    (!(x:num).
         (x:num) IN (FV:form->num->bool) (p:form)
         ==> (v:num->term) (x:num) = (V:num->term) (x:num))
    ==> (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
        (p:form) [1] by MESON_TAC [FORMSUBST_EQ; FORMSUBST_TRIV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Predicate ensuring that a substitution will not cause variable renaming.  *)
(* ------------------------------------------------------------------------- *)

let safe_for = new_definition
 `safe_for x v <=> !y. x IN FVT(v y) ==> y = x`;;

let SAFE_FOR_V = Miz3_inline.prove
 (`!x. safe_for x V`,
  ("@binding:Arithmetic/fol.ml:508:4:SAFE_FOR_V:0", {miz|!(x:num). (safe_for:num->(num->term)->bool) (x:num) (V:num->term) [1] by SIMP_TAC [safe_for; FVT; IN_SING];
|miz}));;

let SAFE_FOR_VALMOD = Miz3_inline.prove
 (`!v x y t. safe_for x v /\ (x IN FVT t ==> y = x)
             ==> safe_for x ((y |-> t) v)`,
  ("@binding:Arithmetic/fol.ml:512:4:SAFE_FOR_VALMOD:0", {miz|(((!) :((num->term)->bool)->bool)
 (\(v :num->term).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(y :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((safe_for :num->(num->term)->bool) (x :num))
             (v :num->term)))
           ((((==>) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FVT :term->num->bool) (t :term))))
            ((((=) :num->num->bool) (y :num)) (x :num)))))
         (((safe_for :num->(num->term)->bool) (x :num))
          (((((|->) :num->term->(num->term)->num->term) (y :num))
            (t :term)) (v :num->term)))))))))))) [1]
proof
  !(v:num->term) (x:num) (y:num) (t:term).
      (!(y:num).
           (x:num) IN (FVT:term->num->bool) ((v:num->term) (y:num))
           ==> (y:num) = (x:num)) /\
      ((x:num) IN (FVT:term->num->bool) (t:term) ==> (y:num) = (x:num))
      ==> (!(y':num).
               (x:num) IN
               (FVT:term->num->bool)
               (if (y':num) = (y:num)
                then (t:term)
                else (v:num->term) (y':num))
               ==> (y':num) = (x:num)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [safe_for; VALMOD]),2;
|miz}));;

let SAFE_FOR_ASSIGN = Miz3_inline.prove
 (`!x y t. safe_for x (y |=> t) <=> x IN FVT t ==> y = x`,
  ("@binding:Arithmetic/fol.ml:517:4:SAFE_FOR_ASSIGN:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(num->bool)->bool)
   (\(y :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((=) :bool->bool->bool)
        (((safe_for :num->(num->term)->bool) (x :num))
         ((((|=>) :num->term->num->term) (y :num)) (t :term))))
       ((((==>) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) (t :term))))
        ((((=) :num->num->bool) (y :num)) (x :num)))))))))) [1]
proof
  !(x:num) (y:num) (t:term).
      (!(y':num).
           (x:num) IN
           (FVT:term->num->bool)
           (if (y':num) = (y:num)
            then (t:term)
            else (V:num->term) (y':num))
           ==> (y':num) = (x:num)) =
      ((x:num) IN (FVT:term->num->bool) (t:term) ==> (y:num) = (x:num)) [2]
    by MESON_TAC [FVT; IN_SING];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [safe_for; ASSIGN]),2;
|miz}));;

let FORMSUBST_SAFE_FOR = Miz3_inline.prove
 (`(!v x p. safe_for x v
            ==> formsubst v (!! x p) = !!x (formsubst ((x |-> V x) v) p)) /\
   (!v x p. safe_for x v
            ==> formsubst v (?? x p) = ??x (formsubst ((x |-> V x) v) p))`,
  ("@binding:Arithmetic/fol.ml:521:4:FORMSUBST_SAFE_FOR:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((num->term)->bool)->bool)
   (\(v :num->term).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((safe_for :num->(num->term)->bool) (x :num))
           (v :num->term)))
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form) (v :num->term))
            (((!! :num->form->form) (x :num)) (p :form))))
          (((!! :num->form->form) (x :num))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (x :num))) (v :num->term))) (p :form))))))))))))
 (((!) :((num->term)->bool)->bool)
  (\(v :num->term).
   (((!) :(num->bool)->bool)
    (\(x :num).
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         (((safe_for :num->(num->term)->bool) (x :num)) (v :num->term)))
        ((((=) :form->form->bool)
          (((formsubst :(num->term)->form->form) (v :num->term))
           (((?? :num->form->form) (x :num)) (p :form))))
         (((?? :num->form->form) (x :num))
          (((formsubst :(num->term)->form->form)
            (((((|->) :num->term->(num->term)->num->term) (x :num))
              ((V :num->term) (x :num))) (v :num->term))) (p :form)))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :((num->term)->bool)->bool)
     (\(v :num->term).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool) ((v :num->term) (y :num)))))
             ((((=) :num->num->bool) (y :num)) (x :num))))))
         ((((=) :form->form->bool)
           (((!! :num->form->form)
             ((((COND :bool->num->num->num)
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((DELETE) :(num->bool)->num->num->bool)
                       ((FV :form->num->bool) (p :form))) (x :num))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((v :num->term) (y :num))))))))
               ((VARIANT :(num->bool)->num)
                ((FV :form->num->bool)
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) ((V :num->term) (x :num)))
                    (v :num->term))) (p :form))))) (x :num)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term)
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((DELETE) :(num->bool)->num->num->bool)
                           ((FV :form->num->bool) (p :form))) (x :num))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FVT :term->num->bool)
                         ((v :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) ((V :num->term) (x :num)))
                        (v :num->term))) (p :form))))) (x :num))))
               (v :num->term))) (p :form))))
          (((!! :num->form->form) (x :num))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (x :num))) (v :num->term))) (p :form))))))))))) [2]
  proof
    let x be num;
    let v be num->term;
    let p be form;
    assume !(y:num).
               (x:num) IN (FVT:term->num->bool) ((v:num->term) (y:num))
               ==> (y:num) = (x:num) [3];
    ((((==>) :bool->bool->bool)
      (((?) :(num->bool)->bool)
       (\(y :num).
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((((DELETE) :(num->bool)->num->num->bool)
             ((FV :form->num->bool) (p :form))) (x :num))))
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) ((v :num->term) (y :num))))))))
     ((((=) :form->form->bool)
       (((!! :num->form->form)
         ((VARIANT :(num->bool)->num)
          ((FV :form->num->bool)
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (x :num))) (v :num->term))) (p :form)))))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term)
             ((VARIANT :(num->bool)->num)
              ((FV :form->num->bool)
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) ((V :num->term) (x :num)))
                  (v :num->term))) (p :form)))))) (v :num->term)))
         (p :form))))
      (((!! :num->form->form) (x :num))
       (((formsubst :(num->term)->form->form)
         (((((|->) :num->term->(num->term)->num->term) (x :num))
           ((V :num->term) (x :num))) (v :num->term))) (p :form))))) [4]
    proof
      assume ?(y:num).
                 (y:num) IN
                 (FV:form->num->bool) (p:form) DELETE (x:num) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((v:num->term) (y:num)) [5];
      ((((=) :form->form->bool)
        (((!! :num->form->form)
          ((VARIANT :(num->bool)->num)
           ((FV :form->num->bool)
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (x :num))) (v :num->term))) (p :form)))))
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (x :num))
             ((V :num->term)
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) ((V :num->term) (x :num)))
                   (v :num->term))) (p :form)))))) (v :num->term)))
          (p :form))))
       (((!! :num->form->form) (x :num))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term) (x :num))) (v :num->term))) (p :form)))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),3,5,6;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(num->bool)->bool)
        (\(y :num).
         ((((/\) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (y :num))
            ((((DELETE) :(num->bool)->num->num->bool)
              ((FV :form->num->bool) (p :form))) (x :num))))
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FVT :term->num->bool) ((v :num->term) (y :num)))))))))
     ((((=) :form->form->bool)
       (((!! :num->form->form) (x :num))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term) (x :num))) (v :num->term))) (p :form))))
      (((!! :num->form->form) (x :num))
       (((formsubst :(num->term)->form->form)
         (((((|->) :num->term->(num->term)->num->term) (x :num))
           ((V :num->term) (x :num))) (v :num->term))) (p :form))))) [7]
    proof
      assume ~(?(y:num).
                   (y:num) IN
                   (FV:form->num->bool) (p:form) DELETE (x:num) /\
                   (x:num) IN
                   (FVT:term->num->bool) ((v:num->term) (y:num))) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),3,8;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,7;
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :((num->term)->bool)->bool)
     (\(v :num->term).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(y :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool) ((v :num->term) (y :num)))))
             ((((=) :num->num->bool) (y :num)) (x :num))))))
         ((((=) :form->form->bool)
           (((?? :num->form->form)
             ((((COND :bool->num->num->num)
                (((?) :(num->bool)->bool)
                 (\(y :num).
                  ((((/\) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (y :num))
                     ((((DELETE) :(num->bool)->num->num->bool)
                       ((FV :form->num->bool) (p :form))) (x :num))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FVT :term->num->bool) ((v :num->term) (y :num))))))))
               ((VARIANT :(num->bool)->num)
                ((FV :form->num->bool)
                 (((formsubst :(num->term)->form->form)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) ((V :num->term) (x :num)))
                    (v :num->term))) (p :form))))) (x :num)))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term)
                 ((((COND :bool->num->num->num)
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((((DELETE) :(num->bool)->num->num->bool)
                           ((FV :form->num->bool) (p :form))) (x :num))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FVT :term->num->bool)
                         ((v :num->term) (y :num))))))))
                   ((VARIANT :(num->bool)->num)
                    ((FV :form->num->bool)
                     (((formsubst :(num->term)->form->form)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) ((V :num->term) (x :num)))
                        (v :num->term))) (p :form))))) (x :num))))
               (v :num->term))) (p :form))))
          (((?? :num->form->form) (x :num))
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (x :num))) (v :num->term))) (p :form))))))))))) [9]
  proof
    let x be num;
    let v be num->term;
    let p be form;
    assume !(y:num).
               (x:num) IN (FVT:term->num->bool) ((v:num->term) (y:num))
               ==> (y:num) = (x:num) [10];
    ((((==>) :bool->bool->bool)
      (((?) :(num->bool)->bool)
       (\(y :num).
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((((DELETE) :(num->bool)->num->num->bool)
             ((FV :form->num->bool) (p :form))) (x :num))))
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) ((v :num->term) (y :num))))))))
     ((((=) :form->form->bool)
       (((?? :num->form->form)
         ((VARIANT :(num->bool)->num)
          ((FV :form->num->bool)
           (((formsubst :(num->term)->form->form)
             (((((|->) :num->term->(num->term)->num->term) (x :num))
               ((V :num->term) (x :num))) (v :num->term))) (p :form)))))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term)
             ((VARIANT :(num->bool)->num)
              ((FV :form->num->bool)
               (((formsubst :(num->term)->form->form)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) ((V :num->term) (x :num)))
                  (v :num->term))) (p :form)))))) (v :num->term)))
         (p :form))))
      (((?? :num->form->form) (x :num))
       (((formsubst :(num->term)->form->form)
         (((((|->) :num->term->(num->term)->num->term) (x :num))
           ((V :num->term) (x :num))) (v :num->term))) (p :form))))) [11]
    proof
      assume ?(y:num).
                 (y:num) IN
                 (FV:form->num->bool) (p:form) DELETE (x:num) /\
                 (x:num) IN
                 (FVT:term->num->bool) ((v:num->term) (y:num)) [12];
      ((((=) :form->form->bool)
        (((?? :num->form->form)
          ((VARIANT :(num->bool)->num)
           ((FV :form->num->bool)
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (x :num))) (v :num->term))) (p :form)))))
         (((formsubst :(num->term)->form->form)
           (((((|->) :num->term->(num->term)->num->term) (x :num))
             ((V :num->term)
              ((VARIANT :(num->bool)->num)
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) ((V :num->term) (x :num)))
                   (v :num->term))) (p :form)))))) (v :num->term)))
          (p :form))))
       (((?? :num->form->form) (x :num))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term) (x :num))) (v :num->term))) (p :form)))) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),10,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),10,12,13;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       (((?) :(num->bool)->bool)
        (\(y :num).
         ((((/\) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (y :num))
            ((((DELETE) :(num->bool)->num->num->bool)
              ((FV :form->num->bool) (p :form))) (x :num))))
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FVT :term->num->bool) ((v :num->term) (y :num)))))))))
     ((((=) :form->form->bool)
       (((?? :num->form->form) (x :num))
        (((formsubst :(num->term)->form->form)
          (((((|->) :num->term->(num->term)->num->term) (x :num))
            ((V :num->term) (x :num))) (v :num->term))) (p :form))))
      (((?? :num->form->form) (x :num))
       (((formsubst :(num->term)->form->form)
         (((((|->) :num->term->(num->term)->num->term) (x :num))
           ((V :num->term) (x :num))) (v :num->term))) (p :form))))) [14]
    proof
      assume ~(?(y:num).
                   (y:num) IN
                   (FV:form->num->bool) (p:form) DELETE (x:num) /\
                   (x:num) IN
                   (FVT:term->num->bool) ((v:num->term) (y:num))) [15];
    qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC []),10,15;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),10,11,14;
  ((((/\) :bool->bool->bool)
    (((!) :((num->term)->bool)->bool)
     (\(v :num->term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(y :num).
              ((((==>) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FVT :term->num->bool) ((v :num->term) (y :num)))))
               ((((=) :num->num->bool) (y :num)) (x :num))))))
           ((((=) :form->form->bool)
             (((!! :num->form->form)
               ((((COND :bool->num->num->num)
                  (((?) :(num->bool)->bool)
                   (\(y :num).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (y :num))
                       ((((DELETE) :(num->bool)->num->num->bool)
                         ((FV :form->num->bool) (p :form))) (x :num))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FVT :term->num->bool)
                       ((v :num->term) (y :num))))))))
                 ((VARIANT :(num->bool)->num)
                  ((FV :form->num->bool)
                   (((formsubst :(num->term)->form->form)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) ((V :num->term) (x :num)))
                      (v :num->term))) (p :form))))) (x :num)))
              (((formsubst :(num->term)->form->form)
                (((((|->) :num->term->(num->term)->num->term) (x :num))
                  ((V :num->term)
                   ((((COND :bool->num->num->num)
                      (((?) :(num->bool)->bool)
                       (\(y :num).
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (y :num))
                           ((((DELETE) :(num->bool)->num->num->bool)
                             ((FV :form->num->bool) (p :form)))
                            (x :num))))
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FVT :term->num->bool)
                           ((v :num->term) (y :num))))))))
                     ((VARIANT :(num->bool)->num)
                      ((FV :form->num->bool)
                       (((formsubst :(num->term)->form->form)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) ((V :num->term) (x :num)))
                          (v :num->term))) (p :form))))) (x :num))))
                 (v :num->term))) (p :form))))
            (((!! :num->form->form) (x :num))
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 ((V :num->term) (x :num))) (v :num->term))) (p :form))))))))))))
   (((!) :((num->term)->bool)->bool)
    (\(v :num->term).
     (((!) :(num->bool)->bool)
      (\(x :num).
       (((!) :(form->bool)->bool)
        (\(p :form).
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(y :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) ((v :num->term) (y :num)))))
              ((((=) :num->num->bool) (y :num)) (x :num))))))
          ((((=) :form->form->bool)
            (((?? :num->form->form)
              ((((COND :bool->num->num->num)
                 (((?) :(num->bool)->bool)
                  (\(y :num).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (y :num))
                      ((((DELETE) :(num->bool)->num->num->bool)
                        ((FV :form->num->bool) (p :form))) (x :num))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FVT :term->num->bool) ((v :num->term) (y :num))))))))
                ((VARIANT :(num->bool)->num)
                 ((FV :form->num->bool)
                  (((formsubst :(num->term)->form->form)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) ((V :num->term) (x :num)))
                     (v :num->term))) (p :form))))) (x :num)))
             (((formsubst :(num->term)->form->form)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 ((V :num->term)
                  ((((COND :bool->num->num->num)
                     (((?) :(num->bool)->bool)
                      (\(y :num).
                       ((((/\) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (y :num))
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((FV :form->num->bool) (p :form)))
                           (x :num))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FVT :term->num->bool)
                          ((v :num->term) (y :num))))))))
                    ((VARIANT :(num->bool)->num)
                     ((FV :form->num->bool)
                      (((formsubst :(num->term)->form->form)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) ((V :num->term) (x :num)))
                         (v :num->term))) (p :form))))) (x :num))))
                (v :num->term))) (p :form))))
           (((?? :num->form->form) (x :num))
            (((formsubst :(num->term)->form->form)
              (((((|->) :num->term->(num->term)->num->term) (x :num))
                ((V :num->term) (x :num))) (v :num->term))) (p :form)))))))))))) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [safe_for; formsubst; LET_DEF; LET_END_DEF; FV]),16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Quasi-substitution.                                                       *)
(* ------------------------------------------------------------------------- *)

let qsubst = new_definition
 `qsubst (x,t) p = ??x (V x === t && p)`;;

let FV_QSUBST = Miz3_inline.prove
 (`!x n p. FV(qsubst (x,t) p) = (FV(p) UNION FVT(t)) DELETE x`,
  ("@binding:Arithmetic/fol.ml:536:4:FV_QSUBST:0", {miz|parameter t be term;
!(x:num) (n:?165279) (p:form).
    (FV:form->num->bool)
    ((qsubst:num#term->form->form) ((x:num),(t:term)) (p:form)) =
    ((FV:form->num->bool) (p:form) UNION
     (FVT:term->num->bool) (t:term)) DELETE
    (x:num) [1]
proof
  !(x:num) (p:form).
      (({(x:num)} UNION (FVT:term->num->bool) (t:term)) UNION
       (FV:form->num->bool) (p:form)) DELETE
      (x:num) =
      ((FV:form->num->bool) (p:form) UNION
       (FVT:term->num->bool) (t:term)) DELETE
      (x:num) [2] by SET_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [qsubst; FV; FVT]),2;
|miz}));;

let HOLDS_QSUBST = Miz3_inline.prove
 (`!v t p v. ~(x IN FVT(t))
             ==> (holds v (qsubst (x,t) p) <=>
                  holds ((x |-> termval v t) v) p)`,
  ("@binding:Arithmetic/fol.ml:540:4:HOLDS_QSUBST:0", {miz|parameter x be num;
(((!) :(?165327->bool)->bool)
 (\(v :?165327).
  (((!) :(term->bool)->bool)
   (\(t :term).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (t :term)))))
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v :num->num))
            (((qsubst :num#term->form->form)
              ((((,) :num->term->num#term) (x :num)) (t :term)))
             (p :form))))
          (((holds :(num->num)->form->bool)
            (((((|->) :num->num->(num->num)->num->num) (x :num))
              (((termval :(num->num)->term->num) (v :num->num))
               (t :term))) (v :num->num))) (p :form)))))))))))) [1]
proof
  (((!) :(term->bool)->bool)
   (\(t :term).
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (t :term)))))
         ((((=) :bool->bool->bool)
           (((holds :(num->num)->form->bool) (v :num->num))
            (((qsubst :num#term->form->form)
              ((((,) :num->term->num#term) (x :num)) (t :term)))
             (p :form))))
          (((holds :(num->num)->form->bool)
            (((((|->) :num->num->(num->num)->num->num) (x :num))
              (((termval :(num->num)->term->num) (v :num->num))
               (t :term))) (v :num->num))) (p :form)))))))))) [2]
  proof
    let t be term;
    let v be num->num;
    let p be form;
    assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [3];
    !(v:num->num) (z:num).
        (termval:(num->num)->term->num)
        (\(y:num).
             if (y:num) = (x:num)
             then (z:num)
             else (v:num->num) (y:num))
        (t:term) =
        (termval:(num->num)->term->num) (v:num->num) (t:term) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [TERMVAL_VALUATION]),3;
    (((!) :((num->num)->bool)->bool)
     (\(v :num->num).
      (((!) :(num->bool)->bool)
       (\(z :num).
        ((((=) :num->num->bool)
          (((termval :(num->num)->term->num)
            (((((|->) :num->num->(num->num)->num->num) (x :num))
              (z :num)) (v :num->num))) (t :term)))
         (((termval :(num->num)->term->num) (v :num->num)) (t :term))))))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valmod]),3,4;
    ((((==>) :bool->bool->bool)
      (((!) :((num->num)->bool)->bool)
       (\(v :num->num).
        (((!) :(num->bool)->bool)
         (\(z :num).
          ((((=) :num->num->bool)
            (((termval :(num->num)->term->num)
              (((((|->) :num->num->(num->num)->num->num) (x :num))
                (z :num)) (v :num->num))) (t :term)))
           (((termval :(num->num)->term->num) (v :num->num)) (t :term))))))))
     ((((=) :bool->bool->bool)
       (((holds :(num->num)->form->bool) (v :num->num))
        (((qsubst :num#term->form->form)
          ((((,) :num->term->num#term) (x :num)) (t :term))) (p :form))))
      (((holds :(num->num)->form->bool)
        (((((|->) :num->num->(num->num)->num->num) (x :num))
          (((termval :(num->num)->term->num) (v :num->num)) (t :term)))
         (v :num->num))) (p :form)))) [6]
    proof
      assume (((!) :((num->num)->bool)->bool)
              (\(v :num->num).
               (((!) :(num->bool)->bool)
                (\(z :num).
                 ((((=) :num->num->bool)
                   (((termval :(num->num)->term->num)
                     (((((|->) :num->num->(num->num)->num->num)
                        (x :num)) (z :num)) (v :num->num))) (t :term)))
                  (((termval :(num->num)->term->num) (v :num->num))
                   (t :term))))))) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [holds; qsubst; termval; VALMOD_BASIC; UNWIND_THM2]),3,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!v z. termval ((x |-> z) v) t = termval v t")
  ASSUME_TAC),3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The numeral mapping.                                                      *)
(* ------------------------------------------------------------------------- *)

let numeral = new_recursive_definition num_RECURSION
  `(numeral 0 = Z) /\
   (!n. numeral (SUC n) = Suc(numeral n))`;;

let TERMVAL_NUMERAL = Miz3_inline.prove
 (`!v n. termval v (numeral n) = n`,
  ("@binding:Arithmetic/fol.ml:557:4:TERMVAL_NUMERAL:0", {miz|!(v:num->num) (n:num).
    (termval:(num->num)->term->num) (v:num->num)
    ((numeral:num->term) (n:num)) =
    (n:num) [1]
proof
  let v be num->num;
  (termval:(num->num)->term->num) (v:num->num) ((numeral:num->term) 0) =
  0 [2] by ASM_REWRITE_TAC [termval; numeral];
  !(n:num).
      (termval:(num->num)->term->num) (v:num->num)
      ((numeral:num->term) (n:num)) =
      (n:num)
      ==> (termval:(num->num)->term->num) (v:num->num)
          ((numeral:num->term) ((SUC:num->num) (n:num))) =
          (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (termval:(num->num)->term->num) (v:num->num)
           ((numeral:num->term) (n:num)) =
           (n:num) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [termval; numeral]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FVT_NUMERAL = Miz3_inline.prove
 (`!n. FVT(numeral n) = {}`,
  ("@binding:Arithmetic/fol.ml:561:4:FVT_NUMERAL:0", {miz|!(n:num). (FVT:term->num->bool) ((numeral:num->term) (n:num)) = {} [1]
proof
  (FVT:term->num->bool) ((numeral:num->term) 0) = {} [2]
    by ASM_REWRITE_TAC [FVT; numeral];
  !(n:num).
      (FVT:term->num->bool) ((numeral:num->term) (n:num)) = {}
      ==> (FVT:term->num->bool)
          ((numeral:num->term) ((SUC:num->num) (n:num))) =
          {} [3]
  proof
    let n be num;
    assume (FVT:term->num->bool) ((numeral:num->term) (n:num)) = {} [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FVT; numeral]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Closed-ness.                                                              *)
(* ------------------------------------------------------------------------- *)

let closed = new_definition
  `closed p <=> (FV p = {})`;;

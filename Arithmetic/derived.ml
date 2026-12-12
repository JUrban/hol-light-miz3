(* ========================================================================= *)
(* Derived properties of provability.                                        *)
(* ========================================================================= *)

let negativef = new_definition
  `negativef p = ?q. p = q --> False`;;

let negatef = new_definition
  `negatef p = if negativef p then @q. p = q --> False else p --> False`;;

(* ------------------------------------------------------------------------- *)
(* The primitive basis, separated into its named components.                 *)
(* ------------------------------------------------------------------------- *)

let axiom_addimp = Miz3_inline.prove
 (`!A p q. A |-- p --> (q --> p)`,
  ("@binding:Arithmetic/derived.ml:15:4:axiom_addimp:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (p :form))
        ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_distribimp = Miz3_inline.prove
 (`!A p q r. A |-- (p --> q --> r) --> (p --> q) --> (p --> r)`,
  ("@binding:Arithmetic/derived.ml:19:4:axiom_distribimp:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (p :form))
            ((((-->) :form->form->form) (q :form)) (r :form))))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_doubleneg = Miz3_inline.prove
 (`!A p. A |-- ((p --> False) --> False) --> p`,
  ("@binding:Arithmetic/derived.ml:23:4:axiom_doubleneg:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (False :form)))
        (False :form))) (p :form))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_allimp = Miz3_inline.prove
 (`!A x p q. A |-- (!!x (p --> q)) --> (!!x p) --> (!!x q)`,
  ("@binding:Arithmetic/derived.ml:27:4:axiom_allimp:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (x :num))
            ((((-->) :form->form->form) (p :form)) (q :form))))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((!! :num->form->form) (x :num)) (q :form))))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_impall = Miz3_inline.prove
 (`!A x p. ~(x IN FV p) ==> A |-- p --> !!x p`,
  ("@binding:Arithmetic/derived.ml:31:4:axiom_impall:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FV :form->num->bool) (p :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form))
         (((!! :num->form->form) (x :num)) (p :form))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_existseq = Miz3_inline.prove
 (`!A x t. ~(x IN FVT t) ==> A |-- ??x (V x === t)`,
  ("@binding:Arithmetic/derived.ml:35:4:axiom_existseq:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) (t :term)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        (((?? :num->form->form) (x :num))
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          (t :term))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_eqrefl = Miz3_inline.prove
 (`!A t. A |-- t === t`,
  ("@binding:Arithmetic/derived.ml:39:4:axiom_eqrefl:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(t :term).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((===) :term->term->form) (t :term)) (t :term))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_funcong = Miz3_inline.prove
 (`(!A s t. A |-- s === t --> Suc s === Suc t) /\
   (!A s t u v. A |-- s === t --> u === v --> s ++ u === t ++ v) /\
   (!A s t u v. A |-- s === t --> u === v --> s ** u === t ** v)`,
  ("@binding:Arithmetic/derived.ml:43:4:axiom_funcong:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (s :term)) (t :term)))
          ((((===) :term->term->form) ((Suc :term->term) (s :term)))
           ((Suc :term->term) (t :term))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((form->bool)->bool)->bool)
    (\(A :form->bool).
     (((!) :(term->bool)->bool)
      (\(s :term).
       (((!) :(term->bool)->bool)
        (\(t :term).
         (((!) :(term->bool)->bool)
          (\(u :term).
           (((!) :(term->bool)->bool)
            (\(v :term).
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((-->) :form->form->form)
                 ((((===) :term->term->form) (u :term)) (v :term)))
                ((((===) :term->term->form)
                  ((((++) :term->term->term) (s :term)) (u :term)))
                 ((((++) :term->term->term) (t :term)) (v :term)))))))))))))))))
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(u :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((===) :term->term->form)
                 ((((**) :term->term->term) (s :term)) (u :term)))
                ((((**) :term->term->term) (t :term)) (v :term)))))))))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_predcong = Miz3_inline.prove
 (`(!A s t u v. A |-- s === t --> u === v --> s === u --> t === v) /\
   (!A s t u v. A |-- s === t --> u === v --> s << u --> t << v) /\
   (!A s t u v. A |-- s === t --> u === v --> s <<= u --> t <<= v)`,
  ("@binding:Arithmetic/derived.ml:49:4:axiom_predcong:0", {miz|((((/\) :bool->bool->bool)
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(u :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((-->) :form->form->form)
                 ((((===) :term->term->form) (s :term)) (u :term)))
                ((((===) :term->term->form) (t :term)) (v :term)))))))))))))))))
 ((((/\) :bool->bool->bool)
   (((!) :((form->bool)->bool)->bool)
    (\(A :form->bool).
     (((!) :(term->bool)->bool)
      (\(s :term).
       (((!) :(term->bool)->bool)
        (\(t :term).
         (((!) :(term->bool)->bool)
          (\(u :term).
           (((!) :(term->bool)->bool)
            (\(v :term).
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((-->) :form->form->form)
                 ((((===) :term->term->form) (u :term)) (v :term)))
                ((((-->) :form->form->form)
                  ((((<<) :term->term->form) (s :term)) (u :term)))
                 ((((<<) :term->term->form) (t :term)) (v :term)))))))))))))))))
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(u :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (u :term)) (v :term)))
               ((((-->) :form->form->form)
                 ((((<<=) :term->term->form) (s :term)) (u :term)))
                ((((<<=) :term->term->form) (t :term)) (v :term)))))))))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_iffimp1 = Miz3_inline.prove
 (`!A p q. A |-- (p <-> q) --> p --> q`,
  ("@binding:Arithmetic/derived.ml:55:4:axiom_iffimp1:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((<->) :form->form->form) (p :form)) (q :form)))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_iffimp2 = Miz3_inline.prove
 (`!A p q. A |-- (p <-> q) --> q --> p`,
  ("@binding:Arithmetic/derived.ml:59:4:axiom_iffimp2:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((<->) :form->form->form) (p :form)) (q :form)))
        ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_impiff = Miz3_inline.prove
 (`!A p q. A |-- (p --> q) --> (q --> p) --> (p <-> q)`,
  ("@binding:Arithmetic/derived.ml:63:4:axiom_impiff:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (q :form)))
        ((((-->) :form->form->form)
          ((((-->) :form->form->form) (q :form)) (p :form)))
         ((((<->) :form->form->form) (p :form)) (q :form))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_true = Miz3_inline.prove
 (`A |-- True <-> (False --> False)`,
  ("@binding:Arithmetic/derived.ml:67:4:axiom_true:0", {miz|parameter A be form->bool;
((((|--) :(form->bool)->form->bool) (A :form->bool))
 ((((<->) :form->form->form) (True :form))
  ((((-->) :form->form->form) (False :form)) (False :form)))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_not = Miz3_inline.prove
 (`!A p. A |-- Not p <-> (p --> False)`,
  ("@binding:Arithmetic/derived.ml:71:4:axiom_not:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((<->) :form->form->form) ((Not :form->form) (p :form)))
      ((((-->) :form->form->form) (p :form)) (False :form)))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_and = Miz3_inline.prove
 (`!A p q. A |-- (p && q) <-> (p --> q --> False) --> False`,
  ("@binding:Arithmetic/derived.ml:75:4:axiom_and:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((<->) :form->form->form)
         ((((&&) :form->form->form) (p :form)) (q :form)))
        ((((-->) :form->form->form)
          ((((-->) :form->form->form) (p :form))
           ((((-->) :form->form->form) (q :form)) (False :form))))
         (False :form)))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_or = Miz3_inline.prove
 (`!A p q. A |-- (p || q) <-> Not(Not p && Not q)`,
  ("@binding:Arithmetic/derived.ml:79:4:axiom_or:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((<->) :form->form->form)
         ((((||) :form->form->form) (p :form)) (q :form)))
        ((Not :form->form)
         ((((&&) :form->form->form) ((Not :form->form) (p :form)))
          ((Not :form->form) (q :form)))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let axiom_exists = Miz3_inline.prove
 (`!A x p. A |-- (??x p) <-> Not(!!x (Not p))`,
  ("@binding:Arithmetic/derived.ml:83:4:axiom_exists:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((<->) :form->form->form)
         (((?? :num->form->form) (x :num)) (p :form)))
        ((Not :form->form)
         (((!! :num->form->form) (x :num))
          ((Not :form->form) (p :form)))))))))))) [1] by MESON_TAC [proves_RULES; axiom_RULES];
|miz}));;

let assume = Miz3_inline.prove
 (`!A p. p IN A ==> A |-- p`,
  ("@binding:Arithmetic/derived.ml:87:4:assume:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool)
      ((((IN) :form->(form->bool)->bool) (p :form)) (A :form->bool)))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))) [1] by MESON_TAC [proves_RULES];
|miz}));;

let modusponens = Miz3_inline.prove
 (`!A p. A |-- (p --> q) /\ A |-- p ==> A |-- q`,
  ("@binding:Arithmetic/derived.ml:91:4:modusponens:0", {miz|parameter q be form;
(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (q :form))))))) [1] by MESON_TAC [proves_RULES];
|miz}));;

let gen = Miz3_inline.prove
 (`!A p x. A |-- p ==> A |-- !!x p`,
  ("@binding:Arithmetic/derived.ml:95:4:gen:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        (((!! :num->form->form) (x :num)) (p :form)))))))))) [1] by MESON_TAC [proves_RULES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some purely propositional schemas and derived rules.                      *)
(* ------------------------------------------------------------------------- *)

let iff_imp1 = Miz3_inline.prove
 (`!A p q. A |-- p <-> q ==> A |-- p --> q`,
  ("@binding:Arithmetic/derived.ml:103:4:iff_imp1:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((<->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [modusponens; axiom_iffimp1];
|miz}));;

let iff_imp2 = Miz3_inline.prove
 (`!A p q. A |-- p <-> q ==> A |-- q --> p`,
  ("@binding:Arithmetic/derived.ml:107:4:iff_imp2:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((<->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [1] by MESON_TAC [modusponens; axiom_iffimp2];
|miz}));;

let imp_antisym = Miz3_inline.prove
 (`!A p q. A |-- p --> q /\ A |-- q --> p ==> A |-- p <-> q`,
  ("@binding:Arithmetic/derived.ml:111:4:imp_antisym:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (q :form)) (p :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((<->) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [modusponens; axiom_impiff];
|miz}));;

let add_assum = Miz3_inline.prove
 (`!A p q. A |-- q ==> A |-- p --> q`,
  ("@binding:Arithmetic/derived.ml:115:4:add_assum:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (q :form)))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [modusponens; axiom_addimp];
|miz}));;

let imp_refl = Miz3_inline.prove
 (`!A p. A |-- p --> p`,
  ("@binding:Arithmetic/derived.ml:119:4:imp_refl:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form) (p :form)) (p :form))))))) [1] by MESON_TAC [modusponens; axiom_distribimp; axiom_addimp];
|miz}));;

let imp_add_assum = Miz3_inline.prove
 (`!A p q r. A |-- q --> r ==> A |-- (p --> q) --> (p --> r)`,
  ("@binding:Arithmetic/derived.ml:123:4:imp_add_assum:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (q :form)) (r :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [modusponens; axiom_distribimp; add_assum];
|miz}));;

let imp_unduplicate = Miz3_inline.prove
 (`!A p q. A |-- p --> p --> q ==> A |-- p --> q`,
  ("@binding:Arithmetic/derived.ml:127:4:imp_unduplicate:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form))
          ((((-->) :form->form->form) (p :form)) (q :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [modusponens; axiom_distribimp; imp_refl];
|miz}));;

let imp_trans = Miz3_inline.prove
 (`!A p q. A |-- p --> q /\ A |-- q --> r ==> A |-- p --> r`,
  ("@binding:Arithmetic/derived.ml:131:4:imp_trans:0", {miz|parameter r be form;
(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (q :form)) (r :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (r :form)))))))))) [1] by MESON_TAC [modusponens; imp_add_assum];
|miz}));;

let imp_swap = Miz3_inline.prove
 (`!A p q r. A |-- p --> q --> r ==> A |-- q --> p --> r`,
  ("@binding:Arithmetic/derived.ml:135:4:imp_swap:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form))
            ((((-->) :form->form->form) (q :form)) (r :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (q :form))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [imp_trans; axiom_addimp; modusponens; axiom_distribimp];
|miz}));;

let imp_trans_chain_2 = Miz3_inline.prove
 (`!A p q1 q2 r. A |-- p --> q1 /\ A |-- p --> q2 /\ A |-- q1 --> q2 --> r
                 ==> A |-- p --> r`,
  ("@binding:Arithmetic/derived.ml:139:4:imp_trans_chain_2:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q1 :form).
      (((!) :(form->bool)->bool)
       (\(q2 :form).
        (((!) :(form->bool)->bool)
         (\(r :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form)) (q1 :form))))
             ((((/\) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form) (p :form)) (q2 :form))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (q1 :form))
                ((((-->) :form->form->form) (q2 :form)) (r :form)))))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form)) (r :form)))))))))))))) [1] by ASM_MESON_TAC [imp_trans; imp_swap; imp_unduplicate];
|miz}));;

let imp_trans_th = Miz3_inline.prove
 (`!A p q r. A |-- (q --> r) --> (p --> q) --> (p --> r)`,
  ("@binding:Arithmetic/derived.ml:144:4:imp_trans_th:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (q :form)) (r :form)))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [imp_trans; axiom_addimp; axiom_distribimp];
|miz}));;

let imp_add_concl = Miz3_inline.prove
 (`!A p q r. A |-- p --> q ==> A |-- (q --> r) --> (p --> r)`,
  ("@binding:Arithmetic/derived.ml:148:4:imp_add_concl:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (q :form)) (r :form)))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [modusponens; imp_swap; imp_trans_th];
|miz}));;

let imp_trans2 = Miz3_inline.prove
 (`!A p q r s. A |-- p --> q --> r /\ A |-- r --> s ==> A |-- p --> q --> s`,
  ("@binding:Arithmetic/derived.ml:152:4:imp_trans2:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        (((!) :(form->bool)->bool)
         (\(s :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form))
                ((((-->) :form->form->form) (q :form)) (r :form)))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form) (r :form)) (s :form)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form))
             ((((-->) :form->form->form) (q :form)) (s :form))))))))))))))) [1] by MESON_TAC [imp_add_assum; modusponens; imp_trans_th];
|miz}));;

let imp_swap_th = Miz3_inline.prove
 (`!A p q r. A |-- (p --> q --> r) --> (q --> p --> r)`,
  ("@binding:Arithmetic/derived.ml:156:4:imp_swap_th:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (p :form))
            ((((-->) :form->form->form) (q :form)) (r :form))))
          ((((-->) :form->form->form) (q :form))
           ((((-->) :form->form->form) (p :form)) (r :form))))))))))))) [1] by MESON_TAC [imp_trans; axiom_distribimp; imp_add_concl; axiom_addimp];
|miz}));;

let contrapos = Miz3_inline.prove
 (`!A p q. A |-- p --> q ==> A |-- Not q --> Not p`,
  ("@binding:Arithmetic/derived.ml:160:4:contrapos:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) ((Not :form->form) (q :form)))
         ((Not :form->form) (p :form))))))))))) [1] by MESON_TAC [imp_trans; iff_imp1; axiom_not; imp_add_concl; iff_imp2];
|miz}));;

let imp_truefalse = Miz3_inline.prove
 (`!p q. A |-- (q --> False) --> p --> (p --> q) --> False`,
  ("@binding:Arithmetic/derived.ml:164:4:imp_truefalse:0", {miz|parameter A be form->bool;
(((!) :(form->bool)->bool)
 (\(p :form).
  (((!) :(form->bool)->bool)
   (\(q :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       ((((-->) :form->form->form) (q :form)) (False :form)))
      ((((-->) :form->form->form) (p :form))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (q :form)))
        (False :form))))))))) [1] by MESON_TAC [imp_trans; imp_trans_th; imp_swap_th];
|miz}));;

let imp_insert = Miz3_inline.prove
 (`!A p q r. A |-- p --> r ==> A |-- p --> q --> r`,
  ("@binding:Arithmetic/derived.ml:168:4:imp_insert:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form)) (r :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form))
           ((((-->) :form->form->form) (q :form)) (r :form))))))))))))) [1] by MESON_TAC [imp_trans; axiom_addimp];
|miz}));;

let imp_mono_th = Miz3_inline.prove
 (`A |-- (p' --> p) --> (q --> q') --> (p --> q) --> (p' --> q')`,
  ("@binding:Arithmetic/derived.ml:172:4:imp_mono_th:0", {miz|parameter A be form->bool;
parameter p q p' q' be form;
((((|--) :(form->bool)->form->bool) (A :form->bool))
 ((((-->) :form->form->form)
   ((((-->) :form->form->form) (p' :form)) (p :form)))
  ((((-->) :form->form->form)
    ((((-->) :form->form->form) (q :form)) (q' :form)))
   ((((-->) :form->form->form)
     ((((-->) :form->form->form) (p :form)) (q :form)))
    ((((-->) :form->form->form) (p' :form)) (q' :form)))))) [1] by MESON_TAC [imp_trans; imp_swap; imp_trans_th];
|miz}));;

let ex_falso = Miz3_inline.prove
 (`!A p. A |-- False --> p`,
  ("@binding:Arithmetic/derived.ml:176:4:ex_falso:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form) (False :form)) (p :form))))))) [1] by MESON_TAC [imp_trans; axiom_addimp; axiom_doubleneg];
|miz}));;

let imp_contr = Miz3_inline.prove
 (`!A p q. A |-- (p --> False) --> (p --> r)`,
  ("@binding:Arithmetic/derived.ml:180:4:imp_contr:0", {miz|parameter r be form;
(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(?176909->bool)->bool)
     (\(q :?176909).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (False :form)))
        ((((-->) :form->form->form) (p :form)) (r :form)))))))))) [1] by MESON_TAC [imp_add_assum; ex_falso];
|miz}));;

let imp_contrf = Miz3_inline.prove
 (`!A p r. A |-- p --> negatef p --> r`,
  ("@binding:Arithmetic/derived.ml:184:4:imp_contrf:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(r :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (p :form))
        ((((-->) :form->form->form) ((negatef :form->form) (p :form)))
         (r :form)))))))))) [1]
proof
  let A be form->bool;
  let p r be form;
  ((((==>) :bool->bool->bool)
    (((?) :(form->bool)->bool)
     (\(q :form).
      ((((=) :form->form->bool) (p :form))
       ((((-->) :form->form->form) (q :form)) (False :form))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form) (p :form))
     ((((-->) :form->form->form)
       (((@) :(form->bool)->form)
        (\(q :form).
         ((((=) :form->form->bool) (p :form))
          ((((-->) :form->form->form) (q :form)) (False :form))))))
      (r :form))))) [2]
  proof
    assume (((?) :(form->bool)->bool)
            (\(q :form).
             ((((=) :form->form->bool) (p :form))
              ((((-->) :form->form->form) (q :form)) (False :form))))) [3];
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((=) :form->form->bool) (p :form))
         ((((-->) :form->form->form) (q :form)) (False :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form))
         ((((-->) :form->form->form)
           (((@) :(form->bool)->form)
            (\(q :form).
             ((((=) :form->form->bool) (p :form))
              ((((-->) :form->form->form) (q :form)) (False :form))))))
          (r :form))))))) [4]
    proof
      let q be form;
      assume ((((=) :form->form->bool) (p :form))
              ((((-->) :form->form->form) (q :form)) (False :form))) [5];
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (q :form)) (False :form)))
        ((((-->) :form->form->form)
          (((@) :(form->bool)->form)
           (\(q' :form).
            ((((=) :form->form->bool) (q :form)) (q' :form)))))
         (r :form)))) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [imp_contr; imp_swap]),5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [form_INJ]),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),3,4;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     (((?) :(form->bool)->bool)
      (\(q :form).
       ((((=) :form->form->bool) (p :form))
        ((((-->) :form->form->form) (q :form)) (False :form)))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form) (p :form))
     ((((-->) :form->form->form)
       ((((-->) :form->form->form) (p :form)) (False :form)))
      (r :form))))) [7]
  proof
    assume (((~) :bool->bool)
            (((?) :(form->bool)->bool)
             (\(q :form).
              ((((=) :form->form->bool) (p :form))
               ((((-->) :form->form->form) (q :form)) (False :form)))))) [8];
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form) (p :form))
      ((((-->) :form->form->form)
        ((((-->) :form->form->form) (p :form)) (False :form)))
       (r :form)))) [9]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [imp_contr; imp_swap]),8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM STRIP_ASSUME_TAC),8,9;
  ((((|--) :(form->bool)->form->bool) (A :form->bool))
   ((((-->) :form->form->form) (p :form))
    ((((-->) :form->form->form)
      ((((COND :bool->form->form->form)
         (((?) :(form->bool)->bool)
          (\(q :form).
           ((((=) :form->form->bool) (p :form))
            ((((-->) :form->form->form) (q :form)) (False :form))))))
        (((@) :(form->bool)->form)
         (\(q :form).
          ((((=) :form->form->bool) (p :form))
           ((((-->) :form->form->form) (q :form)) (False :form))))))
       ((((-->) :form->form->form) (p :form)) (False :form))))
     (r :form)))) [10] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negatef; negativef]),10;
|miz}));;

let contrad = Miz3_inline.prove
 (`!A p. A |-- (p --> False) --> p ==> A |-- p`,
  ("@binding:Arithmetic/derived.ml:191:4:contrad:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (False :form)))
        (p :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))) [1] by MESON_TAC [modusponens; axiom_distribimp; imp_refl; axiom_doubleneg];
|miz}));;

let bool_cases = Miz3_inline.prove
 (`!p q. A |-- p --> q /\ A |-- (p --> False) --> q ==> A |-- q`,
  ("@binding:Arithmetic/derived.ml:195:4:bool_cases:0", {miz|parameter A be form->bool;
(((!) :(form->bool)->bool)
 (\(p :form).
  (((!) :(form->bool)->bool)
   (\(q :form).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          ((((-->) :form->form->form) (p :form)) (False :form)))
         (q :form)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (q :form))))))) [1] by MESON_TAC [contrad; imp_trans; imp_add_concl];
|miz}));;

let imp_false_rule = Miz3_inline.prove
 (`!p q r. A |-- (q --> False) --> p --> r
           ==> A |-- ((p --> q) --> False) --> r`,
  ("@binding:Arithmetic/derived.ml:199:4:imp_false_rule:0", {miz|parameter A be form->bool;
(((!) :(form->bool)->bool)
 (\(p :form).
  (((!) :(form->bool)->bool)
   (\(q :form).
    (((!) :(form->bool)->bool)
     (\(r :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (q :form)) (False :form)))
          ((((-->) :form->form->form) (p :form)) (r :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           (False :form))) (r :form)))))))))) [1] by MESON_TAC
  [imp_add_concl;
  imp_add_assum;
  ex_falso;
  axiom_addimp;
  imp_swap;
  imp_trans;
  axiom_doubleneg;
  imp_unduplicate];
|miz}));;

let imp_true_rule = Miz3_inline.prove
 (`!A p q r. A |-- (p --> False) --> r /\ A |-- q --> r
             ==> A |-- (p --> q) --> r`,
  ("@binding:Arithmetic/derived.ml:205:4:imp_true_rule:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((-->) :form->form->form) (p :form)) (False :form)))
              (r :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (q :form)) (r :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (p :form)) (q :form)))
           (r :form)))))))))))) [1] by MESON_TAC [imp_insert; imp_swap; modusponens; imp_trans_th; bool_cases];
|miz}));;

let truth = Miz3_inline.prove
 (`!A. A |-- True`,
  ("@binding:Arithmetic/derived.ml:210:4:truth:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  ((((|--) :(form->bool)->form->bool) (A :form->bool)) (True :form)))) [1] by MESON_TAC [modusponens; axiom_true; imp_refl; iff_imp2];
|miz}));;

let and_left = Miz3_inline.prove
 (`!A p q. A |-- p && q --> p`,
  ("@binding:Arithmetic/derived.ml:214:4:and_left:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((&&) :form->form->form) (p :form)) (q :form))) (p :form))))))))) [1] by MESON_TAC
  [imp_add_assum;
  axiom_addimp;
  imp_trans;
  imp_add_concl;
  axiom_doubleneg;
  imp_trans;
  iff_imp1;
  axiom_and];
|miz}));;

let and_right = Miz3_inline.prove
 (`!A p q. A |-- p && q --> q`,
  ("@binding:Arithmetic/derived.ml:219:4:and_right:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((&&) :form->form->form) (p :form)) (q :form))) (q :form))))))))) [1] by MESON_TAC
  [axiom_addimp;
  imp_trans;
  imp_add_concl;
  axiom_doubleneg;
  iff_imp1;
  axiom_and];
|miz}));;

let and_pair = Miz3_inline.prove
 (`!A p q. A |-- p --> q --> p && q`,
  ("@binding:Arithmetic/derived.ml:224:4:and_pair:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (p :form))
        ((((-->) :form->form->form) (q :form))
         ((((&&) :form->form->form) (p :form)) (q :form))))))))))) [1] by MESON_TAC
  [iff_imp2;
  axiom_and;
  imp_swap_th;
  imp_add_assum;
  imp_trans2;
  modusponens;
  imp_swap;
  imp_refl];
|miz}));;

let META_AND = Miz3_inline.prove
 (`!A p q. A |-- p && q <=> A |-- p /\ A |-- q`,
  ("@binding:Arithmetic/derived.ml:229:4:META_AND:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((&&) :form->form->form) (p :form)) (q :form))))
       ((((/\) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (q :form)))))))))) [1] by MESON_TAC [and_left; and_right; and_pair; modusponens];
|miz}));;

let shunt = Miz3_inline.prove
 (`!A p q r. A |-- p && q --> r ==> A |-- p --> q --> r`,
  ("@binding:Arithmetic/derived.ml:233:4:shunt:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((&&) :form->form->form) (p :form)) (q :form)))
            (r :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form))
           ((((-->) :form->form->form) (q :form)) (r :form))))))))))))) [1] by MESON_TAC [modusponens; imp_add_assum; and_pair];
|miz}));;

let ante_conj = Miz3_inline.prove
 (`!A p q r. A |-- p --> q --> r ==> A |-- p && q --> r`,
  ("@binding:Arithmetic/derived.ml:237:4:ante_conj:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form))
            ((((-->) :form->form->form) (q :form)) (r :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            ((((&&) :form->form->form) (p :form)) (q :form)))
           (r :form)))))))))))) [1] by MESON_TAC [imp_trans_chain_2; and_left; and_right];
|miz}));;

let not_not_false = Miz3_inline.prove
 (`!A p. A |-- (p --> False) --> False <-> p`,
  ("@binding:Arithmetic/derived.ml:241:4:not_not_false:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((<->) :form->form->form)
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (p :form)) (False :form)))
        (False :form))) (p :form))))))) [1] by MESON_TAC [imp_antisym; axiom_doubleneg; imp_swap; imp_refl];
|miz}));;

let iff_sym = Miz3_inline.prove
 (`!A p q. A |-- p <-> q <=> A |-- q <-> p`,
  ("@binding:Arithmetic/derived.ml:245:4:iff_sym:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((<->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((<->) :form->form->form) (q :form)) (p :form)))))))))) [1] by MESON_TAC [iff_imp1; iff_imp2; imp_antisym];
|miz}));;

let iff_trans = Miz3_inline.prove
 (`!A p q r. A |-- p <-> q /\ A |-- q <-> r ==> A |-- p <-> r`,
  ("@binding:Arithmetic/derived.ml:249:4:iff_trans:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((<->) :form->form->form) (p :form)) (q :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((<->) :form->form->form) (q :form)) (r :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((<->) :form->form->form) (p :form)) (r :form)))))))))))) [1] by MESON_TAC [iff_imp1; iff_imp2; imp_trans; imp_antisym];
|miz}));;

let not_not = Miz3_inline.prove
 (`!A p. A |-- Not(Not p) <-> p`,
  ("@binding:Arithmetic/derived.ml:253:4:not_not:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((<->) :form->form->form)
       ((Not :form->form) ((Not :form->form) (p :form)))) (p :form))))))) [1] by MESON_TAC
  [iff_trans;
  not_not_false;
  axiom_not;
  imp_antisym;
  imp_add_concl;
  iff_imp1;
  iff_imp2];
|miz}));;

let contrapos_eq = Miz3_inline.prove
 (`!A p q. A |-- Not p --> Not q <=> A |-- q --> p`,
  ("@binding:Arithmetic/derived.ml:258:4:contrapos_eq:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) ((Not :form->form) (p :form)))
          ((Not :form->form) (q :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (q :form)) (p :form)))))))))) [1] by MESON_TAC [contrapos; not_not; iff_imp1; iff_imp2; imp_trans];
|miz}));;

let or_left = Miz3_inline.prove
 (`!A p q. A |-- q --> p || q`,
  ("@binding:Arithmetic/derived.ml:262:4:or_left:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (q :form))
        ((((||) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [imp_trans; not_not; iff_imp2; and_right; contrapos; axiom_or];
|miz}));;

let or_right = Miz3_inline.prove
 (`!A p q. A |-- p --> p || q`,
  ("@binding:Arithmetic/derived.ml:266:4:or_right:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (p :form))
        ((((||) :form->form->form) (p :form)) (q :form)))))))))) [1] by MESON_TAC [imp_trans; not_not; iff_imp2; and_left; contrapos; axiom_or];
|miz}));;

let ante_disj = Miz3_inline.prove
 (`!A p q r. A |-- p --> r /\ A |-- q --> r
             ==> A |-- p || q --> r`,
  ("@binding:Arithmetic/derived.ml:270:4:ante_disj:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form) (p :form)) (r :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (q :form)) (r :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            ((((||) :form->form->form) (p :form)) (q :form)))
           (r :form)))))))))))) [1]
proof
  let A be form->bool;
  let p q r be form;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) ((Not :form->form) (r :form)))
        ((Not :form->form) (p :form)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form) ((Not :form->form) (r :form)))
       ((Not :form->form) (q :form))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form) ((Not :form->form) (r :form)))
     ((Not :form->form)
      ((((||) :form->form->form) (p :form)) (q :form)))))) [2] by MESON_TAC
  [imp_trans;
  imp_trans_chain_2;
  and_pair;
  contrapos_eq;
  not_not;
  axiom_or;
  iff_imp1;
  iff_imp2;
  imp_trans];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM contrapos_eq]),2;
|miz}));;

let iff_def = Miz3_inline.prove
 (`!A p q. A |-- (p <-> q) <-> (p --> q) && (q --> p)`,
  ("@binding:Arithmetic/derived.ml:277:4:iff_def:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((<->) :form->form->form)
         ((((<->) :form->form->form) (p :form)) (q :form)))
        ((((&&) :form->form->form)
          ((((-->) :form->form->form) (p :form)) (q :form)))
         ((((-->) :form->form->form) (q :form)) (p :form))))))))))) [1] by MESON_TAC
  [imp_antisym;
  imp_trans_chain_2;
  axiom_iffimp1;
  axiom_iffimp2;
  and_pair;
  axiom_impiff;
  imp_trans_chain_2;
  and_left;
  and_right];
|miz}));;

let iff_refl = Miz3_inline.prove
 (`!A p. A |-- p <-> p`,
  ("@binding:Arithmetic/derived.ml:282:4:iff_refl:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((<->) :form->form->form) (p :form)) (p :form))))))) [1] by MESON_TAC [imp_antisym; imp_refl];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Equality rules.                                                           *)
(* ------------------------------------------------------------------------- *)

let eq_sym = Miz3_inline.prove
 (`!A s t. A |-- s === t --> t === s`,
  ("@binding:Arithmetic/derived.ml:290:4:eq_sym:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) (s :term)) (t :term)))
        ((((===) :term->term->form) (t :term)) (s :term)))))))))) [1] by MESON_TAC [axiom_eqrefl; modusponens; imp_swap; axiom_predcong];
|miz}));;

let icongruence_general = Miz3_inline.prove
 (`!A p x s t tm.
     A |-- s === t -->
           termsubst ((x |-> s) v) tm === termsubst ((x |-> t) v) tm`,
  ("@binding:Arithmetic/derived.ml:294:4:icongruence_general:0", {miz|parameter v be num->term;
(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(?177456->bool)->bool)
   (\(p :?177456).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(s :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(tm :term).
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((===) :term->term->form)
                (((termsubst :(num->term)->term->term)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (s :term)) (v :num->term))) (tm :term)))
               (((termsubst :(num->term)->term->term)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) (t :term)) (v :num->term))) (tm :term))))))))))))))))) [1]
proof
  let A be form->bool;
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(tm :term).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              (((termsubst :(num->term)->term->term)
                (((((|->) :num->term->(num->term)->num->term) (x :num))
                  (s :term)) (v :num->term))) (tm :term)))
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (tm :term))))))))))))) [2]
  proof
    let x be num;
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(tm :term).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              (((termsubst :(num->term)->term->term)
                (((((|->) :num->term->(num->term)->num->term) (x :num))
                  (s :term)) (v :num->term))) (tm :term)))
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (tm :term))))))))))) [3]
    proof
      let s be term;
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(tm :term).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              (((termsubst :(num->term)->term->term)
                (((((|->) :num->term->(num->term)->num->term) (x :num))
                  (s :term)) (v :num->term))) (tm :term)))
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (tm :term))))))))) [4]
      proof
        let t be term;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (s :term)) (t :term)))
          ((((===) :term->term->form) (Z :term)) (Z :term)))) [5]
          by MESON_TAC [axiom_eqrefl; add_assum];
        (((!) :(num->bool)->bool)
         (\(a :num).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              ((((((|->) :num->term->(num->term)->num->term) (x :num))
                 (s :term)) (v :num->term)) (a :num)))
             ((((((|->) :num->term->(num->term)->num->term) (x :num))
                (t :term)) (v :num->term)) (a :num))))))) [6]
        proof
          let a be num;
          ((((==>) :bool->bool->bool)
            ((((=) :num->num->bool) (a :num)) (x :num)))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) (s :term)) (t :term)))
             ((((===) :term->term->form) (s :term))
              ((((COND :bool->term->term->term) (T :bool)) (t :term))
               ((v :num->term) (a :num))))))) [7]
          proof
            assume (a:num) = (x:num) [8];
          qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [imp_refl]),8;
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (a :num)) (x :num))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) (s :term)) (t :term)))
             ((((===) :term->term->form) ((v :num->term) (a :num)))
              ((((COND :bool->term->term->term) (F :bool)) (t :term))
               ((v :num->term) (a :num))))))) [9]
          proof
            assume ~((a:num) = (x:num)) [10];
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((===) :term->term->form) ((v :num->term) (a :num)))
               ((v :num->term) (a :num))))) [11]
              by MIZ3_HOL_CONTEXT [""] (MESON_TAC [axiom_eqrefl; add_assum]),10;
          qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [imp_refl]),10,11;
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              ((((COND :bool->term->term->term)
                 ((((=) :num->num->bool) (a :num)) (x :num)))
                (s :term)) ((v :num->term) (a :num))))
             ((((COND :bool->term->term->term)
                ((((=) :num->num->bool) (a :num)) (x :num))) (t :term))
              ((v :num->term) (a :num)))))) [12]
            by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),7,9;
        qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valmod]),12;
        (((!) :(term->bool)->bool)
         (\(a :term).
          ((((==>) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               ((((===) :term->term->form) (s :term)) (t :term)))
              ((((===) :term->term->form)
                (((termsubst :(num->term)->term->term)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (s :term)) (v :num->term))) (a :term)))
               (((termsubst :(num->term)->term->term)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) (t :term)) (v :num->term))) (a :term))))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              ((((===) :term->term->form) (s :term)) (t :term)))
             ((((===) :term->term->form)
               ((Suc :term->term)
                (((termsubst :(num->term)->term->term)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (s :term)) (v :num->term))) (a :term))))
              ((Suc :term->term)
               (((termsubst :(num->term)->term->term)
                 (((((|->) :num->term->(num->term)->num->term)
                    (x :num)) (t :term)) (v :num->term))) (a :term))))))))) [13]
          from MESON_TAC [imp_trans; axiom_funcong];
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((((-->) :form->form->form)
                   ((((===) :term->term->form) (s :term)) (t :term)))
                  ((((===) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (s :term)) (v :num->term)))
                     (a0 :term)))
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a0 :term))))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form) (s :term)) (t :term)))
                 ((((===) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (s :term)) (v :num->term)))
                    (a1 :term)))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   (a1 :term)))))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((===) :term->term->form)
                 ((((++) :term->term->term)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (s :term)) (v :num->term)))
                    (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (s :term)) (v :num->term)))
                   (a1 :term))))
                ((((++) :term->term->term)
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   (a0 :term)))
                 (((termsubst :(num->term)->term->term)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (t :term)) (v :num->term))) (a1 :term))))))))))) [14]
          from MESON_TAC [imp_trans; axiom_funcong; imp_swap; imp_unduplicate];
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((((-->) :form->form->form)
                   ((((===) :term->term->form) (s :term)) (t :term)))
                  ((((===) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (s :term)) (v :num->term)))
                     (a0 :term)))
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a0 :term))))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form) (s :term)) (t :term)))
                 ((((===) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (s :term)) (v :num->term)))
                    (a1 :term)))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   (a1 :term)))))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((===) :term->term->form)
                 ((((**) :term->term->term)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (s :term)) (v :num->term)))
                    (a0 :term)))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (s :term)) (v :num->term)))
                   (a1 :term))))
                ((((**) :term->term->term)
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   (a0 :term)))
                 (((termsubst :(num->term)->term->term)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (t :term)) (v :num->term))) (a1 :term))))))))))) [15]
          from MESON_TAC [imp_trans; axiom_funcong; imp_swap; imp_unduplicate];
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form) (Z :term)) (Z :term)))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(a :num).
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((===) :term->term->form)
                 ((((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (s :term)) (v :num->term)) (a :num)))
                ((((((|->) :num->term->(num->term)->num->term)
                    (x :num)) (t :term)) (v :num->term)) (a :num))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a :term).
              ((((==>) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((((-->) :form->form->form)
                   ((((===) :term->term->form) (s :term)) (t :term)))
                  ((((===) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (s :term)) (v :num->term)))
                     (a :term)))
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a :term))))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form) (s :term)) (t :term)))
                 ((((===) :term->term->form)
                   ((Suc :term->term)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (s :term)) (v :num->term)))
                     (a :term))))
                  ((Suc :term->term)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a :term))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool))
                      ((((-->) :form->form->form)
                        ((((===) :term->term->form) (s :term))
                         (t :term)))
                       ((((===) :term->term->form)
                         (((termsubst :(num->term)->term->term)
                           (((((|->) :num->term->(num->term)->num->term)
                              (x :num)) (s :term)) (v :num->term)))
                          (a0 :term)))
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (t :term)) (v :num->term)))
                         (a0 :term))))))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool))
                     ((((-->) :form->form->form)
                       ((((===) :term->term->form) (s :term))
                        (t :term)))
                      ((((===) :term->term->form)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (s :term)) (v :num->term)))
                         (a1 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a1 :term)))))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   ((((-->) :form->form->form)
                     ((((===) :term->term->form) (s :term)) (t :term)))
                    ((((===) :term->term->form)
                      ((((++) :term->term->term)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (s :term)) (v :num->term)))
                         (a0 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (s :term)) (v :num->term)))
                        (a1 :term))))
                     ((((++) :term->term->term)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a0 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (t :term)) (v :num->term)))
                       (a1 :term))))))))))))
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool))
                     ((((-->) :form->form->form)
                       ((((===) :term->term->form) (s :term))
                        (t :term)))
                      ((((===) :term->term->form)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (s :term)) (v :num->term)))
                         (a0 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a0 :term))))))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    ((((-->) :form->form->form)
                      ((((===) :term->term->form) (s :term)) (t :term)))
                     ((((===) :term->term->form)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (s :term)) (v :num->term)))
                        (a1 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (t :term)) (v :num->term)))
                       (a1 :term)))))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((((-->) :form->form->form)
                    ((((===) :term->term->form) (s :term)) (t :term)))
                   ((((===) :term->term->form)
                     ((((**) :term->term->term)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (s :term)) (v :num->term)))
                        (a0 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (s :term)) (v :num->term)))
                       (a1 :term))))
                    ((((**) :term->term->term)
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (t :term)) (v :num->term)))
                       (a0 :term)))
                     (((termsubst :(num->term)->term->term)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) (t :term)) (v :num->term)))
                      (a1 :term))))))))))))))) [16]
          by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),5,6,13,14,15;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              (((termsubst :(num->term)->term->term)
                (((((|->) :num->term->(num->term)->num->term) (x :num))
                  (s :term)) (v :num->term))) (Z :term)))
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (Z :term))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(a :num).
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) (s :term)) (t :term)))
               ((((===) :term->term->form)
                 (((termsubst :(num->term)->term->term)
                   (((((|->) :num->term->(num->term)->num->term)
                      (x :num)) (s :term)) (v :num->term)))
                  ((V :num->term) (a :num))))
                (((termsubst :(num->term)->term->term)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (t :term)) (v :num->term)))
                 ((V :num->term) (a :num)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a :term).
              ((((==>) :bool->bool->bool)
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((((-->) :form->form->form)
                   ((((===) :term->term->form) (s :term)) (t :term)))
                  ((((===) :term->term->form)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (s :term)) (v :num->term)))
                     (a :term)))
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a :term))))))
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form)
                  ((((===) :term->term->form) (s :term)) (t :term)))
                 ((((===) :term->term->form)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (s :term)) (v :num->term)))
                    ((Suc :term->term) (a :term))))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   ((Suc :term->term) (a :term))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((|--) :(form->bool)->form->bool)
                       (A :form->bool))
                      ((((-->) :form->form->form)
                        ((((===) :term->term->form) (s :term))
                         (t :term)))
                       ((((===) :term->term->form)
                         (((termsubst :(num->term)->term->term)
                           (((((|->) :num->term->(num->term)->num->term)
                              (x :num)) (s :term)) (v :num->term)))
                          (a0 :term)))
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (t :term)) (v :num->term)))
                         (a0 :term))))))
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool))
                     ((((-->) :form->form->form)
                       ((((===) :term->term->form) (s :term))
                        (t :term)))
                      ((((===) :term->term->form)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (s :term)) (v :num->term)))
                         (a1 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a1 :term)))))))
                  ((((|--) :(form->bool)->form->bool) (A :form->bool))
                   ((((-->) :form->form->form)
                     ((((===) :term->term->form) (s :term)) (t :term)))
                    ((((===) :term->term->form)
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (s :term)) (v :num->term)))
                       ((((++) :term->term->term) (a0 :term))
                        (a1 :term))))
                     (((termsubst :(num->term)->term->term)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) (t :term)) (v :num->term)))
                      ((((++) :term->term->term) (a0 :term))
                       (a1 :term))))))))))))
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((|--) :(form->bool)->form->bool)
                      (A :form->bool))
                     ((((-->) :form->form->form)
                       ((((===) :term->term->form) (s :term))
                        (t :term)))
                      ((((===) :term->term->form)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (s :term)) (v :num->term)))
                         (a0 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a0 :term))))))
                   ((((|--) :(form->bool)->form->bool) (A :form->bool))
                    ((((-->) :form->form->form)
                      ((((===) :term->term->form) (s :term)) (t :term)))
                     ((((===) :term->term->form)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (s :term)) (v :num->term)))
                        (a1 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (t :term)) (v :num->term)))
                       (a1 :term)))))))
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((((-->) :form->form->form)
                    ((((===) :term->term->form) (s :term)) (t :term)))
                   ((((===) :term->term->form)
                     (((termsubst :(num->term)->term->term)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) (s :term)) (v :num->term)))
                      ((((**) :term->term->term) (a0 :term))
                       (a1 :term))))
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (t :term)) (v :num->term)))
                     ((((**) :term->term->term) (a0 :term)) (a1 :term))))))))))))))) [17]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termsubst]),16;
      qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),17;
    qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let icongruence = Miz3_inline.prove
 (`!A x s t tm.
     A |-- s === t --> termsubst (x |=> s) tm === termsubst (x |=> t) tm`,
  ("@binding:Arithmetic/derived.ml:309:4:icongruence:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(term->bool)->bool)
         (\(tm :term).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((===) :term->term->form)
              (((termsubst :(num->term)->term->term)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (tm :term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (tm :term))))))))))))))) [1] by REWRITE_TAC [assign; icongruence_general];
|miz}));;

let icongruence_var = Miz3_inline.prove
 (`!A x t tm.
     A |-- V x === t --> tm === termsubst (x |=> t) tm`,
  ("@binding:Arithmetic/derived.ml:314:4:icongruence_var:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(tm :term).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (x :num)))
            (t :term)))
          ((((===) :term->term->form) (tm :term))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (tm :term))))))))))))) [1] by MESON_TAC [icongruence; TERMSUBST_TRIV; ASSIGN_TRIV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First-order rules.                                                        *)
(* ------------------------------------------------------------------------- *)

let gen_right = Miz3_inline.prove
 (`!A x p q. ~(x IN FV(p)) /\ A |-- p --> q
             ==> A |-- p --> !!x q`,
  ("@binding:Arithmetic/derived.ml:323:4:gen_right:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool) (p :form)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form)) (q :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form))
           (((!! :num->form->form) (x :num)) (q :form))))))))))))) [1] by MESON_TAC [axiom_allimp; modusponens; gen; imp_trans; axiom_impall];
|miz}));;

let genimp = Miz3_inline.prove
 (`!x p q. A |-- p --> q ==> A |-- (!!x p) --> (!!x q)`,
  ("@binding:Arithmetic/derived.ml:328:4:genimp:0", {miz|parameter A be form->bool;
(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((!! :num->form->form) (x :num)) (p :form)))
         (((!! :num->form->form) (x :num)) (q :form))))))))))) [1] by MESON_TAC [modusponens; axiom_allimp; gen];
|miz}));;

let eximp = Miz3_inline.prove
 (`!x p q. A |-- p --> q ==> A |-- (??x p) --> (??x q)`,
  ("@binding:Arithmetic/derived.ml:332:4:eximp:0", {miz|parameter A be form->bool;
(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((?? :num->form->form) (x :num)) (p :form)))
         (((?? :num->form->form) (x :num)) (q :form))))))))))) [1] by MESON_TAC
  [contrapos; genimp; contrapos; imp_trans; iff_imp1; iff_imp2; axiom_exists];
|miz}));;

let exists_imp = Miz3_inline.prove
 (`!A x p q. A |-- ??x (p --> q) /\ ~(x IN FV(q)) ==> A |-- (!!x p) --> q`,
  ("@binding:Arithmetic/derived.ml:337:4:exists_imp:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (((?? :num->form->form) (x :num))
              ((((-->) :form->form->form) (p :form)) (q :form)))))
           (((~) :bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FV :form->num->bool) (q :form))))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form))) (q :form)))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool) (q :form)))))
           ((((==>) :bool->bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (((?? :num->form->form) (x :num))
               ((((-->) :form->form->form) (p :form)) (q :form)))))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               (((!! :num->form->form) (x :num)) (p :form))) (q :form))))))))))))) [2]
  proof
    let A be form->bool;
    let x be num;
    let p q be form;
    assume ~((x:num) IN (FV:form->num->bool) (q:form)) [3];
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (((?? :num->form->form) (x :num))
             ((((-->) :form->form->form) (p :form)) (q :form)))) [4];
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       ((((-->) :form->form->form) (q :form)) (False :form)))
      ((((-->) :form->form->form) (p :form))
       ((Not :form->form)
        ((((-->) :form->form->form) (p :form)) (q :form)))))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [iff_imp2; axiom_not; imp_trans2; imp_truefalse]),4,3;
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (x :num))
        ((FV :form->num->bool)
         ((((-->) :form->form->form) (q :form)) (False :form))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((((-->) :form->form->form) (q :form)) (False :form)))
       ((((-->) :form->form->form) (p :form))
        ((Not :form->form)
         ((((-->) :form->form->form) (p :form)) (q :form))))))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [FV; IN_UNION; NOT_IN_EMPTY]),4,3,5;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       ((((-->) :form->form->form) (q :form)) (False :form)))
      (((!! :num->form->form) (x :num))
       ((((-->) :form->form->form) (p :form))
        ((Not :form->form)
         ((((-->) :form->form->form) (p :form)) (q :form))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC gen_right),4,3,6;
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (q :form)) (False :form)))
        (((!! :num->form->form) (x :num))
         ((((-->) :form->form->form) (p :form))
          ((Not :form->form)
           ((((-->) :form->form->form) (p :form)) (q :form))))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((!! :num->form->form) (x :num)) (p :form))) (q :form)))) [8]
    proof
      assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((-->) :form->form->form) (q :form)) (False :form)))
               (((!! :num->form->form) (x :num))
                ((((-->) :form->form->form) (p :form))
                 ((Not :form->form)
                  ((((-->) :form->form->form) (p :form)) (q :form))))))) [9];
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((-->) :form->form->form) (q :form)) (False :form)))
        ((((-->) :form->form->form)
          (((!! :num->form->form) (x :num)) (p :form)))
         (((!! :num->form->form) (x :num))
          ((Not :form->form)
           ((((-->) :form->form->form) (p :form)) (q :form))))))) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [imp_trans; axiom_allimp]),4,3,9;
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form) (q :form)) (False :form)))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((!! :num->form->form) (x :num))
            ((Not :form->form)
             ((((-->) :form->form->form) (p :form)) (q :form))))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((!! :num->form->form) (x :num)) (p :form))) (q :form)))) [11]
      proof
        assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((-->) :form->form->form)
                  ((((-->) :form->form->form) (q :form)) (False :form)))
                 ((((-->) :form->form->form)
                   (((!! :num->form->form) (x :num)) (p :form)))
                  (((!! :num->form->form) (x :num))
                   ((Not :form->form)
                    ((((-->) :form->form->form) (p :form)) (q :form))))))) [12];
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((-->) :form->form->form)
             ((((-->) :form->form->form) (q :form)) (False :form)))
            (((!! :num->form->form) (x :num))
             ((Not :form->form)
              ((((-->) :form->form->form) (p :form)) (q :form))))))
          ((((-->) :form->form->form)
            ((((-->) :form->form->form) (q :form)) (False :form)))
           (False :form)))) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [modusponens; iff_imp1; axiom_exists; axiom_not; imp_trans_th]),4,3,9,12;
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((-->) :form->form->form)
               ((((-->) :form->form->form) (q :form)) (False :form)))
              (((!! :num->form->form) (x :num))
               ((Not :form->form)
                ((((-->) :form->form->form) (p :form)) (q :form))))))
            ((((-->) :form->form->form)
              ((((-->) :form->form->form) (q :form)) (False :form)))
             (False :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form))) (q :form)))) [14]
        proof
          assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((((-->) :form->form->form)
                    ((((-->) :form->form->form)
                      ((((-->) :form->form->form) (q :form))
                       (False :form)))
                     (((!! :num->form->form) (x :num))
                      ((Not :form->form)
                       ((((-->) :form->form->form) (p :form))
                        (q :form))))))
                   ((((-->) :form->form->form)
                     ((((-->) :form->form->form) (q :form))
                      (False :form))) (False :form)))) [15];
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             (((!! :num->form->form) (x :num)) (p :form))) (q :form))) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [imp_trans; imp_swap; axiom_doubleneg]),4,3,9,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,9,12,15,16;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (x :num)) (p :form))) (q :form))) [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "A |-- ((q --> False) --> !!x (Not(p --> q)))\n                      --> (q --> False) --> False")
  ASSUME_TAC),4,3,9,12,13,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),4,3,9,12,17;
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((!! :num->form->form) (x :num)) (p :form))) (q :form))) [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "A |-- (q --> False) --> !!x p --> !!x (Not(p --> q))")
  ASSUME_TAC),4,3,9,10,11;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),4,3,9,18;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "A |-- (q --> False) --> !!x (p --> Not(p --> q))")
  ASSUME_TAC),4,3,7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let subspec = Miz3_inline.prove
 (`!A x t p q. ~(x IN FVT(t)) /\ ~(x IN FV(q)) /\ A |-- V x === t --> p --> q
               ==> A |-- (!!x p) --> q`,
  ("@binding:Arithmetic/derived.ml:356:4:subspec:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FVT :term->num->bool) (t :term)))))
             ((((/\) :bool->bool->bool)
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool) (q :form)))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form)
                 ((((===) :term->term->form) ((V :num->term) (x :num)))
                  (t :term)))
                ((((-->) :form->form->form) (p :form)) (q :form)))))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              (((!! :num->form->form) (x :num)) (p :form))) (q :form)))))))))))))) [1] by MESON_TAC [exists_imp; modusponens; eximp; axiom_existseq];
|miz}));;

let subalpha = Miz3_inline.prove
 (`!A x y p q. ((x = y) \/ ~(x IN FV(q)) /\ ~(y IN FV(p))) /\
               A |-- V x === V y --> p --> q
               ==> A |-- (!!x p) --> (!!y q)`,
  ("@binding:Arithmetic/derived.ml:361:4:subalpha:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(y :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((\/) :bool->bool->bool)
                ((((=) :num->num->bool) (x :num)) (y :num)))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((FV :form->num->bool) (q :form)))))
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (y :num))
                  ((FV :form->num->bool) (p :form)))))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) ((V :num->term) (x :num)))
                 ((V :num->term) (y :num))))
               ((((-->) :form->form->form) (p :form)) (q :form))))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              (((!! :num->form->form) (x :num)) (p :form)))
             (((!! :num->form->form) (y :num)) (q :form))))))))))))))) [1]
proof
  let A be form->bool;
  let x y be num;
  let p q be form;
  ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool) (x :num)) (y :num)))
   ((((==>) :bool->bool->bool)
     ((((/\) :bool->bool->bool)
       ((((\/) :bool->bool->bool)
         ((((=) :num->num->bool) (x :num)) (y :num)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (q :form)))))
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((FV :form->num->bool) (p :form)))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (y :num))))
        ((((-->) :form->form->form) (p :form)) (q :form))))))
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((!! :num->form->form) (x :num)) (p :form)))
      (((!! :num->form->form) (y :num)) (q :form)))))) [2]
  proof
    assume (x:num) = (y:num) [3];
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (y :num)))
          ((V :num->term) (y :num))))
        ((((-->) :form->form->form) (p :form)) (q :form)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((!! :num->form->form) (y :num)) (p :form)))
       (((!! :num->form->form) (y :num)) (q :form))))) [4]
    proof
      assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) ((V :num->term) (y :num)))
                 ((V :num->term) (y :num))))
               ((((-->) :form->form->form) (p :form)) (q :form)))) [5];
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((!! :num->form->form) (y :num)) (p :form)))
        (((!! :num->form->form) (y :num)) (q :form)))) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [genimp; modusponens; axiom_eqrefl]),5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,4;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool) ((((=) :num->num->bool) (x :num)) (y :num))))
   ((((==>) :bool->bool->bool)
     ((((/\) :bool->bool->bool)
       ((((\/) :bool->bool->bool)
         ((((=) :num->num->bool) (x :num)) (y :num)))
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (q :form)))))
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((FV :form->num->bool) (p :form)))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (y :num))))
        ((((-->) :form->form->form) (p :form)) (q :form))))))
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((!! :num->form->form) (x :num)) (p :form)))
      (((!! :num->form->form) (y :num)) (q :form)))))) [7]
  proof
    assume ~((x:num) = (y:num)) [8];
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          ((V :num->term) (y :num))))
        ((((-->) :form->form->form) (p :form)) (q :form)))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((IN) :num->(num->bool)->bool) (y :num))
         ((FV :form->num->bool) (p :form)))))
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FV :form->num->bool) (q :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((!! :num->form->form) (x :num)) (p :form)))
         (((!! :num->form->form) (y :num)) (q :form))))))) [9]
    proof
      assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form)
                ((((===) :term->term->form) ((V :num->term) (x :num)))
                 ((V :num->term) (y :num))))
               ((((-->) :form->form->form) (p :form)) (q :form)))) [10];
      assume ~((y:num) IN (FV:form->num->bool) (p:form)) [11];
      assume ~((x:num) IN (FV:form->num->bool) (q:form)) [12];
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) ((V :num->term) (y :num))))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FV :form->num->bool) (q :form)))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (x :num)))
            ((V :num->term) (y :num))))
          ((((-->) :form->form->form) (p :form)) (q :form)))))) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [FVT; IN_SING]),8,12,11,10;
      (((?) :(term->bool)->bool)
       (\(t :term).
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (t :term)))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FV :form->num->bool) (q :form)))))
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) ((V :num->term) (x :num)))
              (t :term)))
            ((((-->) :form->form->form) (p :form)) (q :form)))))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "V y")),8,12,11,10,13;
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((!! :num->form->form) (x :num)) (p :form))) (q :form))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC subspec),8,12,11,10,14;
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (y :num))
          ((FV :form->num->bool)
           (((!! :num->form->form) (x :num)) (p :form))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((!! :num->form->form) (x :num)) (p :form))) (q :form)))) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FV; IN_DELETE]),8,12,11,10,15;
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((!! :num->form->form) (x :num)) (p :form)))
        (((!! :num->form->form) (y :num)) (q :form)))) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC gen_right),8,12,11,10,16;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),8,12,11,10,17;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool) (q :form)))))
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (y :num))
           ((FV :form->num->bool) (p :form))))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          ((((===) :term->term->form) ((V :num->term) (x :num)))
           ((V :num->term) (y :num))))
         ((((-->) :form->form->form) (p :form)) (q :form))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((!! :num->form->form) (x :num)) (p :form)))
       (((!! :num->form->form) (y :num)) (q :form))))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),8,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),8,18;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = y:num")),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We'll perform induction on this measure.                                  *)
(* ------------------------------------------------------------------------- *)

let complexity = new_recursive_definition form_RECURSION
  `(complexity False = 1) /\
   (complexity True = 1) /\
   (!s t. complexity (s === t) = 1) /\
   (!s t. complexity (s << t) = 1) /\
   (!s t. complexity (s <<= t) = 1) /\
   (!p. complexity (Not p) = complexity p + 3) /\
   (!p q. complexity (p && q) = complexity p + complexity q + 6) /\
   (!p q. complexity (p || q) = complexity p + complexity q + 16) /\
   (!p q. complexity (p --> q) = complexity p + complexity q + 1) /\
   (!p q. complexity (p <-> q) = 2 * (complexity p + complexity q) + 9) /\
   (!x p. complexity (!!x p) = complexity p + 1) /\
   (!x p. complexity (??x p) = complexity p + 8)`;;

let COMPLEXITY_FORMSUBST = Miz3_inline.prove
 (`!p i. complexity(formsubst i p) = complexity p`,
  ("@binding:Arithmetic/derived.ml:392:4:COMPLEXITY_FORMSUBST:0", {miz|!(p:form) (i:num->term).
    (complexity:form->num)
    ((formsubst:(num->term)->form->form) (i:num->term) (p:form)) =
    (complexity:form->num) (p:form) [1]
proof
  ((((/\) :bool->bool->bool)
    (((!) :((num->term)->bool)->bool)
     (\(i :num->term).
      ((((=) :num->num->bool)
        ((complexity :form->num)
         (((formsubst :(num->term)->form->form) (i :num->term))
          (False :form)))) ((complexity :form->num) (False :form))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->term)->bool)->bool)
      (\(i :num->term).
       ((((=) :num->num->bool)
         ((complexity :form->num)
          (((formsubst :(num->term)->form->form) (i :num->term))
           (True :form)))) ((complexity :form->num) (True :form))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :((num->term)->bool)->bool)
           (\(i :num->term).
            ((((=) :num->num->bool)
              ((complexity :form->num)
               (((formsubst :(num->term)->form->form) (i :num->term))
                ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
             ((complexity :form->num)
              ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :((num->term)->bool)->bool)
            (\(i :num->term).
             ((((=) :num->num->bool)
               ((complexity :form->num)
                (((formsubst :(num->term)->form->form) (i :num->term))
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
              ((complexity :form->num)
               ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              ((((=) :num->num->bool)
                ((complexity :form->num)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))
               ((complexity :form->num)
                ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :((num->term)->bool)->bool)
              (\(i :num->term).
               ((((=) :num->num->bool)
                 ((complexity :form->num)
                  (((formsubst :(num->term)->form->form)
                    (i :num->term)) (a :form))))
                ((complexity :form->num) (a :form))))))
            (((!) :((num->term)->bool)->bool)
             (\(i :num->term).
              ((((=) :num->num->bool)
                ((complexity :form->num)
                 (((formsubst :(num->term)->form->form) (i :num->term))
                  ((Not :form->form) (a :form)))))
               ((complexity :form->num) ((Not :form->form) (a :form))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    ((((=) :num->num->bool)
                      ((complexity :form->num)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a0 :form))))
                     ((complexity :form->num) (a0 :form))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   ((((=) :num->num->bool)
                     ((complexity :form->num)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term)) (a1 :form))))
                    ((complexity :form->num) (a1 :form)))))))
               (((!) :((num->term)->bool)->bool)
                (\(i :num->term).
                 ((((=) :num->num->bool)
                   ((complexity :form->num)
                    (((formsubst :(num->term)->form->form)
                      (i :num->term))
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))
                  ((complexity :form->num)
                   ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     ((((=) :num->num->bool)
                       ((complexity :form->num)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a0 :form))))
                      ((complexity :form->num) (a0 :form))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    ((((=) :num->num->bool)
                      ((complexity :form->num)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term)) (a1 :form))))
                     ((complexity :form->num) (a1 :form)))))))
                (((!) :((num->term)->bool)->bool)
                 (\(i :num->term).
                  ((((=) :num->num->bool)
                    ((complexity :form->num)
                     (((formsubst :(num->term)->form->form)
                       (i :num->term))
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))))
                   ((complexity :form->num)
                    ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      ((((=) :num->num->bool)
                        ((complexity :form->num)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a0 :form))))
                       ((complexity :form->num) (a0 :form))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     ((((=) :num->num->bool)
                       ((complexity :form->num)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      ((complexity :form->num) (a1 :form)))))))
                 (((!) :((num->term)->bool)->bool)
                  (\(i :num->term).
                   ((((=) :num->num->bool)
                     ((complexity :form->num)
                      (((formsubst :(num->term)->form->form)
                        (i :num->term))
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))))
                    ((complexity :form->num)
                     ((((-->) :form->form->form) (a0 :form))
                      (a1 :form))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :((num->term)->bool)->bool)
                      (\(i :num->term).
                       ((((=) :num->num->bool)
                         ((complexity :form->num)
                          (((formsubst :(num->term)->form->form)
                            (i :num->term)) (a0 :form))))
                        ((complexity :form->num) (a0 :form))))))
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      ((((=) :num->num->bool)
                        ((complexity :form->num)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))
                       ((complexity :form->num) (a1 :form)))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    ((((=) :num->num->bool)
                      ((complexity :form->num)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term))
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))))
                     ((complexity :form->num)
                      ((((<->) :form->form->form) (a0 :form))
                       (a1 :form))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :((num->term)->bool)->bool)
                     (\(i :num->term).
                      ((((=) :num->num->bool)
                        ((complexity :form->num)
                         (((formsubst :(num->term)->form->form)
                           (i :num->term)) (a1 :form))))
                       ((complexity :form->num) (a1 :form))))))
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     ((((=) :num->num->bool)
                       ((complexity :form->num)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term))
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))))
                      ((complexity :form->num)
                       (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->term)->bool)->bool)
                    (\(i :num->term).
                     ((((=) :num->num->bool)
                       ((complexity :form->num)
                        (((formsubst :(num->term)->form->form)
                          (i :num->term)) (a1 :form))))
                      ((complexity :form->num) (a1 :form))))))
                  (((!) :((num->term)->bool)->bool)
                   (\(i :num->term).
                    ((((=) :num->num->bool)
                      ((complexity :form->num)
                       (((formsubst :(num->term)->form->form)
                         (i :num->term))
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))))
                     ((complexity :form->num)
                      (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))))) [2]
    by SIMP_TAC [formsubst; complexity; LET_DEF; LET_END_DEF];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),2;
|miz}));;

let isubst_general = Miz3_inline.prove
 (`!A p x v s t. A |-- s === t
                       --> formsubst ((x |-> s) v) p
                           --> formsubst ((x |-> t) v) p`,
  ("@binding:Arithmetic/derived.ml:397:4:isubst_general:0", {miz|!A p x v s t.
    A |--
    s === t --> formsubst ((x |-> s) v) p --> formsubst ((x |-> t) v) p [1]
proof
  let A be form->bool;
  !p x v s t.
      A |--
      s === t -->
      formsubst ((x |-> s) v) p -->
      formsubst ((x |-> t) v) p [2]
  proof
    let p be form;
    (!p'.
    complexity p' < complexity p
    ==> (!x v s t.
        A |--
        s === t -->
        formsubst ((x |-> s) v) p' -->
        formsubst ((x |-> t) v) p'))
    ==> (!x v s t.
    A |--
    s === t --> formsubst ((x |-> s) v) p --> formsubst ((x |-> t) v) p) [3]
    proof
      assume !p'.
                 complexity p' < complexity p
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p') [4];
      (!p'.
           complexity p' < 1
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p' -->
                    formsubst ((x |-> t) v) p'))
      ==> (!s t. A |-- s === t --> False --> False) [5]
        from MESON_TAC [imp_refl; add_assum];
      (!p'.
           complexity p' < 1
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p' -->
                    formsubst ((x |-> t) v) p'))
      ==> (!s t. A |-- s === t --> True --> True) [6]
        from MESON_TAC [imp_refl; add_assum];
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!x v s t.
                        A |--
                        s === t -->
                        formsubst ((x |-> s) v) p' -->
                        formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   termsubst ((x |-> s) v) a0 ===
                   termsubst ((x |-> s) v) a1 -->
                   termsubst ((x |-> t) v) a0 ===
                   termsubst ((x |-> t) v) a1) [7]
        from MESON_TAC [imp_trans_chain_2; axiom_predcong; icongruence_general];
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!x v s t.
                        A |--
                        s === t -->
                        formsubst ((x |-> s) v) p' -->
                        formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   termsubst ((x |-> s) v) a0 <<
                   termsubst ((x |-> s) v) a1 -->
                   termsubst ((x |-> t) v) a0 <<
                   termsubst ((x |-> t) v) a1) [8]
        from MESON_TAC [imp_trans_chain_2; axiom_predcong; icongruence_general];
      !a0 a1.
          (!p'.
               complexity p' < 1
               ==> (!x v s t.
                        A |--
                        s === t -->
                        formsubst ((x |-> s) v) p' -->
                        formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   termsubst ((x |-> s) v) a0 <<=
                   termsubst ((x |-> s) v) a1 -->
                   termsubst ((x |-> t) v) a0 <<=
                   termsubst ((x |-> t) v) a1) [9]
        from MESON_TAC [imp_trans_chain_2; axiom_predcong; icongruence_general];
      !p.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p))
          ==> (!p'.
                   complexity p' < complexity p + 3
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   Not (formsubst ((x |-> s) v) p) -->
                   Not (formsubst ((x |-> t) v) p)) [10]
      proof
        let p be form;
        complexity p + 1 + 1 < complexity p + 3 [11] from ARITH_TAC;
        (!x v s t.
             A |--
             s === t -->
             (formsubst ((x |-> s) v) p --> False) -->
             formsubst ((x |-> t) v) p -->
             False)
        ==> (!x v s t.
                 A |--
                 s === t -->
                 Not (formsubst ((x |-> s) v) p) -->
                 Not (formsubst ((x |-> t) v) p)) [12]
          from MESON_TAC [axiom_not; iff_imp1; iff_imp2; imp_swap; imp_trans; imp_trans2];
        (!x v s t.
             A |--
             s === t -->
             formsubst ((x |-> s) v) (p --> False) -->
             formsubst ((x |-> t) v) (p --> False))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 Not (formsubst ((x |-> s) v) p) -->
                 Not (formsubst ((x |-> t) v) p)) [13]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),12;
        (complexity p + 1 + 1 < complexity p + 3
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) (p --> False) -->
                  formsubst ((x |-> t) v) (p --> False)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 Not (formsubst ((x |-> s) v) p) -->
                 Not (formsubst ((x |-> t) v) p)) [14]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),11,13;
        (complexity (p --> False) < complexity p + 3
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) (p --> False) -->
                  formsubst ((x |-> t) v) (p --> False)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 Not (formsubst ((x |-> s) v) p) -->
                 Not (formsubst ((x |-> t) v) p)) [15]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complexity]),14;
        (!p'.
             complexity p' < complexity p + 3
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 Not (formsubst ((x |-> s) v) p) -->
                 Not (formsubst ((x |-> t) v) p)) [16]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p --> False")))),15;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),16;
      !a.
          ((!p'.
                complexity p' < complexity a
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a -->
                    formsubst ((x |-> t) v) a))
          ==> (!p'.
                   complexity p' < complexity a + 3
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   Not (formsubst ((x |-> s) v) a) -->
                   Not (formsubst ((x |-> t) v) a)) [17]
        by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:form")),10;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p)) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) q -->
                    formsubst ((x |-> t) v) q))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 6
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   formsubst ((x |-> s) v) p &&
                   formsubst ((x |-> s) v) q -->
                   formsubst ((x |-> t) v) p &&
                   formsubst ((x |-> t) v) q) [18]
      proof
        let p q be form;
        (complexity p + (complexity q + 1 + 1) + 1) + 1 + 1 <
        complexity p + complexity q + 6 [19] from ARITH_TAC;
        (!x v s t.
             A |--
             s === t -->
             ((formsubst ((x |-> s) v) p -->
               formsubst ((x |-> s) v) q -->
               False) -->
              False) -->
             (formsubst ((x |-> t) v) p -->
              formsubst ((x |-> t) v) q -->
              False) -->
             False)
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p && formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p && formsubst ((x |-> t) v) q) [20]
          from MESON_TAC [axiom_and; iff_imp1; iff_imp2; imp_swap; imp_trans; imp_trans2];
        (!x v s t.
             A |--
             s === t -->
             formsubst ((x |-> s) v) ((p --> q --> False) --> False) -->
             formsubst ((x |-> t) v) ((p --> q --> False) --> False))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p && formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p && formsubst ((x |-> t) v) q) [21]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),20;
        ((complexity p + (complexity q + 1 + 1) + 1) + 1 + 1 <
         complexity p + complexity q + 6
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v)
                  ((p --> q --> False) --> False) -->
                  formsubst ((x |-> t) v)
                  ((p --> q --> False) --> False)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p && formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p && formsubst ((x |-> t) v) q) [22]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),19,21;
        (complexity ((p --> q --> False) --> False) <
         complexity p + complexity q + 6
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v)
                  ((p --> q --> False) --> False) -->
                  formsubst ((x |-> t) v)
                  ((p --> q --> False) --> False)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p && formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p && formsubst ((x |-> t) v) q) [23]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complexity]),22;
        (!p'.
             complexity p' < complexity p + complexity q + 6
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p && formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p && formsubst ((x |-> t) v) q) [24]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(p --> q --> False) --> False")))),23;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),24;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 -->
                    formsubst ((x |-> t) v) a0)) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 6
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   formsubst ((x |-> s) v) a0 &&
                   formsubst ((x |-> s) v) a1 -->
                   formsubst ((x |-> t) v) a0 &&
                   formsubst ((x |-> t) v) a1) [25]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),18;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p)) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) q -->
                    formsubst ((x |-> t) v) q))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 16
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   formsubst ((x |-> s) v) p ||
                   formsubst ((x |-> s) v) q -->
                   formsubst ((x |-> t) v) p ||
                   formsubst ((x |-> t) v) q) [26]
      proof
        let p q be form;
        ((complexity p + 3) + (complexity q + 3) + 6) + 3 <
        complexity p + complexity q + 16 [27] from ARITH_TAC;
        (!x v s t.
             A |--
             s === t -->
             Not
             (Not (formsubst ((x |-> s) v) p) &&
              Not (formsubst ((x |-> s) v) q)) -->
             Not
             (Not (formsubst ((x |-> t) v) p) &&
              Not (formsubst ((x |-> t) v) q)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p || formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p || formsubst ((x |-> t) v) q) [28]
          from MESON_TAC [axiom_or; iff_imp1; iff_imp2; imp_swap; imp_trans; imp_trans2];
        (!x v s t.
             A |--
             s === t -->
             formsubst ((x |-> s) v) (Not (Not p && Not q)) -->
             formsubst ((x |-> t) v) (Not (Not p && Not q)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p || formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p || formsubst ((x |-> t) v) q) [29]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),28;
        (((complexity p + 3) + (complexity q + 3) + 6) + 3 <
         complexity p + complexity q + 16
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) (Not (Not p && Not q)) -->
                  formsubst ((x |-> t) v) (Not (Not p && Not q))))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p || formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p || formsubst ((x |-> t) v) q) [30]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),27,29;
        (complexity (Not (Not p && Not q)) <
         complexity p + complexity q + 16
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) (Not (Not p && Not q)) -->
                  formsubst ((x |-> t) v) (Not (Not p && Not q))))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p || formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p || formsubst ((x |-> t) v) q) [31]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complexity]),30;
        (!p'.
             complexity p' < complexity p + complexity q + 16
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p || formsubst ((x |-> s) v) q -->
                 formsubst ((x |-> t) v) p || formsubst ((x |-> t) v) q) [32]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Not(Not p && Not q)")))),31;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),32;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 -->
                    formsubst ((x |-> t) v) a0)) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 16
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   formsubst ((x |-> s) v) a0 ||
                   formsubst ((x |-> s) v) a1 -->
                   formsubst ((x |-> t) v) a0 ||
                   formsubst ((x |-> t) v) a1) [33]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),26;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p)) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) q -->
                    formsubst ((x |-> t) v) q))
          ==> (!p'.
                   complexity p' < complexity p + complexity q + 1
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> s) v) q) -->
                   formsubst ((x |-> t) v) p -->
                   formsubst ((x |-> t) v) q) [34]
      proof
        let p q be form;
        (!x v s t.
             A |--
             s === t -->
             formsubst ((x |-> s) v) q -->
             formsubst ((x |-> t) v) q)
        ==> (!x v s t.
                 A |--
                 s === t -->
                 formsubst ((x |-> s) v) p -->
                 formsubst ((x |-> t) v) p)
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p -->
                  formsubst ((x |-> s) v) q) -->
                 formsubst ((x |-> t) v) p -->
                 formsubst ((x |-> t) v) q) [35]
          from MESON_TAC [imp_mono_th; eq_sym; imp_trans; imp_trans_chain_2];
        (complexity q < complexity p + complexity q + 1
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) q -->
                  formsubst ((x |-> t) v) q))
        ==> (complexity p < complexity p + complexity q + 1
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p -->
                      formsubst ((x |-> t) v) p))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p -->
                  formsubst ((x |-> s) v) q) -->
                 formsubst ((x |-> t) v) p -->
                 formsubst ((x |-> t) v) q) [36]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "p < p + q + 1 /\\ q < p + q + 1")]),35;
        (!p'.
             complexity p' < complexity p + complexity q + 1
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p -->
                  formsubst ((x |-> s) v) q) -->
                 formsubst ((x |-> t) v) p -->
                 formsubst ((x |-> t) v) q) [37] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "p:form") th))
       (MP_TAC (SPEC (parse_term "q:form") th)))),36;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),37;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 -->
                    formsubst ((x |-> t) v) a0)) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' < complexity a0 + complexity a1 + 1
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (formsubst ((x |-> s) v) a0 -->
                    formsubst ((x |-> s) v) a1) -->
                   formsubst ((x |-> t) v) a0 -->
                   formsubst ((x |-> t) v) a1) [38]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),34;
      !p q.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p)) /\
          ((!p'.
                complexity p' < complexity q
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) q -->
                    formsubst ((x |-> t) v) q))
          ==> (!p'.
                   complexity p' <
                   2 * (complexity p + complexity q) + 9
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (formsubst ((x |-> s) v) p <->
                    formsubst ((x |-> s) v) q) -->
                   (formsubst ((x |-> t) v) p <->
                    formsubst ((x |-> t) v) q)) [39]
      proof
        let p q be form;
        (complexity p + complexity q + 1) +
        (complexity q + complexity p + 1) +
        6 <
        2 * (complexity p + complexity q) + 9 [40] from ARITH_TAC;
        (!x v s t.
             A |--
             s === t -->
             (formsubst ((x |-> s) v) p --> formsubst ((x |-> s) v) q) &&
             (formsubst ((x |-> s) v) q --> formsubst ((x |-> s) v) p) -->
             (formsubst ((x |-> t) v) p --> formsubst ((x |-> t) v) q) &&
             (formsubst ((x |-> t) v) q --> formsubst ((x |-> t) v) p))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p <->
                  formsubst ((x |-> s) v) q) -->
                 (formsubst ((x |-> t) v) p <->
                  formsubst ((x |-> t) v) q)) [41]
          from MESON_TAC [iff_def; iff_imp1; iff_imp2; imp_swap; imp_trans; imp_trans2];
        (!x v s t.
             A |--
             s === t -->
             formsubst ((x |-> s) v) ((p --> q) && (q --> p)) -->
             formsubst ((x |-> t) v) ((p --> q) && (q --> p)))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p <->
                  formsubst ((x |-> s) v) q) -->
                 (formsubst ((x |-> t) v) p <->
                  formsubst ((x |-> t) v) q)) [42]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),41;
        ((complexity p + complexity q + 1) +
         (complexity q + complexity p + 1) +
         6 <
         2 * (complexity p + complexity q) + 9
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) ((p --> q) && (q --> p)) -->
                  formsubst ((x |-> t) v) ((p --> q) && (q --> p))))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p <->
                  formsubst ((x |-> s) v) q) -->
                 (formsubst ((x |-> t) v) p <->
                  formsubst ((x |-> t) v) q)) [43]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),40,42;
        (complexity ((p --> q) && (q --> p)) <
         2 * (complexity p + complexity q) + 9
         ==> (!x v s t.
                  A |--
                  s === t -->
                  formsubst ((x |-> s) v) ((p --> q) && (q --> p)) -->
                  formsubst ((x |-> t) v) ((p --> q) && (q --> p))))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p <->
                  formsubst ((x |-> s) v) q) -->
                 (formsubst ((x |-> t) v) p <->
                  formsubst ((x |-> t) v) q)) [44]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complexity]),43;
        (!p'.
             complexity p' < 2 * (complexity p + complexity q) + 9
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (formsubst ((x |-> s) v) p <->
                  formsubst ((x |-> s) v) q) -->
                 (formsubst ((x |-> t) v) p <->
                  formsubst ((x |-> t) v) q)) [45]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(p --> q) && (q --> p)")))),44;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),45;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a0
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 -->
                    formsubst ((x |-> t) v) a0)) /\
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' <
                   2 * (complexity a0 + complexity a1) + 9
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (formsubst ((x |-> s) v) a0 <->
                    formsubst ((x |-> s) v) a1) -->
                   (formsubst ((x |-> t) v) a0 <->
                    formsubst ((x |-> t) v) a1)) [46]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:form"; parse_term "q:form"]),39;
      !p u.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p))
          ==> (!p'.
                   complexity p' < complexity p + 1
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (let z =
                        (if ?y.
                                y IN FV (!! u p) /\
                                u IN FVT ((x |-> s) v y)
                         then VARIANT
                              (FV
                              (formsubst ((u |-> V u) ((x |-> s) v)) p))
                         else u) in
                    !! z (formsubst ((u |-> V z) ((x |-> s) v)) p)) -->
                   (let z =
                        (if ?y.
                                y IN FV (!! u p) /\
                                u IN FVT ((x |-> t) v y)
                         then VARIANT
                              (FV
                              (formsubst ((u |-> V u) ((x |-> t) v)) p))
                         else u) in
                    !! z (formsubst ((u |-> V z) ((x |-> t) v)) p))) [47]
      proof
        let p be form;
        let u be num;
        (!p'.
             complexity p' <= complexity p
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (!! u p) /\
                              u IN FVT ((x |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((u |-> V u) ((x |-> s) v)) p))
                       else u) in
                  !! z (formsubst ((u |-> V z) ((x |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (!! u p) /\
                              u IN FVT ((x |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((u |-> V u) ((x |-> t) v)) p))
                       else u) in
                  !! z (formsubst ((u |-> V z) ((x |-> t) v)) p))) [48]
        proof
          assume !p'.
                     complexity p' <= complexity p
                     ==> (!x v s t.
                              A |--
                              s === t -->
                              formsubst ((x |-> s) v) p' -->
                              formsubst ((x |-> t) v) p') [49];
          !s t v i.
              A |--
              s === t -->
              (let z =
                   (if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> s) i y)
                    then VARIANT
                         (FV (formsubst ((u |-> V u) ((v |-> s) i)) p))
                    else u) in
               !! z (formsubst ((u |-> V z) ((v |-> s) i)) p)) -->
              (let z =
                   (if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> t) i y)
                    then VARIANT
                         (FV (formsubst ((u |-> V u) ((v |-> t) i)) p))
                    else u) in
               !! z (formsubst ((u |-> V z) ((v |-> t) i)) p)) [50]
          proof
            let s t be term;
            let v be num;
            let i be num->term;
            !x y.
                (if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> t) i y)
                 then VARIANT
                      (FV (formsubst ((u |-> V u) ((v |-> t) i)) p))
                 else u) =
                y
                ==> (if ?y.
                            y IN FV (!! u p) /\
                            u IN FVT ((v |-> s) i y)
                     then VARIANT
                          (FV
                          (formsubst ((u |-> V u) ((v |-> s) i)) p))
                     else u) =
                    x
                ==> A |--
                    s === t -->
                    (let z = x in
                     !! z (formsubst ((u |-> V z) ((v |-> s) i)) p)) -->
                    (let z = y in
                     !! z (formsubst ((u |-> V z) ((v |-> t) i)) p)) [51]
            proof
              let x y be num;
              assume (if ?y.
                             y IN FV (!! u p) /\
                             u IN FVT ((v |-> t) i y)
                      then VARIANT
                           (FV
                           (formsubst ((u |-> V u) ((v |-> t) i)) p))
                      else u) =
                     y [52];
              assume (if ?y.
                             y IN FV (!! u p) /\
                             u IN FVT ((v |-> s) i y)
                      then VARIANT
                           (FV
                           (formsubst ((u |-> V u) ((v |-> s) i)) p))
                      else u) =
                     x [53];
              ~((if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> s) i y)
                 then VARIANT
                      (FV (formsubst ((u |-> V u) ((v |-> s) i)) p))
                 else u) IN
                FV (formsubst ((v |-> s) i) (!! u p))) [54] by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (then_
        (then_
           (then_
              (thenl_ COND_CASES_TAC
                 [ALL_TAC; ASM_REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM]])
              (MATCH_MP_TAC NOT_IN_VARIANT)) (REWRITE_TAC [FV_FINITE]))
        (REWRITE_TAC [SUBSET; FORMSUBST_FV; IN_ELIM_THM; FV; IN_DELETE]))
     (REWRITE_TAC [valmod])) (MESON_TAC [FVT; IN_SING])),49,53,52;
              ~((if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> t) i y)
                 then VARIANT
                      (FV (formsubst ((u |-> V u) ((v |-> t) i)) p))
                 else u) IN
                FV (formsubst ((v |-> t) i) (!! u p))) [55] by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (then_
        (then_
           (then_
              (thenl_ COND_CASES_TAC
                 [ALL_TAC; ASM_REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM]])
              (MATCH_MP_TAC NOT_IN_VARIANT)) (REWRITE_TAC [FV_FINITE]))
        (REWRITE_TAC [SUBSET; FORMSUBST_FV; IN_ELIM_THM; FV; IN_DELETE]))
     (REWRITE_TAC [valmod])) (MESON_TAC [FVT; IN_SING])),49,53,52;
              ~((if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> s) i y)
                 then VARIANT
                      (FV (formsubst ((u |-> V u) ((v |-> s) i)) p))
                 else u) IN
                FV (formsubst ((v |-> s) i) (!! u p))) /\
              ~((if ?y. y IN FV (!! u p) /\ u IN FVT ((v |-> t) i y)
                 then VARIANT
                      (FV (formsubst ((u |-> V u) ((v |-> t) i)) p))
                 else u) IN
                FV (formsubst ((v |-> t) i) (!! u p))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),49,53,52,54,55;
              ~(x IN FV (formsubst ((v |-> s) i) (!! u p))) /\
              ~(y IN FV (formsubst ((v |-> t) i) (!! u p))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["x"; "y"]),49,53,52,56;
              ~(y IN FV (formsubst ((v |-> t) i) (!! u p)))
              ==> ~(x IN FV (formsubst ((v |-> s) i) (!! u p)))
              ==> A |--
                  s === t -->
                  !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                  !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [58]
              proof
                assume ~(y IN FV (formsubst ((v |-> t) i) (!! u p))) [59];
                assume ~(x IN FV (formsubst ((v |-> s) i) (!! u p))) [60];
                v = u
                ==> A |--
                    s === t -->
                    !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                    !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [61]
                proof
                  assume v = u [62];
                  y = x
                  ==> x = y \/
                      ~(x IN FV (formsubst ((u |-> V y) i) p)) /\
                      ~(y IN FV (formsubst ((u |-> V x) i) p)) [63]
                  proof
                    assume y = x [64];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),49,53,52,60,59,62,64;
                  ~(y = x)
                  ==> x = y \/
                      ~(x IN FV (formsubst ((u |-> V y) i) p)) /\
                      ~(y IN FV (formsubst ((u |-> V x) i) p)) [65]
                  proof
                    assume ~(y = x) [66];
                    !w.
                        w IN FV p /\ x IN FVT ((u |-> V y) i w)
                        ==> (w IN FV p /\ ~(w = u)) /\
                            x IN FVT ((u |-> s) i w) [67]
                    proof
                      let w be num;
                      w = u
                      ==> w IN FV p /\ x IN FVT ((u |-> V y) i w)
                      ==> (w IN FV p /\ ~(w = u)) /\
                          x IN FVT ((u |-> s) i w) [68]
                      proof
                        assume w = u [69];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,59,62,66,69;
                      ~(w = u)
                      ==> w IN FV p /\ x IN FVT ((u |-> V y) i w)
                      ==> (w IN FV p /\ ~(w = u)) /\
                          x IN FVT ((u |-> s) i w) [70]
                      proof
                        assume ~(w = u) [71];
                        w IN FV p /\ x IN FVT ((u |-> V y) i w)
                        ==> w IN FV p /\ x IN FVT ((u |-> s) i w) [72]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; FVT; IN_SING]),49,53,52,59,62,66,71;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,59,62,66,71,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:num = u")),49,53,52,59,62,66,68,70;
                    !y'.
                        y' IN FV p /\ x IN FVT ((u |-> V y) i y')
                        ==> (y' IN FV p /\ ~(y' = u)) /\
                            x IN FVT ((u |-> s) i y') [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),49,53,52,59,62,66,67;
                    (?y'. y' IN FV p /\ x IN FVT ((u |-> V y) i y'))
                    ==> (?y.
                             (y IN FV p /\ ~(y = u)) /\
                             x IN FVT ((u |-> s) i y)) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,53,52,59,62,66,73;
                    ~(?y.
                          (y IN FV p /\ ~(y = u)) /\
                          x IN FVT ((u |-> s) i y))
                    ==> ~(?y'.
                              y' IN FV p /\ x IN FVT ((u |-> V y) i y')) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_NOT),49,53,52,59,62,66,74;
                    ~(x IN FV (formsubst ((v |-> s) i) (!! u p)))
                    ==> ~(x IN FV (formsubst ((u |-> V y) i) p)) [76]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_FV; FV; IN_ELIM_THM; IN_DELETE]),49,53,52,59,62,66,75;
                    ~(x IN FV (formsubst ((u |-> V y) i) p)) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FV (formsubst ((v |-> s) i) (!! u p)))")),49,53,52,60,59,62,66,76;
                    !w.
                        w IN FV p /\ y IN FVT ((u |-> V x) i w)
                        ==> (w IN FV p /\ ~(w = u)) /\
                            y IN FVT ((u |-> t) i w) [78]
                    proof
                      let w be num;
                      w = u
                      ==> w IN FV p /\ y IN FVT ((u |-> V x) i w)
                      ==> (w IN FV p /\ ~(w = u)) /\
                          y IN FVT ((u |-> t) i w) [79]
                      proof
                        assume w = u [80];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,60,62,66,80;
                      ~(w = u)
                      ==> w IN FV p /\ y IN FVT ((u |-> V x) i w)
                      ==> (w IN FV p /\ ~(w = u)) /\
                          y IN FVT ((u |-> t) i w) [81]
                      proof
                        assume ~(w = u) [82];
                        w IN FV p /\ y IN FVT ((u |-> V x) i w)
                        ==> w IN FV p /\ y IN FVT ((u |-> t) i w) [83]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; FVT; IN_SING]),49,53,52,60,62,66,82;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,60,62,66,82,83;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:num = u")),49,53,52,60,62,66,79,81;
                    !y'.
                        y' IN FV p /\ y IN FVT ((u |-> V x) i y')
                        ==> (y' IN FV p /\ ~(y' = u)) /\
                            y IN FVT ((u |-> t) i y') [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),49,53,52,60,62,66,78;
                    (?y'. y' IN FV p /\ y IN FVT ((u |-> V x) i y'))
                    ==> (?y'.
                             (y' IN FV p /\ ~(y' = u)) /\
                             y IN FVT ((u |-> t) i y')) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,53,52,60,62,66,84;
                    ~(?y'.
                          (y' IN FV p /\ ~(y' = u)) /\
                          y IN FVT ((u |-> t) i y'))
                    ==> ~(?y'.
                              y' IN FV p /\ y IN FVT ((u |-> V x) i y')) [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_NOT),49,53,52,60,62,66,85;
                    ~(y IN FV (formsubst ((v |-> t) i) (!! u p)))
                    ==> ~(y IN FV (formsubst ((u |-> V x) i) p)) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_FV; FV; IN_ELIM_THM; IN_DELETE]),49,53,52,60,62,66,86;
                    ~(y IN FV (formsubst ((u |-> V x) i) p)) [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV (formsubst ((v |-> t) i) (!! u p)))")),49,53,52,60,59,62,66,87;
                    ~(x IN FV (formsubst ((u |-> V y) i) p)) /\
                    ~(y IN FV (formsubst ((u |-> V x) i) p)) [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),49,53,52,60,59,62,66,77,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,53,52,60,59,62,66,89;
                  x = y \/
                  ~(x IN FV (formsubst ((u |-> V y) i) p)) /\
                  ~(y IN FV (formsubst ((u |-> V x) i) p)) [90]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:num = x")),49,53,52,60,59,62,63,65;
                  (x = y \/
                   ~(x IN FV (formsubst ((u |-> V y) i) p)) /\
                   ~(y IN FV (formsubst ((u |-> V x) i) p))) /\
                  A |--
                  V x === V y -->
                  formsubst ((u |-> V x) i) p -->
                  formsubst ((u |-> V y) i) p [91]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_REFL]),49,53,52,60,59,62,90;
                  A |--
                  !! x (formsubst ((u |-> V x) i) p) -->
                  !! y (formsubst ((u |-> V y) i) p) [92]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC subalpha),49,53,52,60,59,62,91;
                  A |--
                  s === t -->
                  !! x (formsubst ((u |-> V x) i) p) -->
                  !! y (formsubst ((u |-> V y) i) p) [93]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC add_assum),49,53,52,60,59,62,92;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_VALMOD_BASIC]),49,53,52,60,59,62,93;
                ~(v = u)
                ==> A |--
                    s === t -->
                    !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                    !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [94]
                proof
                  assume ~(v = u) [95];
                  !z.
                      VARIANT
                      (FVT s UNION
                       FVT t UNION
                       FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                       FV (formsubst ((u |-> V y) ((v |-> t) i)) p)) =
                      z
                      ==> ~(z IN
                            FVT s UNION
                            FVT t UNION
                            FV
                            (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                            FV
                            (formsubst ((u |-> V y) ((v |-> t) i)) p))
                      ==> (?z.
                               ~(z IN FVT s) /\
                               ~(z IN FVT t) /\
                               A |--
                               !! x
                               (formsubst ((u |-> V x) ((v |-> s) i))
                               p) -->
                               !! z
                               (formsubst ((u |-> V z) ((v |-> s) i))
                               p) /\
                               A |--
                               !! z
                               (formsubst ((u |-> V z) ((v |-> t) i))
                               p) -->
                               !! y
                               (formsubst ((u |-> V y) ((v |-> t) i))
                               p)) [96]
                  proof
                    let z be num;
                    assume VARIANT
                           (FVT s UNION
                            FVT t UNION
                            FV
                            (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                            FV
                            (formsubst ((u |-> V y) ((v |-> t) i)) p)) =
                           z [97];
                    ~(z IN
                      FV (formsubst ((u |-> V y) ((v |-> t) i)) p))
                    ==> ~(z IN
                          FV (formsubst ((u |-> V x) ((v |-> s) i)) p))
                    ==> ~(z IN FVT t)
                    ==> ~(z IN FVT s)
                    ==> (?z.
                             ~(z IN FVT s) /\
                             ~(z IN FVT t) /\
                             A |--
                             !! x
                             (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                             !! z
                             (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                             A |--
                             !! z
                             (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                             !! y
                             (formsubst ((u |-> V y) ((v |-> t) i)) p)) [98]
                    proof
                      assume ~(z IN
                               FV
                               (formsubst ((u |-> V y) ((v |-> t) i))
                               p)) [99];
                      assume ~(z IN
                               FV
                               (formsubst ((u |-> V x) ((v |-> s) i))
                               p)) [100];
                      assume ~(z IN FVT t) [101];
                      assume ~(z IN FVT s) [102];
                      z = x
                      ==> x = z \/
                          ~(x IN
                            FV
                            (formsubst ((u |-> V z) ((v |-> s) i)) p)) [103]
                      proof
                        assume z = x [104];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),49,53,52,60,59,95,97,102,101,100,99,104;
                      ~(z = x)
                      ==> x = z \/
                          ~(x IN
                            FV
                            (formsubst ((u |-> V z) ((v |-> s) i)) p)) [105]
                      proof
                        assume ~(z = x) [106];
                        !w.
                            w IN FV p /\
                            x IN FVT ((u |-> V z) ((v |-> s) i) w)
                            ==> (w IN FV p /\ ~(w = u)) /\
                                x IN FVT ((v |-> s) i w) [107]
                        proof
                          let w be num;
                          w = u
                          ==> w IN FV p /\
                              x IN FVT ((u |-> V z) ((v |-> s) i) w)
                          ==> (w IN FV p /\ ~(w = u)) /\
                              x IN FVT ((v |-> s) i w) [108]
                          proof
                            assume w = u [109];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,59,95,97,102,101,100,99,106,109;
                          ~(w = u)
                          ==> w IN FV p /\
                              x IN FVT ((u |-> V z) ((v |-> s) i) w)
                          ==> (w IN FV p /\ ~(w = u)) /\
                              x IN FVT ((v |-> s) i w) [110]
                          proof
                            assume ~(w = u) [111];
                            w IN FV p /\
                            x IN FVT ((u |-> V z) ((v |-> s) i) w)
                            ==> w IN FV p /\ x IN FVT ((v |-> s) i w) [112]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; FVT; IN_SING]),49,53,52,59,95,97,102,101,100,99,106,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,59,95,97,102,101,100,99,106,111,112;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:num = u")),49,53,52,59,95,97,102,101,100,99,106,108,110;
                        !y.
                            y IN FV p /\
                            x IN FVT ((u |-> V z) ((v |-> s) i) y)
                            ==> (y IN FV p /\ ~(y = u)) /\
                                x IN FVT ((v |-> s) i y) [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),49,53,52,59,95,97,102,101,100,99,106,107;
                        (?y.
                             y IN FV p /\
                             x IN FVT ((u |-> V z) ((v |-> s) i) y))
                        ==> (?y.
                                 (y IN FV p /\ ~(y = u)) /\
                                 x IN FVT ((v |-> s) i y)) [114]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,53,52,59,95,97,102,101,100,99,106,113;
                        ~(?y.
                              (y IN FV p /\ ~(y = u)) /\
                              x IN FVT ((v |-> s) i y))
                        ==> ~(?y.
                                  y IN FV p /\
                                  x IN
                                  FVT ((u |-> V z) ((v |-> s) i) y)) [115]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_NOT),49,53,52,59,95,97,102,101,100,99,106,114;
                        ~(x IN FV (formsubst ((v |-> s) i) (!! u p)))
                        ==> ~(x IN
                              FV
                              (formsubst ((u |-> V z) ((v |-> s) i)) p)) [116]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_FV; FV; IN_ELIM_THM; IN_DELETE]),49,53,52,59,95,97,102,101,100,99,106,115;
                        ~(x IN
                          FV (formsubst ((u |-> V z) ((v |-> s) i)) p)) [117]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FV (formsubst ((v |-> s) i) (!! u p)))")),49,53,52,60,59,95,97,102,101,100,99,106,116;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,53,52,60,59,95,97,102,101,100,99,106,117;
                      x = z \/
                      ~(x IN
                        FV (formsubst ((u |-> V z) ((v |-> s) i)) p)) [118]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:num = x")),49,53,52,60,59,95,97,102,101,100,99,103,105;
                      (x = z \/
                       ~(x IN
                         FV (formsubst ((u |-> V z) ((v |-> s) i)) p)) /\
                       ~(z IN
                         FV (formsubst ((u |-> V x) ((v |-> s) i)) p))) /\
                      A |--
                      V x === V z -->
                      formsubst ((u |-> V x) ((v |-> s) i)) p -->
                      formsubst ((u |-> V z) ((v |-> s) i)) p [119]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_REFL]),49,53,52,60,59,95,97,102,101,100,99,118;
                      A |--
                      !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                      !! z (formsubst ((u |-> V z) ((v |-> s) i)) p) [120]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC subalpha),49,53,52,60,59,95,97,102,101,100,99,119;
                      z = y
                      ==> z = y \/
                          ~(y IN
                            FV
                            (formsubst ((u |-> V z) ((v |-> t) i)) p)) [121]
                      proof
                        assume z = y [122];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),49,53,52,60,59,95,97,102,101,100,99,122;
                      ~(z = y)
                      ==> z = y \/
                          ~(y IN
                            FV
                            (formsubst ((u |-> V z) ((v |-> t) i)) p)) [123]
                      proof
                        assume ~(z = y) [124];
                        !w.
                            w IN FV p /\
                            y IN FVT ((u |-> V z) ((v |-> t) i) w)
                            ==> (w IN FV p /\ ~(w = u)) /\
                                y IN FVT ((v |-> t) i w) [125]
                        proof
                          let w be num;
                          w = u
                          ==> w IN FV p /\
                              y IN FVT ((u |-> V z) ((v |-> t) i) w)
                          ==> (w IN FV p /\ ~(w = u)) /\
                              y IN FVT ((v |-> t) i w) [126]
                          proof
                            assume w = u [127];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,60,95,97,102,101,100,99,124,127;
                          ~(w = u)
                          ==> w IN FV p /\
                              y IN FVT ((u |-> V z) ((v |-> t) i) w)
                          ==> (w IN FV p /\ ~(w = u)) /\
                              y IN FVT ((v |-> t) i w) [128]
                          proof
                            assume ~(w = u) [129];
                            w IN FV p /\
                            y IN FVT ((u |-> V z) ((v |-> t) i) w)
                            ==> w IN FV p /\ y IN FVT ((v |-> t) i w) [130]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valmod; FVT; IN_SING]),49,53,52,60,95,97,102,101,100,99,124,129;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [VALMOD_BASIC; FVT; IN_SING]),49,53,52,60,95,97,102,101,100,99,124,129,130;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "w:num = u")),49,53,52,60,95,97,102,101,100,99,124,126,128;
                        !y'.
                            y' IN FV p /\
                            y IN FVT ((u |-> V z) ((v |-> t) i) y')
                            ==> (y' IN FV p /\ ~(y' = u)) /\
                                y IN FVT ((v |-> t) i y') [131]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),49,53,52,60,95,97,102,101,100,99,124,125;
                        (?y'.
                             y' IN FV p /\
                             y IN FVT ((u |-> V z) ((v |-> t) i) y'))
                        ==> (?y'.
                                 (y' IN FV p /\ ~(y' = u)) /\
                                 y IN FVT ((v |-> t) i y')) [132]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),49,53,52,60,95,97,102,101,100,99,124,131;
                        ~(?y'.
                              (y' IN FV p /\ ~(y' = u)) /\
                              y IN FVT ((v |-> t) i y'))
                        ==> ~(?y'.
                                  y' IN FV p /\
                                  y IN
                                  FVT ((u |-> V z) ((v |-> t) i) y')) [133]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_NOT),49,53,52,60,95,97,102,101,100,99,124,132;
                        ~(y IN FV (formsubst ((v |-> t) i) (!! u p)))
                        ==> ~(y IN
                              FV
                              (formsubst ((u |-> V z) ((v |-> t) i)) p)) [134]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FORMSUBST_FV; FV; IN_ELIM_THM; IN_DELETE]),49,53,52,60,95,97,102,101,100,99,124,133;
                        ~(y IN
                          FV (formsubst ((u |-> V z) ((v |-> t) i)) p)) [135]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(y IN FV (formsubst ((v |-> t) i) (!! u p)))")),49,53,52,60,59,95,97,102,101,100,99,124,134;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,53,52,60,59,95,97,102,101,100,99,124,135;
                      z = y \/
                      ~(y IN
                        FV (formsubst ((u |-> V z) ((v |-> t) i)) p)) [136]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:num = y")),49,53,52,60,59,95,97,102,101,100,99,121,123;
                      (z = y \/
                       ~(z IN
                         FV (formsubst ((u |-> V y) ((v |-> t) i)) p)) /\
                       ~(y IN
                         FV (formsubst ((u |-> V z) ((v |-> t) i)) p))) /\
                      A |--
                      V z === V y -->
                      formsubst ((u |-> V z) ((v |-> t) i)) p -->
                      formsubst ((u |-> V y) ((v |-> t) i)) p [137]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_REFL]),49,53,52,60,59,95,97,102,101,100,99,136;
                      A |--
                      !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [138]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC subalpha),49,53,52,60,59,95,97,102,101,100,99,137;
                      A |--
                      !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                      !! z (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                      A |--
                      !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [139]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),49,53,52,60,59,95,97,102,101,100,99,120,138;
                      ~(z IN FVT s) /\
                      ~(z IN FVT t) /\
                      A |--
                      !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                      !! z (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                      A |--
                      !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [140]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,53,52,60,59,95,97,102,101,100,99,139;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:num")),49,53,52,60,59,95,97,102,101,100,99,140;
                    ~(z IN FVT s) /\
                    ~(z IN FVT t) /\
                    ~(z IN
                      FV (formsubst ((u |-> V x) ((v |-> s) i)) p)) /\
                    ~(z IN
                      FV (formsubst ((u |-> V y) ((v |-> t) i)) p))
                    ==> (?z.
                             ~(z IN FVT s) /\
                             ~(z IN FVT t) /\
                             A |--
                             !! x
                             (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                             !! z
                             (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                             A |--
                             !! z
                             (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                             !! y
                             (formsubst ((u |-> V y) ((v |-> t) i)) p)) [141]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),49,53,52,60,59,95,97,98;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; DE_MORGAN_THM]),49,53,52,60,59,95,97,141;
                  ~(VARIANT
                    (FVT s UNION
                     FVT t UNION
                     FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                     FV (formsubst ((u |-> V y) ((v |-> t) i)) p)) IN
                    FVT s UNION
                    FVT t UNION
                    FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                    FV (formsubst ((u |-> V y) ((v |-> t) i)) p))
                  ==> (?z.
                           ~(z IN FVT s) /\
                           ~(z IN FVT t) /\
                           A |--
                           !! x
                           (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                           !! z
                           (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                           A |--
                           !! z
                           (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                           !! y
                           (formsubst ((u |-> V y) ((v |-> t) i)) p)) [142]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W
  (fun (_, w) ->
     ABBREV_TAC
       (mk_comb ((parse_term "(=) (z:num)"), (lhand (rand (lhand w))))))),49,53,52,60,59,95,96;
                  (FINITE
                   (FVT s UNION
                    FVT t UNION
                    FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                    FV (formsubst ((u |-> V y) ((v |-> t) i)) p))
                   ==> ~(VARIANT
                         (FVT s UNION
                          FVT t UNION
                          FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                          FV (formsubst ((u |-> V y) ((v |-> t) i)) p)) IN
                         FVT s UNION
                         FVT t UNION
                         FV (formsubst ((u |-> V x) ((v |-> s) i)) p) UNION
                         FV (formsubst ((u |-> V y) ((v |-> t) i)) p)))
                  ==> (?z.
                           ~(z IN FVT s) /\
                           ~(z IN FVT t) /\
                           A |--
                           !! x
                           (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                           !! z
                           (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                           A |--
                           !! z
                           (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                           !! y
                           (formsubst ((u |-> V y) ((v |-> t) i)) p)) [143]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_UNION; FV_FINITE; FVT_FINITE]),49,53,52,60,59,95,142;
                  ?z.
                      ~(z IN FVT s) /\
                      ~(z IN FVT t) /\
                      A |--
                      !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                      !! z (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                      A |--
                      !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [144] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC
     (parse_term
        "FVT(s) UNION FVT(t) UNION\n    FV(formsubst ((u |-> V x) ((v |-> s) i)) p) UNION\n    FV(formsubst ((u |-> V y) ((v |-> t) i)) p)")
     VARIANT_FINITE)),49,53,52,60,59,95,143;
                  !z.
                      A |--
                      !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p)
                      ==> A |--
                          !! x
                          (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                          !! z
                          (formsubst ((u |-> V z) ((v |-> s) i)) p)
                      ==> ~(z IN FVT t)
                      ==> ~(z IN FVT s)
                      ==> A |--
                          s === t -->
                          !! x
                          (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                          !! y
                          (formsubst ((u |-> V y) ((v |-> t) i)) p) [145]
                  proof
                    let z be num;
                    assume A |--
                           !! z
                           (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                           !! y
                           (formsubst ((u |-> V y) ((v |-> t) i)) p) [146];
                    assume A |--
                           !! x
                           (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                           !! z
                           (formsubst ((u |-> V z) ((v |-> s) i)) p) [147];
                    assume ~(z IN FVT t) [148];
                    assume ~(z IN FVT s) [149];
                    A |--
                    s === t -->
                    !! z
                    (formsubst ((v |-> s) ((u |-> V z) i)) p -->
                     formsubst ((v |-> t) ((u |-> V z) i)) p) [150]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [complexity; LE_REFL; FV; IN_UNION; gen_right]),49,53,52,60,59,95,149,148,147,146;
                    A |--
                    s === t -->
                    !! z
                    (formsubst ((v |-> s) ((u |-> V z) i)) p -->
                     formsubst ((v |-> t) ((u |-> V z) i)) p) /\
                    A |--
                    !! z
                    (formsubst ((v |-> s) ((u |-> V z) i)) p -->
                     formsubst ((v |-> t) ((u |-> V z) i)) p) -->
                    !! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                    !! z (formsubst ((v |-> t) ((u |-> V z) i)) p) [151]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [axiom_allimp]),49,53,52,60,59,95,149,148,147,146,150;
                    ?q.
                        A |-- s === t --> q /\
                        A |--
                        q -->
                        !! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                        !! z (formsubst ((v |-> t) ((u |-> V z) i)) p) [152]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "!!z (formsubst ((v |-> s) ((u |-> V z) i)) p\n                       --> formsubst ((v |-> t) ((u |-> V z) i)) p)")),49,53,52,60,59,95,149,148,147,146,151;
                    A |--
                    s === t -->
                    !! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                    !! z (formsubst ((v |-> t) ((u |-> V z) i)) p) [153]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC imp_trans),49,53,52,60,59,95,149,148,147,146,152;
                    A |--
                    (!! z (formsubst ((u |-> V z) ((v |-> s) i)) p) -->
                     !! z (formsubst ((u |-> V z) ((v |-> t) i)) p)) -->
                    !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                    !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [154]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [imp_mono_th; modusponens]),49,53,52,60,59,95,149,148,147,146;
                    A |--
                    (!! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                     !! z (formsubst ((v |-> t) ((u |-> V z) i)) p)) -->
                    !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                    !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [155]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> ONCE_REWRITE_TAC [MATCH_MP VALMOD_SWAP th])),49,53,52,60,59,95,149,148,147,146,154;
                    A |--
                    s === t -->
                    !! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                    !! z (formsubst ((v |-> t) ((u |-> V z) i)) p) /\
                    A |--
                    (!! z (formsubst ((v |-> s) ((u |-> V z) i)) p) -->
                     !! z (formsubst ((v |-> t) ((u |-> V z) i)) p)) -->
                    !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                    !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [156]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),49,53,52,60,59,95,149,148,147,146,153,155;
                    ?q.
                        A |-- s === t --> q /\
                        A |--
                        q -->
                        !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                        !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [157]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(!!z (formsubst ((v |-> s) ((u |-> V z) i)) p))\n                     --> (!!z (formsubst ((v |-> t) ((u |-> V z) i)) p))")),49,53,52,60,59,95,149,148,147,146,156;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC imp_trans),49,53,52,60,59,95,149,148,147,146,157;
                  (?z.
                       ~(z IN FVT s) /\
                       ~(z IN FVT t) /\
                       A |--
                       !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                       !! z (formsubst ((u |-> V z) ((v |-> s) i)) p) /\
                       A |--
                       !! z (formsubst ((u |-> V z) ((v |-> t) i)) p) -->
                       !! y (formsubst ((u |-> V y) ((v |-> t) i)) p))
                  ==> A |--
                      s === t -->
                      !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
                      !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [158]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:num") STRIP_ASSUME_TAC)),49,53,52,60,59,95,145;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?z. ~(z IN FVT s) /\\ ~(z IN FVT t) /\\\n        A |-- !!x (formsubst ((u |-> V x) ((v |-> s) i)) p)\n              --> !!z (formsubst ((u |-> V z) ((v |-> s) i)) p) /\\\n        A |-- !!z (formsubst ((u |-> V z) ((v |-> t) i)) p)\n              --> !!y (formsubst ((u |-> V y) ((v |-> t) i)) p)")
  MP_TAC),49,53,52,60,59,95,144,158;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "v:num = u")),49,53,52,60,59,61,94;
              A |--
              s === t -->
              !! x (formsubst ((u |-> V x) ((v |-> s) i)) p) -->
              !! y (formsubst ((u |-> V y) ((v |-> t) i)) p) [159] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(x IN FV(formsubst ((v |-> s) i) (!!u p))) /\\\n                ~(y IN FV(formsubst ((v |-> t) i) (!!u p)))")
  STRIP_ASSUME_TAC),49,53,52,57,58;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LET_DEF; LET_END_DEF]),49,53,52,159;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term
     "x = if ?y. y IN FV (!! u p) /\\ u IN FVT ((v |-> s) i y)\n         then VARIANT (FV (formsubst ((u |-> V u) ((v |-> s) i)) p))\n         else u";
  parse_term
    "y = if ?y. y IN FV (!! u p) /\\ u IN FVT ((v |-> t) i y)\n         then VARIANT (FV (formsubst ((u |-> V u) ((v |-> t) i)) p))\n         else u"]),49,51;
        qed by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "v:num";
  parse_term "i:num->term";
  parse_term "s:term";
  parse_term "t:term"]),49,50;
        (!p'.
             complexity p' < complexity p + 1
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (!! u p) /\
                              u IN FVT ((x |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((u |-> V u) ((x |-> s) v)) p))
                       else u) in
                  !! z (formsubst ((u |-> V z) ((x |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (!! u p) /\
                              u IN FVT ((x |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((u |-> V u) ((x |-> t) v)) p))
                       else u) in
                  !! z (formsubst ((u |-> V z) ((x |-> t) v)) p))) [160]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "a < b + 1 <=> a <= b")]),48;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),160;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' < complexity a1 + 1
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (let z =
                        (if ?y.
                                y IN FV (!! a0 a1) /\
                                a0 IN FVT ((x |-> s) v y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) ((x |-> s) v))
                              a1))
                         else a0) in
                    !! z (formsubst ((a0 |-> V z) ((x |-> s) v)) a1)) -->
                   (let z =
                        (if ?y.
                                y IN FV (!! a0 a1) /\
                                a0 IN FVT ((x |-> t) v y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) ((x |-> t) v))
                              a1))
                         else a0) in
                    !! z (formsubst ((a0 |-> V z) ((x |-> t) v)) a1))) [161]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:num"; parse_term "p:form"]),47;
      !p x.
          ((!p'.
                complexity p' < complexity p
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p -->
                    formsubst ((x |-> t) v) p))
          ==> (!p'.
                   complexity p' < complexity p + 8
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x' v s t.
                   A |--
                   s === t -->
                   (let z =
                        (if ?y.
                                y IN FV (?? x p) /\
                                x IN FVT ((x' |-> s) v y)
                         then VARIANT
                              (FV
                              (formsubst ((x |-> V x) ((x' |-> s) v))
                              p))
                         else x) in
                    ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                   (let z =
                        (if ?y.
                                y IN FV (?? x p) /\
                                x IN FVT ((x' |-> t) v y)
                         then VARIANT
                              (FV
                              (formsubst ((x |-> V x) ((x' |-> t) v))
                              p))
                         else x) in
                    ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [162]
      proof
        let p be form;
        let x be num;
        ((complexity p + 3) + 1) + 3 < complexity p + 8 [163]
          from ARITH_TAC;
        !s t x' v.
            A |--
            s === t -->
            Not
            (let z =
                 (if ?y.
                         y IN FV (!! x (Not p)) /\
                         x IN FVT ((x' |-> s) v y)
                  then VARIANT
                       (FV
                       (Not (formsubst ((x |-> V x) ((x' |-> s) v)) p)))
                  else x) in
             !! z (Not (formsubst ((x |-> V z) ((x' |-> s) v)) p))) -->
            Not
            (let z =
                 (if ?y.
                         y IN FV (!! x (Not p)) /\
                         x IN FVT ((x' |-> t) v y)
                  then VARIANT
                       (FV
                       (Not (formsubst ((x |-> V x) ((x' |-> t) v)) p)))
                  else x) in
             !! z (Not (formsubst ((x |-> V z) ((x' |-> t) v)) p)))
            ==> A |--
                s === t -->
                (let z =
                     (if ?y.
                             y IN FV (?? x p) /\
                             x IN FVT ((x' |-> s) v y)
                      then VARIANT
                           (FV
                           (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                      else x) in
                 ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                (let z =
                     (if ?y.
                             y IN FV (?? x p) /\
                             x IN FVT ((x' |-> t) v y)
                      then VARIANT
                           (FV
                           (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                      else x) in
                 ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p)) [164]
        proof
          let s t be term;
          let x' be num;
          let v be num->term;
          !z' z'' z.
              z' = z''
              ==> (if ?y.
                          y IN FV p DELETE x /\
                          x IN FVT ((x' |-> s) v y)
                   then VARIANT
                        (FV (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                   else x) =
                  z''
              ==> (if ?y.
                          y IN FV p DELETE x /\
                          x IN FVT ((x' |-> t) v y)
                   then VARIANT
                        (FV (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                   else x) =
                  z
              ==> A |--
                  s === t -->
                  Not
                  (!! z''
                  (Not (formsubst ((x |-> V z'') ((x' |-> s) v)) p))) -->
                  Not
                  (!! z
                  (Not (formsubst ((x |-> V z) ((x' |-> t) v)) p)))
              ==> A |--
                  s === t -->
                  ?? z'' (formsubst ((x |-> V z'') ((x' |-> s) v)) p) -->
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p) [165]
          proof
            let z' z'' z be num;
            assume z' = z'' [166];
            assume (if ?y.
                           y IN FV p DELETE x /\
                           x IN FVT ((x' |-> s) v y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                    else x) =
                   z'' [167];
            assume (if ?y.
                           y IN FV p DELETE x /\
                           x IN FVT ((x' |-> t) v y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                    else x) =
                   z [168];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [axiom_exists; iff_imp1; iff_imp2; imp_swap; imp_trans; imp_trans2]),168,167,166;
          A |--
          s === t -->
          Not
          (let z =
               (if ?y. y IN FV p DELETE x /\ x IN FVT ((x' |-> s) v y)
                then VARIANT
                     (FV (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                else x) in
           !! z (Not (formsubst ((x |-> V z) ((x' |-> s) v)) p))) -->
          Not
          (let z =
               (if ?y. y IN FV p DELETE x /\ x IN FVT ((x' |-> t) v y)
                then VARIANT
                     (FV (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                else x) in
           !! z (Not (formsubst ((x |-> V z) ((x' |-> t) v)) p)))
          ==> A |--
              s === t -->
              (let z =
                   (if ?y.
                           y IN FV p DELETE x /\
                           x IN FVT ((x' |-> s) v y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                    else x) in
               ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
              (let z =
                   (if ?y.
                           y IN FV p DELETE x /\
                           x IN FVT ((x' |-> t) v y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                    else x) in
               ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p)) [169]
            by MIZ3_HOL_BRANCHES [] 1 (REPEAT LET_TAC),165;
        qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV]),169;
        (!x' v s t.
             A |--
             s === t -->
             Not
             (let z =
                  (if ?y.
                          y IN FV (!! x (Not p)) /\
                          x IN FVT ((x' |-> s) v y)
                   then VARIANT
                        (FV
                        (Not
                        (formsubst ((x |-> V x) ((x' |-> s) v)) p)))
                   else x) in
              !! z (Not (formsubst ((x |-> V z) ((x' |-> s) v)) p))) -->
             Not
             (let z =
                  (if ?y.
                          y IN FV (!! x (Not p)) /\
                          x IN FVT ((x' |-> t) v y)
                   then VARIANT
                        (FV
                        (Not
                        (formsubst ((x |-> V x) ((x' |-> t) v)) p)))
                   else x) in
              !! z (Not (formsubst ((x |-> V z) ((x' |-> t) v)) p))))
        ==> (!x' v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [170]
          by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),164;
        (!x' v s t.
             A |--
             s === t -->
             formsubst ((x' |-> s) v) (Not (!! x (Not p))) -->
             formsubst ((x' |-> t) v) (Not (!! x (Not p))))
        ==> (!x' v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [171]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),170;
        (((complexity p + 3) + 1) + 3 < complexity p + 8
         ==> (!x' v s t.
                  A |--
                  s === t -->
                  formsubst ((x' |-> s) v) (Not (!! x (Not p))) -->
                  formsubst ((x' |-> t) v) (Not (!! x (Not p)))))
        ==> (!x' v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [172]
          by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),163,171;
        (complexity (Not (!! x (Not p))) < complexity p + 8
         ==> (!x' v s t.
                  A |--
                  s === t -->
                  formsubst ((x' |-> s) v) (Not (!! x (Not p))) -->
                  formsubst ((x' |-> t) v) (Not (!! x (Not p)))))
        ==> (!x' v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [173]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [complexity]),172;
        (!p'.
             complexity p' < complexity p + 8
             ==> (!x v s t.
                      A |--
                      s === t -->
                      formsubst ((x |-> s) v) p' -->
                      formsubst ((x |-> t) v) p'))
        ==> (!x' v s t.
                 A |--
                 s === t -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> s) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> s) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> s) v)) p)) -->
                 (let z =
                      (if ?y.
                              y IN FV (?? x p) /\
                              x IN FVT ((x' |-> t) v y)
                       then VARIANT
                            (FV
                            (formsubst ((x |-> V x) ((x' |-> t) v)) p))
                       else x) in
                  ?? z (formsubst ((x |-> V z) ((x' |-> t) v)) p))) [174]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "Not(!!x (Not p))")))),173;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),174;
      !a0 a1.
          ((!p'.
                complexity p' < complexity a1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a1))
          ==> (!p'.
                   complexity p' < complexity a1 + 8
                   ==> (!x v s t.
                            A |--
                            s === t -->
                            formsubst ((x |-> s) v) p' -->
                            formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   (let z =
                        (if ?y.
                                y IN FV (?? a0 a1) /\
                                a0 IN FVT ((x |-> s) v y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) ((x |-> s) v))
                              a1))
                         else a0) in
                    ?? z (formsubst ((a0 |-> V z) ((x |-> s) v)) a1)) -->
                   (let z =
                        (if ?y.
                                y IN FV (?? a0 a1) /\
                                a0 IN FVT ((x |-> t) v y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) ((x |-> t) v))
                              a1))
                         else a0) in
                    ?? z (formsubst ((a0 |-> V z) ((x |-> t) v)) a1))) [175]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),162;
      ((!p'.
            complexity p' < 1
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) p' -->
                     formsubst ((x |-> t) v) p'))
       ==> (!s t. A |-- s === t --> False --> False)) /\
      ((!p'.
            complexity p' < 1
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) p' -->
                     formsubst ((x |-> t) v) p'))
       ==> (!s t. A |-- s === t --> True --> True)) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    termsubst ((x |-> s) v) a0 ===
                    termsubst ((x |-> s) v) a1 -->
                    termsubst ((x |-> t) v) a0 ===
                    termsubst ((x |-> t) v) a1)) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    termsubst ((x |-> s) v) a0 <<
                    termsubst ((x |-> s) v) a1 -->
                    termsubst ((x |-> t) v) a0 <<
                    termsubst ((x |-> t) v) a1)) /\
      (!a0 a1.
           (!p'.
                complexity p' < 1
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    termsubst ((x |-> s) v) a0 <<=
                    termsubst ((x |-> s) v) a1 -->
                    termsubst ((x |-> t) v) a0 <<=
                    termsubst ((x |-> t) v) a1)) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a -->
                     formsubst ((x |-> t) v) a))
           ==> (!p'.
                    complexity p' < complexity a + 3
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    Not (formsubst ((x |-> s) v) a) -->
                    Not (formsubst ((x |-> t) v) a))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 6
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 &&
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a0 &&
                    formsubst ((x |-> t) v) a1)) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 16
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) a0 ||
                    formsubst ((x |-> s) v) a1 -->
                    formsubst ((x |-> t) v) a0 ||
                    formsubst ((x |-> t) v) a1)) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity a0 + complexity a1 + 1
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    (formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> s) v) a1) -->
                    formsubst ((x |-> t) v) a0 -->
                    formsubst ((x |-> t) v) a1)) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' <
                    2 * (complexity a0 + complexity a1) + 9
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    (formsubst ((x |-> s) v) a0 <->
                     formsubst ((x |-> s) v) a1) -->
                    (formsubst ((x |-> t) v) a0 <->
                     formsubst ((x |-> t) v) a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity a1 + 1
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    (let z =
                         (if ?y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT ((x |-> s) v y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) ((x |-> s) v))
                               a1))
                          else a0) in
                     !! z (formsubst ((a0 |-> V z) ((x |-> s) v)) a1)) -->
                    (let z =
                         (if ?y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT ((x |-> t) v y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) ((x |-> t) v))
                               a1))
                          else a0) in
                     !! z (formsubst ((a0 |-> V z) ((x |-> t) v)) a1)))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity a1 + 8
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    (let z =
                         (if ?y.
                                 y IN FV (?? a0 a1) /\
                                 a0 IN FVT ((x |-> s) v y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) ((x |-> s) v))
                               a1))
                          else a0) in
                     ?? z (formsubst ((a0 |-> V z) ((x |-> s) v)) a1)) -->
                    (let z =
                         (if ?y.
                                 y IN FV (?? a0 a1) /\
                                 a0 IN FVT ((x |-> t) v y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) ((x |-> t) v))
                               a1))
                          else a0) in
                     ?? z (formsubst ((a0 |-> V z) ((x |-> t) v)) a1)))) [176]
        by MIZ3_HOL_BRANCHES [] 12 (REPEAT CONJ_TAC),5,6,7,8,9,17,25,33,38,46,161,175;
      ((!p'.
            complexity p' < complexity False
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) p' -->
                     formsubst ((x |-> t) v) p'))
       ==> (!x v s t.
                A |--
                s === t -->
                formsubst ((x |-> s) v) False -->
                formsubst ((x |-> t) v) False)) /\
      ((!p'.
            complexity p' < complexity True
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) p' -->
                     formsubst ((x |-> t) v) p'))
       ==> (!x v s t.
                A |--
                s === t -->
                formsubst ((x |-> s) v) True -->
                formsubst ((x |-> t) v) True)) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 === a1)
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 === a1) -->
                    formsubst ((x |-> t) v) (a0 === a1))) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 << a1)
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 << a1) -->
                    formsubst ((x |-> t) v) (a0 << a1))) /\
      (!a0 a1.
           (!p'.
                complexity p' < complexity (a0 <<= a1)
                ==> (!x v s t.
                         A |--
                         s === t -->
                         formsubst ((x |-> s) v) p' -->
                         formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 <<= a1) -->
                    formsubst ((x |-> t) v) (a0 <<= a1))) /\
      (!a.
           ((!p'.
                 complexity p' < complexity a
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a -->
                     formsubst ((x |-> t) v) a))
           ==> (!p'.
                    complexity p' < complexity (Not a)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (Not a) -->
                    formsubst ((x |-> t) v) (Not a))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (a0 && a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 && a1) -->
                    formsubst ((x |-> t) v) (a0 && a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (a0 || a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 || a1) -->
                    formsubst ((x |-> t) v) (a0 || a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (a0 --> a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 --> a1) -->
                    formsubst ((x |-> t) v) (a0 --> a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a0
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a0 -->
                     formsubst ((x |-> t) v) a0)) /\
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (a0 <-> a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (a0 <-> a1) -->
                    formsubst ((x |-> t) v) (a0 <-> a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (!! a0 a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (!! a0 a1) -->
                    formsubst ((x |-> t) v) (!! a0 a1))) /\
      (!a0 a1.
           ((!p'.
                 complexity p' < complexity a1
                 ==> (!x v s t.
                          A |--
                          s === t -->
                          formsubst ((x |-> s) v) p' -->
                          formsubst ((x |-> t) v) p'))
            ==> (!x v s t.
                     A |--
                     s === t -->
                     formsubst ((x |-> s) v) a1 -->
                     formsubst ((x |-> t) v) a1))
           ==> (!p'.
                    complexity p' < complexity (?? a0 a1)
                    ==> (!x v s t.
                             A |--
                             s === t -->
                             formsubst ((x |-> s) v) p' -->
                             formsubst ((x |-> t) v) p'))
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) (?? a0 a1) -->
                    formsubst ((x |-> t) v) (?? a0 a1))) [177]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; complexity]),176;
      !p.
          (!p'.
               complexity p' < complexity p
               ==> (!x v s t.
                        A |--
                        s === t -->
                        formsubst ((x |-> s) v) p' -->
                        formsubst ((x |-> t) v) p'))
          ==> (!x v s t.
                   A |--
                   s === t -->
                   formsubst ((x |-> s) v) p -->
                   formsubst ((x |-> t) v) p) [178]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),177;
      (!p'.
           complexity p' < complexity p
           ==> (!x v s t.
                    A |--
                    s === t -->
                    formsubst ((x |-> s) v) p' -->
                    formsubst ((x |-> t) v) p'))
      ==> (!x v s t.
               A |--
               s === t -->
               formsubst ((x |-> s) v) p -->
               formsubst ((x |-> t) v) p) [179]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),178;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,179;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "complexity p")),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let isubst = Miz3_inline.prove
 (`!A p x s t. A |-- s === t
                     --> formsubst (x |=> s) p --> formsubst (x |=> t) p`,
  ("@binding:Arithmetic/derived.ml:518:4:isubst:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(s :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             ((((===) :term->term->form) (s :term)) (t :term)))
            ((((-->) :form->form->form)
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num)) (s :term)))
               (p :form)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (p :form))))))))))))))) [1] by REWRITE_TAC [assign; isubst_general];
|miz}));;

let isubst_var = Miz3_inline.prove
 (`!A p x t. A |-- V x === t --> p --> formsubst (x |=> t) p`,
  ("@binding:Arithmetic/derived.ml:523:4:isubst_var:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (x :num)))
            (t :term)))
          ((((-->) :form->form->form) (p :form))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))))))))))) [1] by MESON_TAC [FORMSUBST_TRIV; ASSIGN_TRIV; isubst];
|miz}));;

let alpha = Miz3_inline.prove
 (`!A x z p. ~(z IN FV p) ==> A |-- (!!x p) --> !!z (formsubst (x |=> V z) p)`,
  ("@binding:Arithmetic/derived.ml:527:4:alpha:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(num->bool)->bool)
     (\(z :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (z :num))
            ((FV :form->num->bool) (p :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((!! :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form)))))))))))))) [1]
proof
  let A be form->bool;
  let x z be num;
  let p be form;
  assume ~((z:num) IN (FV:form->num->bool) (p:form)) [2];
  (x:num) = (z:num) \/
  ~(?(y:num).
        (y:num) IN (FV:form->num->bool) (p:form) /\
        (x:num) IN
        (FVT:term->num->bool)
        (if (y:num) = (x:num)
         then (V:num->term) (z:num)
         else (V:num->term) (y:num))) /\
  ~((z:num) IN (FV:form->num->bool) (p:form)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [IN_SING; FVT]),2;
  ((((\/) :bool->bool->bool)
    ((((=) :num->num->bool) (x :num)) (z :num)))
   ((((/\) :bool->bool->bool)
     (((~) :bool->bool)
      ((((IN) :num->(num->bool)->bool) (x :num))
       ((FV :form->num->bool)
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (z :num)))) (p :form))))))
    (((~) :bool->bool)
     ((((IN) :num->(num->bool)->bool) (z :num))
      ((FV :form->num->bool) (p :form)))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM; ASSIGN]),2,3;
  ((((|--) :(form->bool)->form->bool) (A :form->bool))
   ((((-->) :form->form->form)
     ((((===) :term->term->form) ((V :num->term) (x :num)))
      ((V :num->term) (z :num))))
    ((((-->) :form->form->form) (p :form))
     (((formsubst :(num->term)->form->form)
       ((((|=>) :num->term->num->term) (x :num))
        ((V :num->term) (z :num)))) (p :form))))) [5]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [isubst_var]),2;
  ((((/\) :bool->bool->bool)
    ((((\/) :bool->bool->bool)
      ((((=) :num->num->bool) (x :num)) (z :num)))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((((IN) :num->(num->bool)->bool) (x :num))
         ((FV :form->num->bool)
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num)))) (p :form))))))
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (z :num))
        ((FV :form->num->bool) (p :form)))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form)
      ((((===) :term->term->form) ((V :num->term) (x :num)))
       ((V :num->term) (z :num))))
     ((((-->) :form->form->form) (p :form))
      (((formsubst :(num->term)->form->form)
        ((((|=>) :num->term->num->term) (x :num))
         ((V :num->term) (z :num)))) (p :form)))))) [6]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,4,5;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC subalpha),2,6;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* To conclude cleanly, useful to have all variables.                        *)
(* ------------------------------------------------------------------------- *)

let VARS = new_recursive_definition form_RECURSION
 `(VARS False = {}) /\
  (VARS True = {}) /\
  (VARS (s === t) = FVT s UNION FVT t) /\
  (VARS (s << t) = FVT s UNION FVT t) /\
  (VARS (s <<= t) = FVT s UNION FVT t) /\
  (VARS (Not p) = VARS p) /\
  (VARS (p && q) = VARS p UNION VARS q) /\
  (VARS (p || q) = VARS p UNION VARS q) /\
  (VARS (p --> q) = VARS p UNION VARS q) /\
  (VARS (p <-> q) = VARS p UNION VARS q) /\
  (VARS (!! x p) = x INSERT VARS p) /\
  (VARS (?? x p) = x INSERT VARS p)`;;

let VARS_FINITE = Miz3_inline.prove
 (`!p. FINITE(VARS p)`,
  ("@binding:Arithmetic/derived.ml:552:4:VARS_FINITE:0", {miz|!(p:form). (FINITE:(num->bool)->bool) ((VARS:form->num->bool) (p:form)) [1]
proof
  ((((/\) :bool->bool->bool)
    ((FINITE :(num->bool)->bool)
     ((VARS :form->num->bool) (False :form))))
   ((((/\) :bool->bool->bool)
     ((FINITE :(num->bool)->bool)
      ((VARS :form->num->bool) (True :form))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          ((FINITE :(num->bool)->bool)
           ((VARS :form->num->bool)
            ((((===) :term->term->form) (a0 :term)) (a1 :term)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           ((FINITE :(num->bool)->bool)
            ((VARS :form->num->bool)
             ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            ((FINITE :(num->bool)->bool)
             ((VARS :form->num->bool)
              ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             ((FINITE :(num->bool)->bool)
              ((VARS :form->num->bool) (a :form))))
            ((FINITE :(num->bool)->bool)
             ((VARS :form->num->bool) ((Not :form->form) (a :form))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((VARS :form->num->bool) (a0 :form))))
                 ((FINITE :(num->bool)->bool)
                  ((VARS :form->num->bool) (a1 :form)))))
               ((FINITE :(num->bool)->bool)
                ((VARS :form->num->bool)
                 ((((&&) :form->form->form) (a0 :form)) (a1 :form))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((VARS :form->num->bool) (a0 :form))))
                  ((FINITE :(num->bool)->bool)
                   ((VARS :form->num->bool) (a1 :form)))))
                ((FINITE :(num->bool)->bool)
                 ((VARS :form->num->bool)
                  ((((||) :form->form->form) (a0 :form)) (a1 :form))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((VARS :form->num->bool) (a0 :form))))
                   ((FINITE :(num->bool)->bool)
                    ((VARS :form->num->bool) (a1 :form)))))
                 ((FINITE :(num->bool)->bool)
                  ((VARS :form->num->bool)
                   ((((-->) :form->form->form) (a0 :form)) (a1 :form))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((VARS :form->num->bool) (a0 :form))))
                    ((FINITE :(num->bool)->bool)
                     ((VARS :form->num->bool) (a1 :form)))))
                  ((FINITE :(num->bool)->bool)
                   ((VARS :form->num->bool)
                    ((((<->) :form->form->form) (a0 :form)) (a1 :form))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((VARS :form->num->bool) (a1 :form))))
                   ((FINITE :(num->bool)->bool)
                    ((VARS :form->num->bool)
                     (((!! :num->form->form) (a0 :num)) (a1 :form))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((VARS :form->num->bool) (a1 :form))))
                  ((FINITE :(num->bool)->bool)
                   ((VARS :form->num->bool)
                    (((?? :num->form->form) (a0 :num)) (a1 :form)))))))))))))))))))) [2]
    by ASM_SIMP_TAC [VARS; FINITE_RULES; FVT_FINITE; FINITE_UNION; FINITE_DELETE];
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),2;
|miz}));;

let FV_SUBSET_VARS = Miz3_inline.prove
 (`!p. FV(p) SUBSET VARS(p)`,
  ("@binding:Arithmetic/derived.ml:557:4:FV_SUBSET_VARS:0", {miz|!(p:form).
    (FV:form->num->bool) (p:form) SUBSET
    (VARS:form->num->bool) (p:form) [1]
proof
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN (FV:form->num->bool) (a0:form) \/
                (x:num) IN (FV:form->num->bool) (a1:form)
                ==> (x:num) IN (VARS:form->num->bool) (a0:form) \/
                    (x:num) IN (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN (FV:form->num->bool) (a0:form) \/
                (x:num) IN (FV:form->num->bool) (a1:form)
                ==> (x:num) IN (VARS:form->num->bool) (a0:form) \/
                    (x:num) IN (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN (FV:form->num->bool) (a0:form) \/
                (x:num) IN (FV:form->num->bool) (a1:form)
                ==> (x:num) IN (VARS:form->num->bool) (a0:form) \/
                    (x:num) IN (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN (FV:form->num->bool) (a0:form) \/
                (x:num) IN (FV:form->num->bool) (a1:form)
                ==> (x:num) IN (VARS:form->num->bool) (a0:form) \/
                    (x:num) IN (VARS:form->num->bool) (a1:form))) /\
  (!(a0:num) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN (FV:form->num->bool) (a1:form) /\
                ~((x:num) = (a0:num))
                ==> (x:num) = (a0:num) \/
                    (x:num) IN (VARS:form->num->bool) (a1:form))) [2]
    by MESON_TAC [];
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN
                (FV:form->num->bool) (a0:form) UNION
                (FV:form->num->bool) (a1:form)
                ==> (x:num) IN
                    (VARS:form->num->bool) (a0:form) UNION
                    (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN
                (FV:form->num->bool) (a0:form) UNION
                (FV:form->num->bool) (a1:form)
                ==> (x:num) IN
                    (VARS:form->num->bool) (a0:form) UNION
                    (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN
                (FV:form->num->bool) (a0:form) UNION
                (FV:form->num->bool) (a1:form)
                ==> (x:num) IN
                    (VARS:form->num->bool) (a0:form) UNION
                    (VARS:form->num->bool) (a1:form))) /\
  (!(a0:form) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a0:form)
            ==> (x:num) IN (VARS:form->num->bool) (a0:form)) /\
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN
                (FV:form->num->bool) (a0:form) UNION
                (FV:form->num->bool) (a1:form)
                ==> (x:num) IN
                    (VARS:form->num->bool) (a0:form) UNION
                    (VARS:form->num->bool) (a1:form))) /\
  (!(a0:num) (a1:form).
       (!(x:num).
            (x:num) IN (FV:form->num->bool) (a1:form)
            ==> (x:num) IN (VARS:form->num->bool) (a1:form))
       ==> (!(x:num).
                (x:num) IN
                (FV:form->num->bool) (a1:form) DELETE (a0:num)
                ==> (x:num) IN
                    (a0:num) INSERT (VARS:form->num->bool) (a1:form))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; IN_UNION; IN_DELETE]),2;
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (x :num))
         ((FV :form->num->bool) (False :form))))
       ((((IN) :num->(num->bool)->bool) (x :num))
        ((VARS :form->num->bool) (False :form)))))))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(x :num).
       ((((==>) :bool->bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FV :form->num->bool) (True :form))))
        ((((IN) :num->(num->bool)->bool) (x :num))
         ((VARS :form->num->bool) (True :form)))))))
    ((((/\) :bool->bool->bool)
      (((!) :(term->bool)->bool)
       (\(a0 :term).
        (((!) :(term->bool)->bool)
         (\(a1 :term).
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool)
                ((((===) :term->term->form) (a0 :term)) (a1 :term)))))
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((VARS :form->num->bool)
               ((((===) :term->term->form) (a0 :term)) (a1 :term))))))))))))
     ((((/\) :bool->bool->bool)
       (((!) :(term->bool)->bool)
        (\(a0 :term).
         (((!) :(term->bool)->bool)
          (\(a1 :term).
           (((!) :(num->bool)->bool)
            (\(x :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((FV :form->num->bool)
                 ((((<<) :term->term->form) (a0 :term)) (a1 :term)))))
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((VARS :form->num->bool)
                ((((<<) :term->term->form) (a0 :term)) (a1 :term))))))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(term->bool)->bool)
         (\(a0 :term).
          (((!) :(term->bool)->bool)
           (\(a1 :term).
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((==>) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool)
                  ((((<<=) :term->term->form) (a0 :term)) (a1 :term)))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((VARS :form->num->bool)
                 ((((<<=) :term->term->form) (a0 :term)) (a1 :term))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(a :form).
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(x :num).
               ((((==>) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (x :num))
                  ((FV :form->num->bool) (a :form))))
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((VARS :form->num->bool) (a :form)))))))
            (((!) :(num->bool)->bool)
             (\(x :num).
              ((((==>) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (x :num))
                 ((FV :form->num->bool) ((Not :form->form) (a :form)))))
               ((((IN) :num->(num->bool)->bool) (x :num))
                ((VARS :form->num->bool) ((Not :form->form) (a :form)))))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(form->bool)->bool)
           (\(a0 :form).
            (((!) :(form->bool)->bool)
             (\(a1 :form).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a0 :form))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((VARS :form->num->bool) (a0 :form)))))))
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool) (a1 :form))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((VARS :form->num->bool) (a1 :form))))))))
               (((!) :(num->bool)->bool)
                (\(x :num).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((FV :form->num->bool)
                     ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))
                  ((((IN) :num->(num->bool)->bool) (x :num))
                   ((VARS :form->num->bool)
                    ((((&&) :form->form->form) (a0 :form)) (a1 :form)))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(form->bool)->bool)
            (\(a0 :form).
             (((!) :(form->bool)->bool)
              (\(a1 :form).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a0 :form))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((VARS :form->num->bool) (a0 :form)))))))
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool) (a1 :form))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((VARS :form->num->bool) (a1 :form))))))))
                (((!) :(num->bool)->bool)
                 (\(x :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((FV :form->num->bool)
                      ((((||) :form->form->form) (a0 :form))
                       (a1 :form)))))
                   ((((IN) :num->(num->bool)->bool) (x :num))
                    ((VARS :form->num->bool)
                     ((((||) :form->form->form) (a0 :form)) (a1 :form)))))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(form->bool)->bool)
             (\(a0 :form).
              (((!) :(form->bool)->bool)
               (\(a1 :form).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a0 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((VARS :form->num->bool) (a0 :form)))))))
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a1 :form))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((VARS :form->num->bool) (a1 :form))))))))
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((FV :form->num->bool)
                       ((((-->) :form->form->form) (a0 :form))
                        (a1 :form)))))
                    ((((IN) :num->(num->bool)->bool) (x :num))
                     ((VARS :form->num->bool)
                      ((((-->) :form->form->form) (a0 :form))
                       (a1 :form)))))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(form->bool)->bool)
              (\(a0 :form).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(x :num).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :num->(num->bool)->bool) (x :num))
                          ((FV :form->num->bool) (a0 :form))))
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((VARS :form->num->bool) (a0 :form)))))))
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((VARS :form->num->bool) (a1 :form))))))))
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        ((((<->) :form->form->form) (a0 :form))
                         (a1 :form)))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((VARS :form->num->bool)
                       ((((<->) :form->form->form) (a0 :form))
                        (a1 :form)))))))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(a0 :num).
                (((!) :(form->bool)->bool)
                 (\(a1 :form).
                  ((((==>) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (x :num))
                         ((FV :form->num->bool) (a1 :form))))
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((VARS :form->num->bool) (a1 :form)))))))
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool)
                         (((!! :num->form->form) (a0 :num)) (a1 :form)))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((VARS :form->num->bool)
                        (((!! :num->form->form) (a0 :num)) (a1 :form)))))))))))))
             (((!) :(num->bool)->bool)
              (\(a0 :num).
               (((!) :(form->bool)->bool)
                (\(a1 :form).
                 ((((==>) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (x :num))
                        ((FV :form->num->bool) (a1 :form))))
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((VARS :form->num->bool) (a1 :form)))))))
                  (((!) :(num->bool)->bool)
                   (\(x :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (x :num))
                       ((FV :form->num->bool)
                        (((?? :num->form->form) (a0 :num)) (a1 :form)))))
                     ((((IN) :num->(num->bool)->bool) (x :num))
                      ((VARS :form->num->bool)
                       (((?? :num->form->form) (a0 :num)) (a1 :form))))))))))))))))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FV; VARS]),3;
  !(p:form) (x:num).
      (x:num) IN (FV:form->num->bool) (p:form)
      ==> (x:num) IN (VARS:form->num->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET]),5;
|miz}));;

let TERMSUBST_TWICE_GENERAL = Miz3_inline.prove
 (`!x z t v s. ~(z IN FVT s)
               ==> (termsubst ((x |-> t) v) s =
                    termsubst ((z |-> t) v) (termsubst (x |=> V z) s))`,
  ("@binding:Arithmetic/derived.ml:563:4:TERMSUBST_TWICE_GENERAL:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(num->bool)->bool)
   (\(z :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :((num->term)->bool)->bool)
       (\(v :num->term).
        (((!) :(term->bool)->bool)
         (\(s :term).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((FVT :term->num->bool) (s :term)))))
           ((((=) :term->term->bool)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (s :term)))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term) (z :num))
                (t :term)) (v :num->term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (s :term))))))))))))))) [1]
proof
  let x be num;
  (((!) :(num->bool)->bool)
   (\(z :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :((num->term)->bool)->bool)
       (\(v :num->term).
        (((!) :(term->bool)->bool)
         (\(s :term).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((FVT :term->num->bool) (s :term)))))
           ((((=) :term->term->bool)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (s :term)))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term) (z :num))
                (t :term)) (v :num->term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (s :term))))))))))))) [2]
  proof
    let z be num;
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :((num->term)->bool)->bool)
       (\(v :num->term).
        (((!) :(term->bool)->bool)
         (\(s :term).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((FVT :term->num->bool) (s :term)))))
           ((((=) :term->term->bool)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (s :term)))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term) (z :num))
                (t :term)) (v :num->term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (s :term))))))))))) [3]
    proof
      let t be term;
      (((!) :((num->term)->bool)->bool)
       (\(v :num->term).
        (((!) :(term->bool)->bool)
         (\(s :term).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((FVT :term->num->bool) (s :term)))))
           ((((=) :term->term->bool)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (s :term)))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term) (z :num))
                (t :term)) (v :num->term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (s :term))))))))) [4]
      proof
        let v be num->term;
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(a :num).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (z :num)) (a :num))))
             ((((=) :term->term->bool)
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (a :num)) (x :num)))
                 (t :term)) ((v :num->term) (a :num))))
              (((termsubst :(num->term)->term->term)
                (\(y :num).
                 ((((COND :bool->term->term->term)
                    ((((=) :num->num->bool) (y :num)) (z :num)))
                   (t :term)) ((v :num->term) (y :num)))))
               ((((COND :bool->term->term->term)
                  ((((=) :num->num->bool) (a :num)) (x :num)))
                 ((V :num->term) (z :num))) ((V :num->term) (a :num)))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(term->bool)->bool)
            (\(a :term).
             ((((==>) :bool->bool->bool)
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (z :num))
                   ((FVT :term->num->bool) (a :term)))))
                ((((=) :term->term->bool)
                  (((termsubst :(num->term)->term->term)
                    (\(y :num).
                     ((((COND :bool->term->term->term)
                        ((((=) :num->num->bool) (y :num)) (x :num)))
                       (t :term)) ((v :num->term) (y :num)))))
                   (a :term)))
                 (((termsubst :(num->term)->term->term)
                   (\(y :num).
                    ((((COND :bool->term->term->term)
                       ((((=) :num->num->bool) (y :num)) (z :num)))
                      (t :term)) ((v :num->term) (y :num)))))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     ((V :num->term) (z :num)))) (a :term))))))
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((IN) :num->(num->bool)->bool) (z :num))
                  ((FVT :term->num->bool) (a :term)))))
               ((((=) :term->term->bool)
                 ((Suc :term->term)
                  (((termsubst :(num->term)->term->term)
                    (\(y :num).
                     ((((COND :bool->term->term->term)
                        ((((=) :num->num->bool) (y :num)) (x :num)))
                       (t :term)) ((v :num->term) (y :num)))))
                   (a :term))))
                ((Suc :term->term)
                 (((termsubst :(num->term)->term->term)
                   (\(y :num).
                    ((((COND :bool->term->term->term)
                       ((((=) :num->num->bool) (y :num)) (z :num)))
                      (t :term)) ((v :num->term) (y :num)))))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     ((V :num->term) (z :num)))) (a :term))))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (z :num))
                        ((FVT :term->num->bool) (a0 :term)))))
                     ((((=) :term->term->bool)
                       (((termsubst :(num->term)->term->term)
                         (\(y :num).
                          ((((COND :bool->term->term->term)
                             ((((=) :num->num->bool) (y :num))
                              (x :num))) (t :term))
                           ((v :num->term) (y :num))))) (a0 :term)))
                      (((termsubst :(num->term)->term->term)
                        (\(y :num).
                         ((((COND :bool->term->term->term)
                            ((((=) :num->num->bool) (y :num)) (z :num)))
                           (t :term)) ((v :num->term) (y :num)))))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          ((V :num->term) (z :num)))) (a0 :term))))))
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (z :num))
                       ((FVT :term->num->bool) (a1 :term)))))
                    ((((=) :term->term->bool)
                      (((termsubst :(num->term)->term->term)
                        (\(y :num).
                         ((((COND :bool->term->term->term)
                            ((((=) :num->num->bool) (y :num)) (x :num)))
                           (t :term)) ((v :num->term) (y :num)))))
                       (a1 :term)))
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (z :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         ((V :num->term) (z :num)))) (a1 :term)))))))
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((\/) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (z :num))
                       ((FVT :term->num->bool) (a0 :term))))
                     ((((IN) :num->(num->bool)->bool) (z :num))
                      ((FVT :term->num->bool) (a1 :term))))))
                  ((((=) :term->term->bool)
                    ((((++) :term->term->term)
                      (((termsubst :(num->term)->term->term)
                        (\(y :num).
                         ((((COND :bool->term->term->term)
                            ((((=) :num->num->bool) (y :num)) (x :num)))
                           (t :term)) ((v :num->term) (y :num)))))
                       (a0 :term)))
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (x :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (a1 :term))))
                   ((((++) :term->term->term)
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (z :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         ((V :num->term) (z :num)))) (a0 :term))))
                    (((termsubst :(num->term)->term->term)
                      (\(y :num).
                       ((((COND :bool->term->term->term)
                          ((((=) :num->num->bool) (y :num)) (z :num)))
                         (t :term)) ((v :num->term) (y :num)))))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        ((V :num->term) (z :num)))) (a1 :term))))))))))))
           (((!) :(term->bool)->bool)
            (\(a0 :term).
             (((!) :(term->bool)->bool)
              (\(a1 :term).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (z :num))
                       ((FVT :term->num->bool) (a0 :term)))))
                    ((((=) :term->term->bool)
                      (((termsubst :(num->term)->term->term)
                        (\(y :num).
                         ((((COND :bool->term->term->term)
                            ((((=) :num->num->bool) (y :num)) (x :num)))
                           (t :term)) ((v :num->term) (y :num)))))
                       (a0 :term)))
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (z :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         ((V :num->term) (z :num)))) (a0 :term))))))
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (z :num))
                      ((FVT :term->num->bool) (a1 :term)))))
                   ((((=) :term->term->bool)
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (x :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (a1 :term)))
                    (((termsubst :(num->term)->term->term)
                      (\(y :num).
                       ((((COND :bool->term->term->term)
                          ((((=) :num->num->bool) (y :num)) (z :num)))
                         (t :term)) ((v :num->term) (y :num)))))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        ((V :num->term) (z :num)))) (a1 :term)))))))
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((\/) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (z :num))
                      ((FVT :term->num->bool) (a0 :term))))
                    ((((IN) :num->(num->bool)->bool) (z :num))
                     ((FVT :term->num->bool) (a1 :term))))))
                 ((((=) :term->term->bool)
                   ((((**) :term->term->term)
                     (((termsubst :(num->term)->term->term)
                       (\(y :num).
                        ((((COND :bool->term->term->term)
                           ((((=) :num->num->bool) (y :num)) (x :num)))
                          (t :term)) ((v :num->term) (y :num)))))
                      (a0 :term)))
                    (((termsubst :(num->term)->term->term)
                      (\(y :num).
                       ((((COND :bool->term->term->term)
                          ((((=) :num->num->bool) (y :num)) (x :num)))
                         (t :term)) ((v :num->term) (y :num)))))
                     (a1 :term))))
                  ((((**) :term->term->term)
                    (((termsubst :(num->term)->term->term)
                      (\(y :num).
                       ((((COND :bool->term->term->term)
                          ((((=) :num->num->bool) (y :num)) (z :num)))
                         (t :term)) ((v :num->term) (y :num)))))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        ((V :num->term) (z :num)))) (a0 :term))))
                   (((termsubst :(num->term)->term->term)
                     (\(y :num).
                      ((((COND :bool->term->term->term)
                         ((((=) :num->num->bool) (y :num)) (z :num)))
                        (t :term)) ((v :num->term) (y :num)))))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       ((V :num->term) (z :num)))) (a1 :term)))))))))))))) [5]
          by MESON_TAC [termsubst; ASSIGN];
        ((((/\) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((FVT :term->num->bool) (Z :term)))))
           ((((=) :term->term->bool)
             (((termsubst :(num->term)->term->term)
               (((((|->) :num->term->(num->term)->num->term) (x :num))
                 (t :term)) (v :num->term))) (Z :term)))
            (((termsubst :(num->term)->term->term)
              (((((|->) :num->term->(num->term)->num->term) (z :num))
                (t :term)) (v :num->term)))
             (((termsubst :(num->term)->term->term)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (Z :term))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(a :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((IN) :num->(num->bool)->bool) (z :num))
                 ((FVT :term->num->bool) ((V :num->term) (a :num))))))
              ((((=) :term->term->bool)
                (((termsubst :(num->term)->term->term)
                  (((((|->) :num->term->(num->term)->num->term)
                     (x :num)) (t :term)) (v :num->term)))
                 ((V :num->term) (a :num))))
               (((termsubst :(num->term)->term->term)
                 (((((|->) :num->term->(num->term)->num->term)
                    (z :num)) (t :term)) (v :num->term)))
                (((termsubst :(num->term)->term->term)
                  ((((|=>) :num->term->num->term) (x :num))
                   ((V :num->term) (z :num))))
                 ((V :num->term) (a :num)))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(term->bool)->bool)
             (\(a :term).
              ((((==>) :bool->bool->bool)
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((IN) :num->(num->bool)->bool) (z :num))
                    ((FVT :term->num->bool) (a :term)))))
                 ((((=) :term->term->bool)
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (x :num)) (t :term)) (v :num->term)))
                    (a :term)))
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (z :num)) (t :term)) (v :num->term)))
                   (((termsubst :(num->term)->term->term)
                     ((((|=>) :num->term->num->term) (x :num))
                      ((V :num->term) (z :num)))) (a :term))))))
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((IN) :num->(num->bool)->bool) (z :num))
                   ((FVT :term->num->bool)
                    ((Suc :term->term) (a :term))))))
                ((((=) :term->term->bool)
                  (((termsubst :(num->term)->term->term)
                    (((((|->) :num->term->(num->term)->num->term)
                       (x :num)) (t :term)) (v :num->term)))
                   ((Suc :term->term) (a :term))))
                 (((termsubst :(num->term)->term->term)
                   (((((|->) :num->term->(num->term)->num->term)
                      (z :num)) (t :term)) (v :num->term)))
                  (((termsubst :(num->term)->term->term)
                    ((((|=>) :num->term->num->term) (x :num))
                     ((V :num->term) (z :num))))
                   ((Suc :term->term) (a :term))))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(term->bool)->bool)
              (\(a0 :term).
               (((!) :(term->bool)->bool)
                (\(a1 :term).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((IN) :num->(num->bool)->bool) (z :num))
                         ((FVT :term->num->bool) (a0 :term)))))
                      ((((=) :term->term->bool)
                        (((termsubst :(num->term)->term->term)
                          (((((|->) :num->term->(num->term)->num->term)
                             (x :num)) (t :term)) (v :num->term)))
                         (a0 :term)))
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (z :num)) (t :term)) (v :num->term)))
                        (((termsubst :(num->term)->term->term)
                          ((((|=>) :num->term->num->term) (x :num))
                           ((V :num->term) (z :num)))) (a0 :term))))))
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (z :num))
                        ((FVT :term->num->bool) (a1 :term)))))
                     ((((=) :term->term->bool)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a1 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (z :num)) (t :term)) (v :num->term)))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          ((V :num->term) (z :num)))) (a1 :term)))))))
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :num->(num->bool)->bool) (z :num))
                      ((FVT :term->num->bool)
                       ((((++) :term->term->term) (a0 :term))
                        (a1 :term))))))
                   ((((=) :term->term->bool)
                     (((termsubst :(num->term)->term->term)
                       (((((|->) :num->term->(num->term)->num->term)
                          (x :num)) (t :term)) (v :num->term)))
                      ((((++) :term->term->term) (a0 :term))
                       (a1 :term))))
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (z :num)) (t :term)) (v :num->term)))
                     (((termsubst :(num->term)->term->term)
                       ((((|=>) :num->term->num->term) (x :num))
                        ((V :num->term) (z :num))))
                      ((((++) :term->term->term) (a0 :term))
                       (a1 :term))))))))))))
            (((!) :(term->bool)->bool)
             (\(a0 :term).
              (((!) :(term->bool)->bool)
               (\(a1 :term).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :num->(num->bool)->bool) (z :num))
                        ((FVT :term->num->bool) (a0 :term)))))
                     ((((=) :term->term->bool)
                       (((termsubst :(num->term)->term->term)
                         (((((|->) :num->term->(num->term)->num->term)
                            (x :num)) (t :term)) (v :num->term)))
                        (a0 :term)))
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (z :num)) (t :term)) (v :num->term)))
                       (((termsubst :(num->term)->term->term)
                         ((((|=>) :num->term->num->term) (x :num))
                          ((V :num->term) (z :num)))) (a0 :term))))))
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :num->(num->bool)->bool) (z :num))
                       ((FVT :term->num->bool) (a1 :term)))))
                    ((((=) :term->term->bool)
                      (((termsubst :(num->term)->term->term)
                        (((((|->) :num->term->(num->term)->num->term)
                           (x :num)) (t :term)) (v :num->term)))
                       (a1 :term)))
                     (((termsubst :(num->term)->term->term)
                       (((((|->) :num->term->(num->term)->num->term)
                          (z :num)) (t :term)) (v :num->term)))
                      (((termsubst :(num->term)->term->term)
                        ((((|=>) :num->term->num->term) (x :num))
                         ((V :num->term) (z :num)))) (a1 :term)))))))
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((IN) :num->(num->bool)->bool) (z :num))
                     ((FVT :term->num->bool)
                      ((((**) :term->term->term) (a0 :term))
                       (a1 :term))))))
                  ((((=) :term->term->bool)
                    (((termsubst :(num->term)->term->term)
                      (((((|->) :num->term->(num->term)->num->term)
                         (x :num)) (t :term)) (v :num->term)))
                     ((((**) :term->term->term) (a0 :term)) (a1 :term))))
                   (((termsubst :(num->term)->term->term)
                     (((((|->) :num->term->(num->term)->num->term)
                        (z :num)) (t :term)) (v :num->term)))
                    (((termsubst :(num->term)->term->term)
                      ((((|=>) :num->term->num->term) (x :num))
                       ((V :num->term) (z :num))))
                     ((((**) :term->term->term) (a0 :term)) (a1 :term))))))))))))))) [6]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termsubst; ASSIGN; valmod; FVT; IN_SING; IN_UNION]),5;
      qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),6;
    qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let TERMSUBST_TWICE = Miz3_inline.prove
 (`!x z t s. ~(z IN FVT s)
             ==> (termsubst (x |=> t) s =
                  termsubst (z |=> t) (termsubst (x |=> V z) s))`,
  ("@binding:Arithmetic/derived.ml:572:4:TERMSUBST_TWICE:0", {miz|(((!) :(num->bool)->bool)
 (\(x :num).
  (((!) :(num->bool)->bool)
   (\(z :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(s :term).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (z :num))
            ((FVT :term->num->bool) (s :term)))))
         ((((=) :term->term->bool)
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (s :term)))
          (((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z :num)) (t :term)))
           (((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (x :num))
              ((V :num->term) (z :num)))) (s :term))))))))))))) [1] by MESON_TAC [assign; TERMSUBST_TWICE_GENERAL];
|miz}));;

let FORMSUBST_TWICE_GENERAL = Miz3_inline.prove
 (`!p i j.
        (!x. x IN VARS p ==> safe_for x i)
        ==> formsubst j (formsubst i p) = formsubst (termsubst j o i) p`,
  ("@binding:Arithmetic/derived.ml:578:4:FORMSUBST_TWICE_GENERAL:0", {miz|!p i j.
    (!x. x IN VARS p ==> safe_for x i)
    ==> formsubst j (formsubst i p) = formsubst (termsubst j o i) p [1]
proof
  !p x.
      (!i j.
           (!x. x IN VARS p ==> safe_for x i)
           ==> formsubst j (formsubst i p) =
               formsubst (termsubst j o i) p)
      ==> (!i j.
               safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
               ==> (let z =
                        (if ?y.
                                y IN
                                FV (!! x (formsubst ((x |-> V x) i) p)) /\
                                x IN FVT (j y)
                         then VARIANT
                              (FV
                              (formsubst ((x |-> V x) j)
                              (formsubst ((x |-> V x) i) p)))
                         else x) in
                    !! z
                    (formsubst ((x |-> V z) j)
                    (formsubst ((x |-> V x) i) p))) =
                   (let z =
                        (if ?y.
                                y IN FV (!! x p) /\
                                x IN FVT ((termsubst j o i) y)
                         then VARIANT
                              (FV
                              (formsubst
                               ((x |-> V x) (termsubst j o i))
                              p))
                         else x) in
                    !! z (formsubst ((x |-> V z) (termsubst j o i)) p))) [2]
  proof
    let p be form;
    let x be num;
    (!i j.
    (!x. x IN VARS p ==> safe_for x i)
    ==> formsubst j (formsubst i p) = formsubst (termsubst j o i) p)
    ==> (!i j.
    safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
    ==> (let z =
            (if ?y.
                    y IN FV (!! x (formsubst ((x |-> V x) i) p)) /\
                    x IN FVT (j y)
             then VARIANT
                  (FV
                  (formsubst ((x |-> V x) j)
                  (formsubst ((x |-> V x) i) p)))
             else x) in
        !! z (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
       (let z =
            (if ?y. y IN FV (!! x p) /\ x IN FVT ((termsubst j o i) y)
             then VARIANT
                  (FV (formsubst ((x |-> V x) (termsubst j o i)) p))
             else x) in
        !! z (formsubst ((x |-> V z) (termsubst j o i)) p))) [3]
    proof
      assume !i j.
                 (!x. x IN VARS p ==> safe_for x i)
                 ==> formsubst j (formsubst i p) =
                     formsubst (termsubst j o i) p [4];
      !j i.
          safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
          ==> (let z =
                   (if ?y.
                           y IN FV (!! x (formsubst ((x |-> V x) i) p)) /\
                           x IN FVT (j y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) j)
                         (formsubst ((x |-> V x) i) p)))
                    else x) in
               !! z
               (formsubst ((x |-> V z) j)
               (formsubst ((x |-> V x) i) p))) =
              (let z =
                   (if ?y.
                           y IN FV (!! x p) /\
                           x IN FVT ((termsubst j o i) y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) (termsubst j o i)) p))
                    else x) in
               !! z (formsubst ((x |-> V z) (termsubst j o i)) p)) [5]
      proof
        let j i be num->term;
        (!x. x IN VARS p ==> safe_for x i)
        ==> safe_for x i
        ==> (let z =
                 (if ?y.
                         y IN FV (!! x (formsubst ((x |-> V x) i) p)) /\
                         x IN FVT (j y)
                  then VARIANT
                       (FV
                       (formsubst ((x |-> V x) j)
                       (formsubst ((x |-> V x) i) p)))
                  else x) in
             !! z
             (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
            (let z =
                 (if ?y.
                         y IN FV (!! x p) /\
                         x IN FVT ((termsubst j o i) y)
                  then VARIANT
                       (FV
                       (formsubst ((x |-> V x) (termsubst j o i)) p))
                  else x) in
             !! z (formsubst ((x |-> V z) (termsubst j o i)) p)) [6]
        proof
          assume !x. x IN VARS p ==> safe_for x i [7];
          assume safe_for x i [8];
          !z.
              VARIANT
              {x' | ?y.
                        y IN FV p /\
                        x' IN FVT ((x |-> V x) (termsubst j o i) y)} =
              z
              ==> (?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y')))
              ==> !! z
                  (formsubst ((x |-> V z) j)
                  (formsubst ((x |-> V x) i) p)) =
                  !! z (formsubst ((x |-> V z) (termsubst j o i)) p) [9]
          proof
            let z be num;
            assume VARIANT
                   {x' | ?y.
                             y IN FV p /\
                             x' IN
                             FVT ((x |-> V x) (termsubst j o i) y)} =
                   z [10];
            assume ?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y')) [11];
            !y.
                y IN FV p
                ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) y =
                    (x |-> V z) (termsubst j o i) y [12]
            proof
              let y be num;
              y IN FV p
              ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) y =
                  (x |-> V z) (termsubst j o i) y [13]
              proof
                assume y IN FV p [14];
                y = x
                ==> termsubst ((x |-> V z) j) (V x) =
                    (if T then V z else termsubst j (i y)) [15]
                proof
                  assume y = x [16];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; VALMOD]),8,7,11,10,14,16;
                ~(y = x)
                ==> termsubst ((x |-> V z) j) (i y) =
                    (if F then V z else termsubst j (i y)) [17]
                proof
                  assume ~(y = x) [18];
                  !w. w IN FVT (i y) ==> (x |-> V z) j w = j w [19]
                  proof
                    let w be num;
                    w = x ==> w IN FVT (i y) ==> V z = j w [20]
                    proof
                      assume w = x [21];
                      x IN FVT (i y) ==> V z = j x [22]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [safe_for]),8,7,11,10,14,18,21;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,11,10,14,18,21,22;
                    ~(w = x) ==> w IN FVT (i y) ==> j w = j w [23]
                    proof
                      assume ~(w = x) [24];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,11,10,14,18,24;
                    w IN FVT (i y)
                    ==> (if w = x then V z else j w) = j w [25]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,11,10,14,18,20,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD]),8,7,11,10,14,18,25;
                  !x'. x' IN FVT (i y) ==> (x |-> V z) j x' = j x' [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),8,7,11,10,14,18,19;
                  termsubst ((x |-> V z) j) (i y) = termsubst j (i y) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_EQ),8,7,11,10,14,18,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; VALMOD]),8,7,11,10,14,18,27;
                termsubst ((x |-> V z) j) (if y = x then V x else i y) =
                (if y = x then V z else termsubst j (i y)) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,11,10,14,15,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD; o_THM]),8,7,11,10,14,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),8,7,11,10,13;
            !x'.
                x' IN FV p
                ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) x' =
                    (x |-> V z) (termsubst j o i) x' [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),8,7,11,10,12;
            formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p =
            formsubst ((x |-> V z) (termsubst j o i)) p [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_EQ),8,7,11,10,29;
            formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
            formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p
            ==> formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p =
                formsubst ((x |-> V z) (termsubst j o i)) p [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),8,7,11,10,30;
            ((!x'. x' IN VARS p ==> safe_for x' ((x |-> V x) i))
             ==> formsubst ((x |-> V z) j)
                 (formsubst ((x |-> V x) i) p) =
                 formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i)
                 p)
            ==> formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
                formsubst ((x |-> V z) (termsubst j o i)) p [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [SAFE_FOR_VALMOD; FVT; IN_SING]),8,7,11,10,31;
            formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
            formsubst ((x |-> V z) (termsubst j o i)) p [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) th)) lhs) snd))),4,8,7,11,10,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,8,7,11,10,33;
          ~(?y.
                (y IN FV p /\ ~(y = x)) /\
                (?y'. y' IN FVT (i y) /\ x IN FVT (j y')))
          ==> !! x
              (formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p)) =
              !! x (formsubst ((x |-> V x) (termsubst j o i)) p) [34]
          proof
            assume ~(?y.
                         (y IN FV p /\ ~(y = x)) /\
                         (?y'. y' IN FVT (i y) /\ x IN FVT (j y'))) [35];
            !y.
                y IN FV p
                ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) y =
                    (x |-> V x) (termsubst j o i) y [36]
            proof
              let y be num;
              y IN FV p
              ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) y =
                  (x |-> V x) (termsubst j o i) y [37]
              proof
                assume y IN FV p [38];
                y = x
                ==> termsubst ((x |-> V x) j) (V x) =
                    (if T then V x else termsubst j (i y)) [39]
                proof
                  assume y = x [40];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; VALMOD]),8,7,35,38,40;
                ~(y = x)
                ==> termsubst ((x |-> V x) j) (i y) =
                    (if F then V x else termsubst j (i y)) [41]
                proof
                  assume ~(y = x) [42];
                  !w. w IN FVT (i y) ==> (x |-> V x) j w = j w [43]
                  proof
                    let w be num;
                    w = x ==> w IN FVT (i y) ==> V x = j w [44]
                    proof
                      assume w = x [45];
                      x IN FVT (i y) ==> V x = j x [46]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [safe_for]),8,7,35,38,42,45;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,35,38,42,45,46;
                    ~(w = x) ==> w IN FVT (i y) ==> j w = j w [47]
                    proof
                      assume ~(w = x) [48];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,35,38,42,48;
                    w IN FVT (i y)
                    ==> (if w = x then V x else j w) = j w [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,35,38,42,44,47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD]),8,7,35,38,42,49;
                  !x'. x' IN FVT (i y) ==> (x |-> V x) j x' = j x' [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),8,7,35,38,42,43;
                  termsubst ((x |-> V x) j) (i y) = termsubst j (i y) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_EQ),8,7,35,38,42,50;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; VALMOD]),8,7,35,38,42,51;
                termsubst ((x |-> V x) j) (if y = x then V x else i y) =
                (if y = x then V x else termsubst j (i y)) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),8,7,35,38,39,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD; o_THM]),8,7,35,38,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),8,7,35,37;
            !x'.
                x' IN FV p
                ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) x' =
                    (x |-> V x) (termsubst j o i) x' [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),8,7,35,36;
            formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p =
            formsubst ((x |-> V x) (termsubst j o i)) p [54]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_EQ),8,7,35,53;
            formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
            formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p
            ==> formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p =
                formsubst ((x |-> V x) (termsubst j o i)) p [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),8,7,35,54;
            ((!x'. x' IN VARS p ==> safe_for x' ((x |-> V x) i))
             ==> formsubst ((x |-> V x) j)
                 (formsubst ((x |-> V x) i) p) =
                 formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i)
                 p)
            ==> formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
                formsubst ((x |-> V x) (termsubst j o i)) p [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SAFE_FOR_VALMOD; FVT; IN_SING]),8,7,35,55;
            formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
            formsubst ((x |-> V x) (termsubst j o i)) p [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) th)) lhs) snd))),4,8,7,35,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,8,7,35,57;
          (let z =
               (if ?y.
                       ((?y'.
                             y' IN FV p /\ y IN FVT ((x |-> V x) i y')) /\
                        ~(y = x)) /\
                       x IN FVT (j y)
                then VARIANT
                     {x' | ?y.
                               (?y'.
                                    y' IN FV p /\
                                    y IN FVT ((x |-> V x) i y')) /\
                               x' IN FVT ((x |-> V x) j y)}
                else x) in
           !! z
           (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
          (let z =
               (if ?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y'))
                then VARIANT
                     {x' | ?y.
                               y IN FV p /\
                               x' IN
                               FVT ((x |-> V x) (termsubst j o i) y)}
                else x) in
           !! z (formsubst ((x |-> V z) (termsubst j o i)) p)) [58] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (thenl_
  (then_
     (then_
        (then_
           (thenl_
              (SUBGOAL_THEN
                 (parse_term
                    "(?y. ((?y'. y' IN FV p /\\ y IN FVT ((x |-> V x) i y')) /\\ ~(y = x)) /\\\n          x IN FVT (j y)) <=>\n    (?y. (y IN FV p /\\ ~(y = x)) /\\\n         (?y'. y' IN FVT (i y) /\\ x IN FVT (j y')))")
                 (fun th -> REWRITE_TAC [th]))
              [then_
                 (then_
                    (then_
                       (then_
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
                                                        (then_
                                                           (then_
                                                              (REWRITE_TAC
                                                                 [LEFT_AND_EXISTS_THM])
                                                              (ONCE_REWRITE_TAC
                                                                 [SWAP_EXISTS_THM]))
                                                           AP_TERM_TAC)
                                                        (GEN_REWRITE_TAC I
                                                           [FUN_EQ_THM]))
                                                     (X_GEN_TAC
                                                        (parse_term "y:num")))
                                                  (ASM_CASES_TAC
                                                     (parse_term "y IN FV p")))
                                               (ASM_REWRITE_TAC []))
                                            (ASM_CASES_TAC
                                               (parse_term "y:num = x")))
                                         (ASM_REWRITE_TAC []))
                                      [then_
                                         (ASM_REWRITE_TAC
                                            [VALMOD; FVT; IN_SING])
                                         (MESON_TAC []);
                                      ALL_TAC]) AP_TERM_TAC)
                                (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                             (X_GEN_TAC (parse_term "z:num")))
                          (ASM_CASES_TAC (parse_term "x IN FVT(j(z:num))")))
                       (ASM_REWRITE_TAC [])) (ASM_REWRITE_TAC [VALMOD]))
                 (ASM_MESON_TAC [safe_for]);
              ALL_TAC]) (CONV_TAC (ONCE_DEPTH_CONV let_CONV))) COND_CASES_TAC)
     (ASM_REWRITE_TAC []))
  [thenl_
     (SUBGOAL_THEN
        (parse_term
           "{x' | ?y. (?y'. y' IN FV p /\\ y IN FVT ((x |-> V x) i y')) /\\\n                x' IN FVT ((x |-> V x) j y)} =\n      {x' | ?y. y IN FV p /\\ x' IN FVT ((x |-> V x) (termsubst j o i) y)}")
        (fun th -> REWRITE_TAC [th]))
     [then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (REWRITE_TAC
                                               [EXTENSION; IN_ELIM_THM])
                                            (X_GEN_TAC (parse_term "z:num")))
                                         (REWRITE_TAC [LEFT_AND_EXISTS_THM]))
                                      (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]))
                                   AP_TERM_TAC)
                                (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                             (X_GEN_TAC (parse_term "y:num")))
                          (ASM_CASES_TAC (parse_term "y IN FV p")))
                       (ASM_REWRITE_TAC []))
                    (ASM_CASES_TAC (parse_term "y:num = x")))
                 (ASM_REWRITE_TAC []))
              (ASM_REWRITE_TAC [VALMOD; FVT; IN_SING; UNWIND_THM2]))
           (REWRITE_TAC [o_THM; TERMSUBST_FVT; IN_ELIM_THM]))
        (ASM_MESON_TAC [safe_for]);
     ABBREV_TAC
       (parse_term
          "z = VARIANT\n       {x' | ?y. y IN FV p /\\ x' IN FVT ((x |-> V x) (termsubst j o i) y)}")];
  ALL_TAC]),4,8,7,9,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FV; FORMSUBST_FV; TERMSUBST_FVT; o_THM; IN_ELIM_THM; IN_DELETE]),4,8,7,58;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num->term"; parse_term "j:num->term"]),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !a0 a1.
      (!i j.
           (!x. x IN VARS a1 ==> safe_for x i)
           ==> formsubst j (formsubst i a1) =
               formsubst (termsubst j o i) a1)
      ==> (!i j.
               safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
               ==> (let z =
                        (if ?y.
                                y IN
                                FV
                                (!! a0
                                (formsubst ((a0 |-> V a0) i) a1)) /\
                                a0 IN FVT (j y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) j)
                              (formsubst ((a0 |-> V a0) i) a1)))
                         else a0) in
                    !! z
                    (formsubst ((a0 |-> V z) j)
                    (formsubst ((a0 |-> V a0) i) a1))) =
                   (let z =
                        (if ?y.
                                y IN FV (!! a0 a1) /\
                                a0 IN FVT ((termsubst j o i) y)
                         then VARIANT
                              (FV
                              (formsubst
                               ((a0 |-> V a0) (termsubst j o i))
                              a1))
                         else a0) in
                    !! z
                    (formsubst ((a0 |-> V z) (termsubst j o i)) a1))) [59]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),2;
  !p x.
      (!i j.
           (!x. x IN VARS p ==> safe_for x i)
           ==> formsubst j (formsubst i p) =
               formsubst (termsubst j o i) p)
      ==> (!i j.
               safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
               ==> (let z =
                        (if ?y.
                                y IN
                                FV (?? x (formsubst ((x |-> V x) i) p)) /\
                                x IN FVT (j y)
                         then VARIANT
                              (FV
                              (formsubst ((x |-> V x) j)
                              (formsubst ((x |-> V x) i) p)))
                         else x) in
                    ?? z
                    (formsubst ((x |-> V z) j)
                    (formsubst ((x |-> V x) i) p))) =
                   (let z =
                        (if ?y.
                                y IN FV (?? x p) /\
                                x IN FVT ((termsubst j o i) y)
                         then VARIANT
                              (FV
                              (formsubst
                               ((x |-> V x) (termsubst j o i))
                              p))
                         else x) in
                    ?? z (formsubst ((x |-> V z) (termsubst j o i)) p))) [60]
  proof
    let p be form;
    let x be num;
    (!i j.
    (!x. x IN VARS p ==> safe_for x i)
    ==> formsubst j (formsubst i p) = formsubst (termsubst j o i) p)
    ==> (!i j.
    safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
    ==> (let z =
            (if ?y.
                    y IN FV (?? x (formsubst ((x |-> V x) i) p)) /\
                    x IN FVT (j y)
             then VARIANT
                  (FV
                  (formsubst ((x |-> V x) j)
                  (formsubst ((x |-> V x) i) p)))
             else x) in
        ?? z (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
       (let z =
            (if ?y. y IN FV (?? x p) /\ x IN FVT ((termsubst j o i) y)
             then VARIANT
                  (FV (formsubst ((x |-> V x) (termsubst j o i)) p))
             else x) in
        ?? z (formsubst ((x |-> V z) (termsubst j o i)) p))) [61]
    proof
      assume !i j.
                 (!x. x IN VARS p ==> safe_for x i)
                 ==> formsubst j (formsubst i p) =
                     formsubst (termsubst j o i) p [62];
      !j i.
          safe_for x i /\ (!x. x IN VARS p ==> safe_for x i)
          ==> (let z =
                   (if ?y.
                           y IN FV (?? x (formsubst ((x |-> V x) i) p)) /\
                           x IN FVT (j y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) j)
                         (formsubst ((x |-> V x) i) p)))
                    else x) in
               ?? z
               (formsubst ((x |-> V z) j)
               (formsubst ((x |-> V x) i) p))) =
              (let z =
                   (if ?y.
                           y IN FV (?? x p) /\
                           x IN FVT ((termsubst j o i) y)
                    then VARIANT
                         (FV
                         (formsubst ((x |-> V x) (termsubst j o i)) p))
                    else x) in
               ?? z (formsubst ((x |-> V z) (termsubst j o i)) p)) [63]
      proof
        let j i be num->term;
        (!x. x IN VARS p ==> safe_for x i)
        ==> safe_for x i
        ==> (let z =
                 (if ?y.
                         y IN FV (?? x (formsubst ((x |-> V x) i) p)) /\
                         x IN FVT (j y)
                  then VARIANT
                       (FV
                       (formsubst ((x |-> V x) j)
                       (formsubst ((x |-> V x) i) p)))
                  else x) in
             ?? z
             (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
            (let z =
                 (if ?y.
                         y IN FV (?? x p) /\
                         x IN FVT ((termsubst j o i) y)
                  then VARIANT
                       (FV
                       (formsubst ((x |-> V x) (termsubst j o i)) p))
                  else x) in
             ?? z (formsubst ((x |-> V z) (termsubst j o i)) p)) [64]
        proof
          assume !x. x IN VARS p ==> safe_for x i [65];
          assume safe_for x i [66];
          !z.
              VARIANT
              {x' | ?y.
                        y IN FV p /\
                        x' IN FVT ((x |-> V x) (termsubst j o i) y)} =
              z
              ==> (?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y')))
              ==> ?? z
                  (formsubst ((x |-> V z) j)
                  (formsubst ((x |-> V x) i) p)) =
                  ?? z (formsubst ((x |-> V z) (termsubst j o i)) p) [67]
          proof
            let z be num;
            assume VARIANT
                   {x' | ?y.
                             y IN FV p /\
                             x' IN
                             FVT ((x |-> V x) (termsubst j o i) y)} =
                   z [68];
            assume ?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y')) [69];
            !y.
                y IN FV p
                ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) y =
                    (x |-> V z) (termsubst j o i) y [70]
            proof
              let y be num;
              y IN FV p
              ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) y =
                  (x |-> V z) (termsubst j o i) y [71]
              proof
                assume y IN FV p [72];
                y = x
                ==> termsubst ((x |-> V z) j) (V x) =
                    (if T then V z else termsubst j (i y)) [73]
                proof
                  assume y = x [74];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; VALMOD]),66,65,69,68,72,74;
                ~(y = x)
                ==> termsubst ((x |-> V z) j) (i y) =
                    (if F then V z else termsubst j (i y)) [75]
                proof
                  assume ~(y = x) [76];
                  !w. w IN FVT (i y) ==> (x |-> V z) j w = j w [77]
                  proof
                    let w be num;
                    w = x ==> w IN FVT (i y) ==> V z = j w [78]
                    proof
                      assume w = x [79];
                      x IN FVT (i y) ==> V z = j x [80]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [safe_for]),66,65,69,68,72,76,79;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),66,65,69,68,72,76,79,80;
                    ~(w = x) ==> w IN FVT (i y) ==> j w = j w [81]
                    proof
                      assume ~(w = x) [82];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),66,65,69,68,72,76,82;
                    w IN FVT (i y)
                    ==> (if w = x then V z else j w) = j w [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),66,65,69,68,72,76,78,81;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD]),66,65,69,68,72,76,83;
                  !x'. x' IN FVT (i y) ==> (x |-> V z) j x' = j x' [84]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),66,65,69,68,72,76,77;
                  termsubst ((x |-> V z) j) (i y) = termsubst j (i y) [85]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_EQ),66,65,69,68,72,76,84;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; VALMOD]),66,65,69,68,72,76,85;
                termsubst ((x |-> V z) j) (if y = x then V x else i y) =
                (if y = x then V z else termsubst j (i y)) [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),66,65,69,68,72,73,75;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD; o_THM]),66,65,69,68,72,86;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),66,65,69,68,71;
            !x'.
                x' IN FV p
                ==> (termsubst ((x |-> V z) j) o (x |-> V x) i) x' =
                    (x |-> V z) (termsubst j o i) x' [87]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),66,65,69,68,70;
            formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p =
            formsubst ((x |-> V z) (termsubst j o i)) p [88]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_EQ),66,65,69,68,87;
            formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
            formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p
            ==> formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i) p =
                formsubst ((x |-> V z) (termsubst j o i)) p [89]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),66,65,69,68,88;
            ((!x'. x' IN VARS p ==> safe_for x' ((x |-> V x) i))
             ==> formsubst ((x |-> V z) j)
                 (formsubst ((x |-> V x) i) p) =
                 formsubst (termsubst ((x |-> V z) j) o (x |-> V x) i)
                 p)
            ==> formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
                formsubst ((x |-> V z) (termsubst j o i)) p [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [SAFE_FOR_VALMOD; FVT; IN_SING]),66,65,69,68,89;
            formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p) =
            formsubst ((x |-> V z) (termsubst j o i)) p [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) th)) lhs) snd))),62,66,65,69,68,90;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),62,66,65,69,68,91;
          ~(?y.
                (y IN FV p /\ ~(y = x)) /\
                (?y'. y' IN FVT (i y) /\ x IN FVT (j y')))
          ==> ?? x
              (formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p)) =
              ?? x (formsubst ((x |-> V x) (termsubst j o i)) p) [92]
          proof
            assume ~(?y.
                         (y IN FV p /\ ~(y = x)) /\
                         (?y'. y' IN FVT (i y) /\ x IN FVT (j y'))) [93];
            !y.
                y IN FV p
                ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) y =
                    (x |-> V x) (termsubst j o i) y [94]
            proof
              let y be num;
              y IN FV p
              ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) y =
                  (x |-> V x) (termsubst j o i) y [95]
              proof
                assume y IN FV p [96];
                y = x
                ==> termsubst ((x |-> V x) j) (V x) =
                    (if T then V x else termsubst j (i y)) [97]
                proof
                  assume y = x [98];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [termsubst; VALMOD]),66,65,93,96,98;
                ~(y = x)
                ==> termsubst ((x |-> V x) j) (i y) =
                    (if F then V x else termsubst j (i y)) [99]
                proof
                  assume ~(y = x) [100];
                  !w. w IN FVT (i y) ==> (x |-> V x) j w = j w [101]
                  proof
                    let w be num;
                    w = x ==> w IN FVT (i y) ==> V x = j w [102]
                    proof
                      assume w = x [103];
                      x IN FVT (i y) ==> V x = j x [104]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [safe_for]),66,65,93,96,100,103;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),66,65,93,96,100,103,104;
                    ~(w = x) ==> w IN FVT (i y) ==> j w = j w [105]
                    proof
                      assume ~(w = x) [106];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),66,65,93,96,100,106;
                    w IN FVT (i y)
                    ==> (if w = x then V x else j w) = j w [107]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),66,65,93,96,100,102,105;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD]),66,65,93,96,100,107;
                  !x'. x' IN FVT (i y) ==> (x |-> V x) j x' = j x' [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num")),66,65,93,96,100,101;
                  termsubst ((x |-> V x) j) (i y) = termsubst j (i y) [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_EQ),66,65,93,96,100,108;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; VALMOD]),66,65,93,96,100,109;
                termsubst ((x |-> V x) j) (if y = x then V x else i y) =
                (if y = x then V x else termsubst j (i y)) [110]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),66,65,93,96,97,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD; o_THM]),66,65,93,96,110;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),66,65,93,95;
            !x'.
                x' IN FV p
                ==> (termsubst ((x |-> V x) j) o (x |-> V x) i) x' =
                    (x |-> V x) (termsubst j o i) x' [111]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),66,65,93,94;
            formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p =
            formsubst ((x |-> V x) (termsubst j o i)) p [112]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_EQ),66,65,93,111;
            formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
            formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p
            ==> formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i) p =
                formsubst ((x |-> V x) (termsubst j o i)) p [113]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),66,65,93,112;
            ((!x'. x' IN VARS p ==> safe_for x' ((x |-> V x) i))
             ==> formsubst ((x |-> V x) j)
                 (formsubst ((x |-> V x) i) p) =
                 formsubst (termsubst ((x |-> V x) j) o (x |-> V x) i)
                 p)
            ==> formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
                formsubst ((x |-> V x) (termsubst j o i)) p [114]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SAFE_FOR_VALMOD; FVT; IN_SING]),66,65,93,113;
            formsubst ((x |-> V x) j) (formsubst ((x |-> V x) i) p) =
            formsubst ((x |-> V x) (termsubst j o i)) p [115]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) th)) lhs) snd))),62,66,65,93,114;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),62,66,65,93,115;
          (let z =
               (if ?y.
                       ((?y'.
                             y' IN FV p /\ y IN FVT ((x |-> V x) i y')) /\
                        ~(y = x)) /\
                       x IN FVT (j y)
                then VARIANT
                     {x' | ?y.
                               (?y'.
                                    y' IN FV p /\
                                    y IN FVT ((x |-> V x) i y')) /\
                               x' IN FVT ((x |-> V x) j y)}
                else x) in
           ?? z
           (formsubst ((x |-> V z) j) (formsubst ((x |-> V x) i) p))) =
          (let z =
               (if ?y.
                       (y IN FV p /\ ~(y = x)) /\
                       (?y'. y' IN FVT (i y) /\ x IN FVT (j y'))
                then VARIANT
                     {x' | ?y.
                               y IN FV p /\
                               x' IN
                               FVT ((x |-> V x) (termsubst j o i) y)}
                else x) in
           ?? z (formsubst ((x |-> V z) (termsubst j o i)) p)) [116] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (thenl_
  (then_
     (then_
        (then_
           (thenl_
              (SUBGOAL_THEN
                 (parse_term
                    "(?y. ((?y'. y' IN FV p /\\ y IN FVT ((x |-> V x) i y')) /\\ ~(y = x)) /\\\n          x IN FVT (j y)) <=>\n    (?y. (y IN FV p /\\ ~(y = x)) /\\\n         (?y'. y' IN FVT (i y) /\\ x IN FVT (j y')))")
                 (fun th -> REWRITE_TAC [th]))
              [then_
                 (then_
                    (then_
                       (then_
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
                                                        (then_
                                                           (then_
                                                              (REWRITE_TAC
                                                                 [LEFT_AND_EXISTS_THM])
                                                              (ONCE_REWRITE_TAC
                                                                 [SWAP_EXISTS_THM]))
                                                           AP_TERM_TAC)
                                                        (GEN_REWRITE_TAC I
                                                           [FUN_EQ_THM]))
                                                     (X_GEN_TAC
                                                        (parse_term "y:num")))
                                                  (ASM_CASES_TAC
                                                     (parse_term "y IN FV p")))
                                               (ASM_REWRITE_TAC []))
                                            (ASM_CASES_TAC
                                               (parse_term "y:num = x")))
                                         (ASM_REWRITE_TAC []))
                                      [then_
                                         (ASM_REWRITE_TAC
                                            [VALMOD; FVT; IN_SING])
                                         (MESON_TAC []);
                                      ALL_TAC]) AP_TERM_TAC)
                                (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                             (X_GEN_TAC (parse_term "z:num")))
                          (ASM_CASES_TAC (parse_term "x IN FVT(j(z:num))")))
                       (ASM_REWRITE_TAC [])) (ASM_REWRITE_TAC [VALMOD]))
                 (ASM_MESON_TAC [safe_for]);
              ALL_TAC]) (CONV_TAC (ONCE_DEPTH_CONV let_CONV))) COND_CASES_TAC)
     (ASM_REWRITE_TAC []))
  [thenl_
     (SUBGOAL_THEN
        (parse_term
           "{x' | ?y. (?y'. y' IN FV p /\\ y IN FVT ((x |-> V x) i y')) /\\\n                x' IN FVT ((x |-> V x) j y)} =\n      {x' | ?y. y IN FV p /\\ x' IN FVT ((x |-> V x) (termsubst j o i) y)}")
        (fun th -> REWRITE_TAC [th]))
     [then_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (REWRITE_TAC
                                               [EXTENSION; IN_ELIM_THM])
                                            (X_GEN_TAC (parse_term "z:num")))
                                         (REWRITE_TAC [LEFT_AND_EXISTS_THM]))
                                      (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]))
                                   AP_TERM_TAC)
                                (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                             (X_GEN_TAC (parse_term "y:num")))
                          (ASM_CASES_TAC (parse_term "y IN FV p")))
                       (ASM_REWRITE_TAC []))
                    (ASM_CASES_TAC (parse_term "y:num = x")))
                 (ASM_REWRITE_TAC []))
              (ASM_REWRITE_TAC [VALMOD; FVT; IN_SING; UNWIND_THM2]))
           (REWRITE_TAC [o_THM; TERMSUBST_FVT; IN_ELIM_THM]))
        (ASM_MESON_TAC [safe_for]);
     ABBREV_TAC
       (parse_term
          "z = VARIANT\n       {x' | ?y. y IN FV p /\\ x' IN FVT ((x |-> V x) (termsubst j o i) y)}")];
  ALL_TAC]),62,66,65,67,92;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FV; FORMSUBST_FV; TERMSUBST_FVT; o_THM; IN_ELIM_THM; IN_DELETE]),62,66,65,116;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),62,64;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num->term"; parse_term "j:num->term"]),62,63;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),61;
  !a0 a1.
      (!i j.
           (!x. x IN VARS a1 ==> safe_for x i)
           ==> formsubst j (formsubst i a1) =
               formsubst (termsubst j o i) a1)
      ==> (!i j.
               safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
               ==> (let z =
                        (if ?y.
                                y IN
                                FV
                                (?? a0
                                (formsubst ((a0 |-> V a0) i) a1)) /\
                                a0 IN FVT (j y)
                         then VARIANT
                              (FV
                              (formsubst ((a0 |-> V a0) j)
                              (formsubst ((a0 |-> V a0) i) a1)))
                         else a0) in
                    ?? z
                    (formsubst ((a0 |-> V z) j)
                    (formsubst ((a0 |-> V a0) i) a1))) =
                   (let z =
                        (if ?y.
                                y IN FV (?? a0 a1) /\
                                a0 IN FVT ((termsubst j o i) y)
                         then VARIANT
                              (FV
                              (formsubst
                               ((a0 |-> V a0) (termsubst j o i))
                              a1))
                         else a0) in
                    ?? z
                    (formsubst ((a0 |-> V z) (termsubst j o i)) a1))) [117]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num"; parse_term "p:form"]),60;
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> (let z =
                         (if ?y.
                                 y IN
                                 FV
                                 (!! a0
                                 (formsubst ((a0 |-> V a0) i) a1)) /\
                                 a0 IN FVT (j y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) j)
                               (formsubst ((a0 |-> V a0) i) a1)))
                          else a0) in
                     !! z
                     (formsubst ((a0 |-> V z) j)
                     (formsubst ((a0 |-> V a0) i) a1))) =
                    (let z =
                         (if ?y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT ((termsubst j o i) y)
                          then VARIANT
                               (FV
                               (formsubst
                                ((a0 |-> V a0) (termsubst j o i))
                               a1))
                          else a0) in
                     !! z
                     (formsubst ((a0 |-> V z) (termsubst j o i)) a1)))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> (let z =
                         (if ?y.
                                 y IN
                                 FV
                                 (?? a0
                                 (formsubst ((a0 |-> V a0) i) a1)) /\
                                 a0 IN FVT (j y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) j)
                               (formsubst ((a0 |-> V a0) i) a1)))
                          else a0) in
                     ?? z
                     (formsubst ((a0 |-> V z) j)
                     (formsubst ((a0 |-> V a0) i) a1))) =
                    (let z =
                         (if ?y.
                                 y IN FV (?? a0 a1) /\
                                 a0 IN FVT ((termsubst j o i) y)
                          then VARIANT
                               (FV
                               (formsubst
                                ((a0 |-> V a0) (termsubst j o i))
                               a1))
                          else a0) in
                     ?? z
                     (formsubst ((a0 |-> V z) (termsubst j o i)) a1)))) [118]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),59,117;
  (!a.
       (!i j.
            (!x. x IN VARS a ==> safe_for x i)
            ==> formsubst j (formsubst i a) =
                formsubst (termsubst j o i) a)
       ==> (!i j.
                (!x. x IN VARS a ==> safe_for x i)
                ==> Not (formsubst j (formsubst i a)) =
                    Not (formsubst (termsubst j o i) a))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i a0) &&
                    formsubst j (formsubst i a1) =
                    formsubst (termsubst j o i) a0 &&
                    formsubst (termsubst j o i) a1)) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i a0) ||
                    formsubst j (formsubst i a1) =
                    formsubst (termsubst j o i) a0 ||
                    formsubst (termsubst j o i) a1)) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i a0) -->
                    formsubst j (formsubst i a1) =
                    formsubst (termsubst j o i) a0 -->
                    formsubst (termsubst j o i) a1)) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i a0) <->
                    formsubst j (formsubst i a1) =
                    formsubst (termsubst j o i) a0 <->
                    formsubst (termsubst j o i) a1)) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> (let z =
                         (if ?y.
                                 y IN
                                 FV
                                 (!! a0
                                 (formsubst ((a0 |-> V a0) i) a1)) /\
                                 a0 IN FVT (j y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) j)
                               (formsubst ((a0 |-> V a0) i) a1)))
                          else a0) in
                     !! z
                     (formsubst ((a0 |-> V z) j)
                     (formsubst ((a0 |-> V a0) i) a1))) =
                    (let z =
                         (if ?y.
                                 y IN FV (!! a0 a1) /\
                                 a0 IN FVT ((termsubst j o i) y)
                          then VARIANT
                               (FV
                               (formsubst
                                ((a0 |-> V a0) (termsubst j o i))
                               a1))
                          else a0) in
                     !! z
                     (formsubst ((a0 |-> V z) (termsubst j o i)) a1)))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> (let z =
                         (if ?y.
                                 y IN
                                 FV
                                 (?? a0
                                 (formsubst ((a0 |-> V a0) i) a1)) /\
                                 a0 IN FVT (j y)
                          then VARIANT
                               (FV
                               (formsubst ((a0 |-> V a0) j)
                               (formsubst ((a0 |-> V a0) i) a1)))
                          else a0) in
                     ?? z
                     (formsubst ((a0 |-> V z) j)
                     (formsubst ((a0 |-> V a0) i) a1))) =
                    (let z =
                         (if ?y.
                                 y IN FV (?? a0 a1) /\
                                 a0 IN FVT ((termsubst j o i) y)
                          then VARIANT
                               (FV
                               (formsubst
                                ((a0 |-> V a0) (termsubst j o i))
                               a1))
                          else a0) in
                     ?? z
                     (formsubst ((a0 |-> V z) (termsubst j o i)) a1)))) [119]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),118;
  (!i j.
       formsubst j (formsubst i False) =
       formsubst (termsubst j o i) False) /\
  (!i j.
       formsubst j (formsubst i True) =
       formsubst (termsubst j o i) True) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 === a1)) =
           formsubst (termsubst j o i) (a0 === a1)) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 << a1)) =
           formsubst (termsubst j o i) (a0 << a1)) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 <<= a1)) =
           formsubst (termsubst j o i) (a0 <<= a1)) /\
  (!a.
       (!i j.
            (!x. x IN VARS a ==> safe_for x i)
            ==> formsubst j (formsubst i a) =
                formsubst (termsubst j o i) a)
       ==> (!i j.
                (!x. x IN VARS a ==> safe_for x i)
                ==> formsubst j (formsubst i (Not a)) =
                    formsubst (termsubst j o i) (Not a))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 && a1)) =
                    formsubst (termsubst j o i) (a0 && a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 || a1)) =
                    formsubst (termsubst j o i) (a0 || a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 --> a1)) =
                    formsubst (termsubst j o i) (a0 --> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 <-> a1)) =
                    formsubst (termsubst j o i) (a0 <-> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j
                    (!! a0 (formsubst ((a0 |-> V a0) i) a1)) =
                    formsubst (termsubst j o i) (!! a0 a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j
                    (?? a0 (formsubst ((a0 |-> V a0) i) a1)) =
                    formsubst (termsubst j o i) (?? a0 a1))) [120]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; TERMSUBST_TERMSUBST]),119;
  (!i j.
       formsubst j (formsubst i False) =
       formsubst (termsubst j o i) False) /\
  (!i j.
       formsubst j (formsubst i True) =
       formsubst (termsubst j o i) True) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 === a1)) =
           formsubst (termsubst j o i) (a0 === a1)) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 << a1)) =
           formsubst (termsubst j o i) (a0 << a1)) /\
  (!a0 a1 i j.
       (!x. x IN FVT a0 ==> safe_for x i) /\
       (!x. x IN FVT a1 ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 <<= a1)) =
           formsubst (termsubst j o i) (a0 <<= a1)) /\
  (!a.
       (!i j.
            (!x. x IN VARS a ==> safe_for x i)
            ==> formsubst j (formsubst i a) =
                formsubst (termsubst j o i) a)
       ==> (!i j.
                (!x. x IN VARS a ==> safe_for x i)
                ==> formsubst j (formsubst i (Not a)) =
                    formsubst (termsubst j o i) (Not a))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 && a1)) =
                    formsubst (termsubst j o i) (a0 && a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 || a1)) =
                    formsubst (termsubst j o i) (a0 || a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 --> a1)) =
                    formsubst (termsubst j o i) (a0 --> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS a0 ==> safe_for x i) /\
                (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 <-> a1)) =
                    formsubst (termsubst j o i) (a0 <-> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (!! a0 a1)) =
                    formsubst (termsubst j o i) (!! a0 a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                safe_for a0 i /\ (!x. x IN VARS a1 ==> safe_for x i)
                ==> formsubst j (formsubst i (?? a0 a1)) =
                    formsubst (termsubst j o i) (?? a0 a1))) [121]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FORMSUBST_SAFE_FOR]),120;
  (!i j.
       (!x. x IN VARS False ==> safe_for x i)
       ==> formsubst j (formsubst i False) =
           formsubst (termsubst j o i) False) /\
  (!i j.
       (!x. x IN VARS True ==> safe_for x i)
       ==> formsubst j (formsubst i True) =
           formsubst (termsubst j o i) True) /\
  (!a0 a1 i j.
       (!x. x IN VARS (a0 === a1) ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 === a1)) =
           formsubst (termsubst j o i) (a0 === a1)) /\
  (!a0 a1 i j.
       (!x. x IN VARS (a0 << a1) ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 << a1)) =
           formsubst (termsubst j o i) (a0 << a1)) /\
  (!a0 a1 i j.
       (!x. x IN VARS (a0 <<= a1) ==> safe_for x i)
       ==> formsubst j (formsubst i (a0 <<= a1)) =
           formsubst (termsubst j o i) (a0 <<= a1)) /\
  (!a.
       (!i j.
            (!x. x IN VARS a ==> safe_for x i)
            ==> formsubst j (formsubst i a) =
                formsubst (termsubst j o i) a)
       ==> (!i j.
                (!x. x IN VARS (Not a) ==> safe_for x i)
                ==> formsubst j (formsubst i (Not a)) =
                    formsubst (termsubst j o i) (Not a))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (a0 && a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 && a1)) =
                    formsubst (termsubst j o i) (a0 && a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (a0 || a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 || a1)) =
                    formsubst (termsubst j o i) (a0 || a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (a0 --> a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 --> a1)) =
                    formsubst (termsubst j o i) (a0 --> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a0 ==> safe_for x i)
            ==> formsubst j (formsubst i a0) =
                formsubst (termsubst j o i) a0) /\
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (a0 <-> a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (a0 <-> a1)) =
                    formsubst (termsubst j o i) (a0 <-> a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (!! a0 a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (!! a0 a1)) =
                    formsubst (termsubst j o i) (!! a0 a1))) /\
  (!a0 a1.
       (!i j.
            (!x. x IN VARS a1 ==> safe_for x i)
            ==> formsubst j (formsubst i a1) =
                formsubst (termsubst j o i) a1)
       ==> (!i j.
                (!x. x IN VARS (?? a0 a1) ==> safe_for x i)
                ==> formsubst j (formsubst i (?? a0 a1)) =
                    formsubst (termsubst j o i) (?? a0 a1))) [122] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [VARS;
  FORALL_IN_INSERT;
  IN_UNION;
  NOT_IN_EMPTY;
  FORALL_AND_THM;
  TAUT (parse_term "p \\/ q ==> r <=> (p ==> r) /\\ (q ==> r)")]),121;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCT),122;
|miz}));;

let FORMSUBST_TWICE = Miz3_inline.prove
 (`!z p x t. ~(z IN VARS p)
             ==> (formsubst (z |=> t) (formsubst (x |=> V z) p) =
                  formsubst (x |=> t) p)`,
  ("@binding:Arithmetic/derived.ml:643:4:FORMSUBST_TWICE:0", {miz|(((!) :(num->bool)->bool)
 (\(z :num).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (z :num))
            ((VARS :form->num->bool) (p :form)))))
         ((((=) :form->form->bool)
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (z :num)) (t :term)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form)))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(z :num).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (z :num))
              ((VARS :form->num->bool) (p :form)))))
           ((((=) :form->form->bool)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (z :num)) (t :term)))
              (((formsubst :(num->term)->form->form)
                ((((|=>) :num->term->num->term) (x :num))
                 ((V :num->term) (z :num)))) (p :form))))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))
             (p :form)))))))))))) [2]
  proof
    let z x be num;
    let t be term;
    let p be form;
    assume ~((z:num) IN (VARS:form->num->bool) (p:form)) [3];
    !(x':num).
        (x':num) IN (VARS:form->num->bool) (p:form)
        ==> (x':num) = (z:num)
        ==> (x:num) = (x':num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    (((!) :(num->bool)->bool)
     (\(x' :num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (x' :num))
         ((FV :form->num->bool) (p :form))))
       ((((=) :term->term->bool)
         (((((o) :(term->term)->(num->term)->num->term)
            ((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num)))) (x' :num)))
        (((((|=>) :num->term->num->term) (x :num)) (t :term))
         (x' :num)))))) [5]
    proof
      let x' be num;
      assume (x':num) IN (FV:form->num->bool) (p:form) [6];
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (x' :num)) (x :num)))
       ((((=) :term->term->bool)
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (z :num)) (t :term)))
          ((V :num->term) (z :num))))
        ((((COND :bool->term->term->term) (T :bool)) (t :term))
         ((V :num->term) (x' :num))))) [7]
      proof
        assume (x':num) = (x:num) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [termsubst; ASSIGN]),3,6,8;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :num->num->bool) (x' :num)) (x :num))))
       ((((=) :term->term->bool)
         (((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (z :num)) (t :term)))
          ((V :num->term) (x' :num))))
        ((((COND :bool->term->term->term) (F :bool)) (t :term))
         ((V :num->term) (x' :num))))) [9]
      proof
        assume ~((x':num) = (x:num)) [10];
        (if (x':num) = (z:num)
         then (t:term)
         else (V:num->term) (x':num)) =
        (V:num->term) (x':num) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [FV_SUBSET_VARS; SUBSET]),3,6,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [termsubst; ASSIGN]),3,6,10,11;
      ((((=) :term->term->bool)
        (((termsubst :(num->term)->term->term)
          ((((|=>) :num->term->num->term) (z :num)) (t :term)))
         ((((COND :bool->term->term->term)
            ((((=) :num->num->bool) (x' :num)) (x :num)))
           ((V :num->term) (z :num))) ((V :num->term) (x' :num)))))
       ((((COND :bool->term->term->term)
          ((((=) :num->num->bool) (x' :num)) (x :num))) (t :term))
        ((V :num->term) (x' :num)))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,6,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [o_THM; VALMOD; ASSIGN]),3,6,12;
    ((((=) :form->form->bool)
      (((formsubst :(num->term)->form->form)
        ((((o) :(term->term)->(num->term)->num->term)
          ((termsubst :(num->term)->term->term)
           ((((|=>) :num->term->num->term) (z :num)) (t :term))))
         ((((|=>) :num->term->num->term) (x :num))
          ((V :num->term) (z :num))))) (p :form)))
     (((formsubst :(num->term)->form->form)
       ((((|=>) :num->term->num->term) (x :num)) (t :term))) (p :form))) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FORMSUBST_EQ),3,5;
    ((((==>) :bool->bool->bool)
      ((((=) :form->form->bool)
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (z :num)) (t :term)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num)))) (p :form))))
       (((formsubst :(num->term)->form->form)
         ((((o) :(term->term)->(num->term)->num->term)
           ((termsubst :(num->term)->term->term)
            ((((|=>) :num->term->num->term) (z :num)) (t :term))))
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (z :num))))) (p :form))))
     ((((=) :form->form->bool)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (z :num)) (t :term)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (z :num)))) (p :form))))
      (((formsubst :(num->term)->form->form)
        ((((|=>) :num->term->num->term) (x :num)) (t :term)))
       (p :form)))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),3,13;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x' :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x' :num))
             ((VARS :form->num->bool) (p :form))))
           ((((==>) :bool->bool->bool)
             ((((=) :num->num->bool) (x' :num)) (z :num)))
            ((((=) :num->num->bool) (x :num)) (x' :num)))))))
       ((((=) :form->form->bool)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (z :num)) (t :term)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num)))) (p :form))))
        (((formsubst :(num->term)->form->form)
          ((((o) :(term->term)->(num->term)->num->term)
            ((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num))))) (p :form)))))
     ((((=) :form->form->bool)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (z :num)) (t :term)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (z :num)))) (p :form))))
      (((formsubst :(num->term)->form->form)
        ((((|=>) :num->term->num->term) (x :num)) (t :term)))
       (p :form)))) [15] by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),3,4,14;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(x' :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x' :num))
             ((VARS :form->num->bool) (p :form))))
           (((safe_for :num->(num->term)->bool) (x' :num))
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num))))))))
       ((((=) :form->form->bool)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (z :num)) (t :term)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num)))) (p :form))))
        (((formsubst :(num->term)->form->form)
          ((((o) :(term->term)->(num->term)->num->term)
            ((termsubst :(num->term)->term->term)
             ((((|=>) :num->term->num->term) (z :num)) (t :term))))
           ((((|=>) :num->term->num->term) (x :num))
            ((V :num->term) (z :num))))) (p :form)))))
     ((((=) :form->form->bool)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (z :num)) (t :term)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num))
           ((V :num->term) (z :num)))) (p :form))))
      (((formsubst :(num->term)->form->form)
        ((((|=>) :num->term->num->term) (x :num)) (t :term)))
       (p :form)))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SAFE_FOR_ASSIGN; FVT; IN_SING]),3,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) FORMSUBST_TWICE_GENERAL))
        lhs) snd)),3,16;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ispec_lemma = Miz3_inline.prove
 (`!A x p t. ~(x IN FVT(t)) ==> A |-- !!x p --> formsubst (x |=> t) p`,
  ("@binding:Arithmetic/derived.ml:656:4:ispec_lemma:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FVT :term->num->bool) (t :term)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FVT :term->num->bool) (t :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form)
              (((!! :num->form->form) (x :num)) (p :form)))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (p :form))))))))))))) [2]
  proof
    let A be form->bool;
    let x be num;
    let t be term;
    let p be form;
    assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [3];
    ~(?(y:num).
          (y:num) IN (FV:form->num->bool) (p:form) /\
          (x:num) IN
          (FVT:term->num->bool)
          (if (y:num) = (x:num)
           then (t:term)
           else (V:num->term) (y:num))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [FVT; IN_SING]),3;
    (((~) :bool->bool)
    ((((IN) :num->(num->bool)->bool) (x :num))
    ((FV :form->num->bool)
    (((formsubst :(num->term)->form->form)
     ((((|=>) :num->term->num->term) (x :num)) (t :term))) (p :form))))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM; ASSIGN]),3,4;
    ((((/\) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (x :num))
        ((FVT :term->num->bool) (t :term)))))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((((IN) :num->(num->bool)->bool) (x :num))
         ((FV :form->num->bool)
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form))))))
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) ((V :num->term) (x :num)))
          (t :term)))
        ((((-->) :form->form->form) (p :form))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (t :term)))
          (p :form))))))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [isubst_var]),3,5;
    (((?) :(term->bool)->bool)
     (\(t' :term).
      ((((/\) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FVT :term->num->bool) (t' :term)))))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((FV :form->num->bool)
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))
             (p :form))))))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) ((V :num->term) (x :num)))
            (t' :term)))
          ((((-->) :form->form->form) (p :form))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))))))) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "t:term")),3,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC subspec),3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ispec = Miz3_inline.prove
 (`!A x p t. A |-- !!x p --> formsubst (x |=> t) p`,
  ("@binding:Arithmetic/derived.ml:663:4:ispec:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (x :num)) (p :form)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form)))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(term->bool)->bool)
       (\(t :term).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             (((!! :num->form->form) (x :num)) (p :form)))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num)) (t :term)))
             (p :form)))))))))))) [2]
  proof
    let A be form->bool;
    let x be num;
    let t be term;
    let p be form;
    ((((==>) :bool->bool->bool)
      ((((IN) :num->(num->bool)->bool) (x :num))
       ((FVT :term->num->bool) (t :term))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((!! :num->form->form) (x :num)) (p :form)))
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (x :num)) (t :term)))
        (p :form))))) [3]
    proof
      assume (x:num) IN (FVT:term->num->bool) (t:term) [4];
      (((!) :(num->bool)->bool)
       (\(z :num).
        ((((==>) :bool->bool->bool)
          ((((=) :num->num->bool)
            ((VARIANT :(num->bool)->num)
             ((((UNION) :(num->bool)->(num->bool)->num->bool)
               ((FVT :term->num->bool) (t :term)))
              ((VARS :form->num->bool) (p :form))))) (z :num)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))))) [5]
      proof
        let z be num;
        assume (VARIANT:(num->bool)->num)
               ((FVT:term->num->bool) (t:term) UNION
                (VARS:form->num->bool) (p:form)) =
               (z:num) [6];
        ((FINITE:(num->bool)->bool) ((FVT:term->num->bool) (t:term)) /\
         (FINITE:(num->bool)->bool) ((VARS:form->num->bool) (p:form))) /\
        (!(x:num).
             (x:num) IN (FV:form->num->bool) (p:form)
             ==> (x:num) IN (FVT:term->num->bool) (t:term) \/
                 (x:num) IN (VARS:form->num->bool) (p:form)) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [SUBSET; FVT_FINITE; VARS_FINITE; FV_SUBSET_VARS]),4,6;
        (FINITE:(num->bool)->bool)
        ((FVT:term->num->bool) (t:term) UNION
         (VARS:form->num->bool) (p:form)) /\
        (FV:form->num->bool) (p:form) SUBSET
        (FVT:term->num->bool) (t:term) UNION
        (VARS:form->num->bool) (p:form) [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FINITE_UNION; SUBSET; IN_UNION]),4,6,7;
        ~((VARIANT:(num->bool)->num)
          ((FVT:term->num->bool) (t:term) UNION
           (VARS:form->num->bool) (p:form)) IN
          (FV:form->num->bool) (p:form)) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NOT_IN_VARIANT),4,6,8;
        ~((z:num) IN (FV:form->num->bool) (p:form)) [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "z"),4,6,9;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (x :num)) (p :form)))
          (((!! :num->form->form) (z :num))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              ((V :num->term) (z :num)))) (p :form))))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC alpha),4,6,10;
        (VARS:form->num->bool) (p:form) SUBSET
        (FVT:term->num->bool) (t:term) UNION
        (VARS:form->num->bool) (p:form) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_UNION]),4,6;
        (FINITE:(num->bool)->bool)
        ((FVT:term->num->bool) (t:term) UNION
         (VARS:form->num->bool) (p:form)) /\
        (VARS:form->num->bool) (p:form) SUBSET
        (FVT:term->num->bool) (t:term) UNION
        (VARS:form->num->bool) (p:form) [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VARS_FINITE; FVT_FINITE; FINITE_UNION]),4,6,12;
        ~((VARIANT:(num->bool)->num)
          ((FVT:term->num->bool) (t:term) UNION
           (VARS:form->num->bool) (p:form)) IN
          (VARS:form->num->bool) (p:form)) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NOT_IN_VARIANT),4,6,13;
        ~((z:num) IN (VARS:form->num->bool) (p:form)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "z"),4,6,14;
        ((((=) :form->form->bool)
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form)))
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (z :num)) (t :term)))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num))
             ((V :num->term) (z :num)))) (p :form)))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (GSYM FORMSUBST_TWICE)),4,6,15;
        (FVT:term->num->bool) (t:term) SUBSET
        (FVT:term->num->bool) (t:term) UNION
        (VARS:form->num->bool) (p:form) [17]
          by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_UNION]),4,6;
        (FINITE:(num->bool)->bool)
        ((FVT:term->num->bool) (t:term) UNION
         (VARS:form->num->bool) (p:form)) /\
        (FVT:term->num->bool) (t:term) SUBSET
        (FVT:term->num->bool) (t:term) UNION
        (VARS:form->num->bool) (p:form) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [VARS_FINITE; FVT_FINITE; FINITE_UNION]),4,6,17;
        ~((VARIANT:(num->bool)->num)
          ((FVT:term->num->bool) (t:term) UNION
           (VARS:form->num->bool) (p:form)) IN
          (FVT:term->num->bool) (t:term)) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NOT_IN_VARIANT),4,6,18;
        ~((z:num) IN (FVT:term->num->bool) (t:term)) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "z"),4,6,19;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (z :num)) (t :term)))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num))
              ((V :num->term) (z :num)))) (p :form))))) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ispec_lemma),4,6,20;
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((!! :num->form->form) (z :num))
            (((formsubst :(num->term)->form->form)
              ((((|=>) :num->term->num->term) (x :num))
               ((V :num->term) (z :num)))) (p :form))))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form)))) [22] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "formsubst (x |=> t) p =\n      formsubst (z |=> t) (formsubst (x |=> V z) p)")
  SUBST1_TAC),4,6,16,21;
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             (((!! :num->form->form) (x :num)) (p :form)))
            (((!! :num->form->form) (z :num))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (p :form))))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (z :num))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num))
                ((V :num->term) (z :num)))) (p :form))))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))) [23]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,11,22;
        (((?) :(form->bool)->bool)
         (\(q :form).
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               (((!! :num->form->form) (x :num)) (p :form))) (q :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (q :form))
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (p :form))))))) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "!!z (formsubst (x |=> V z) p)")),4,6,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC imp_trans),4,6,24;
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((!! :num->form->form) (x :num)) (p :form)))
        (((formsubst :(num->term)->form->form)
          ((((|=>) :num->term->num->term) (x :num)) (t :term)))
         (p :form)))) [25]
        by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "z = VARIANT (FVT t UNION VARS p)")),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ispec_lemma]),4,25;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((IN) :num->(num->bool)->bool) (x :num))
        ((FVT :term->num->bool) (t :term)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((!! :num->form->form) (x :num)) (p :form)))
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (x :num)) (t :term)))
        (p :form))))) [26]
    proof
      assume ~((x:num) IN (FVT:term->num->bool) (t:term)) [27];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [ispec_lemma]),27;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x IN FVT(t)")),3,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let spec = Miz3_inline.prove
 (`!A x p t. A |-- !!x p ==> A |-- formsubst (x |=> t) p`,
  ("@binding:Arithmetic/derived.ml:683:4:spec:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(term->bool)->bool)
       (\(t :term).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (((!! :num->form->form) (x :num)) (p :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (((formsubst :(num->term)->form->form)
            ((((|=>) :num->term->num->term) (x :num)) (t :term)))
           (p :form)))))))))))) [1] by MESON_TAC [ispec; modusponens];
|miz}));;

let spec_var = Miz3_inline.prove
 (`!A x p. A |-- !!x p ==> A |-- p`,
  ("@binding:Arithmetic/derived.ml:687:4:spec_var:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         (((!! :num->form->form) (x :num)) (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :((form->bool)->bool)->bool)
     (\(A :form->bool).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (((!! :num->form->form) (x :num)) (p :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))))))) [2]
  proof
    let x be num;
    let A be form->bool;
    let p be form;
    ((((==>) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
    (((formsubst :(num->term)->form->form)
     ((((|=>) :num->term->num->term) (x :num))
      ((V :num->term) (x :num)))) (p :form))))
    ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [3]
      by SIMP_TAC [ASSIGN_TRIV; FORMSUBST_TRIVIAL];
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "V x"))) (MATCH_MP spec))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let instantiation = Miz3_inline.prove
 (`!A v p. A |-- p ==> A |-- formsubst v p`,
  ("@binding:Arithmetic/derived.ml:693:4:instantiation:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((num->term)->bool)->bool)
   (\(v :num->term).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form)))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        (((formsubst :(num->term)->form->form) (v :num->term))
         (p :form)))))))))) [1]
proof
  let A be form->bool;
  let v be num->term;
  let p be form;
  assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)) [2];
  (FINITE:(num->bool)->bool)
  ((VARS:form->num->bool) (p:form) UNION
   (FV:form->num->bool)
   ((formsubst:(num->term)->form->form) (v:num->term) (p:form))) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [FINITE_UNION; VARS_FINITE; FV_FINITE]),2;
  !(x:num).
      (x:num) IN
      (VARS:form->num->bool) (p:form) UNION
      (FV:form->num->bool)
      ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
      ==> (x:num) <=
          (SETMAX:(num->bool)->num)
          ((VARS:form->num->bool) (p:form) UNION
           (FV:form->num->bool)
           ((formsubst:(num->term)->form->form) (v:num->term) (p:form))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SETMAX_MEMBER),2,3;
  !(x:num).
      (x:num) IN (VARS:form->num->bool) (p:form) \/
      (x:num) IN
      (FV:form->num->bool)
      ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
      ==> (x:num) <
          (SUC:num->num)
          ((SETMAX:(num->bool)->num)
          ((VARS:form->num->bool) (p:form) UNION
           (FV:form->num->bool)
           ((formsubst:(num->term)->form->form) (v:num->term) (p:form)))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM IN_UNION; LT_SUC_LE]),2,4;
  ?(n:num).
      !(x:num).
          (x:num) IN (VARS:form->num->bool) (p:form) \/
          (x:num) IN
          (FV:form->num->bool)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
          ==> (x:num) < (n:num) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC(SETMAX(VARS p UNION FV(formsubst v p)))")),2,5;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((VARS :form->num->bool) (p :form))))
           ((((IN) :num->(num->bool)->bool) (x :num))
            ((FV :form->num->bool)
             (((formsubst :(num->term)->form->form) (v :num->term))
              (p :form))))))
         ((((<) :num->num->bool) (x :num)) (n :num))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      (((formsubst :(num->term)->form->form) (v :num->term)) (p :form)))))) [7]
  proof
    let n be num;
    assume !(x:num).
               (x:num) IN (VARS:form->num->bool) (p:form) \/
               (x:num) IN
               (FV:form->num->bool)
               ((formsubst:(num->term)->form->form) (v:num->term)
               (p:form))
               ==> (x:num) < (n:num) [8];
    !(x:num).
        (x:num) IN (VARS:form->num->bool) (p:form)
        ==> (!(y:num).
                 (x:num) = (y:num) + (n:num) ==> (y:num) = (x:num)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(x + n:num < n)")]),2,8;
    (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
    (formsubst:(num->term)->form->form)
    ((termsubst:(num->term)->term->term)
     (\(i:num). (v:num->term) ((i:num) - (n:num))) o
     (\(i:num). (V:num->term) ((i:num) + (n:num))))
    (p:form) [10]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [o_DEF; termsubst; ADD_SUB; ETA_AX]),2,8;
    (formsubst:(num->term)->form->form)
    (\(i:num). (v:num->term) ((i:num) - (n:num)))
    ((formsubst:(num->term)->form->form)
     (\(i:num). (V:num->term) ((i:num) + (n:num)))
    (p:form)) =
    (formsubst:(num->term)->form->form)
    ((termsubst:(num->term)->term->term)
     (\(i:num). (v:num->term) ((i:num) - (n:num))) o
     (\(i:num). (V:num->term) ((i:num) + (n:num))))
    (p:form)
    ==> (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
        (formsubst:(num->term)->form->form)
        (\(i:num). (v:num->term) ((i:num) - (n:num)))
        ((formsubst:(num->term)->form->form)
         (\(i:num). (V:num->term) ((i:num) + (n:num)))
        (p:form)) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),2,8,10;
    ((!(x:num).
          (x:num) IN (VARS:form->num->bool) (p:form)
          ==> (!(y:num).
                   (x:num) = (y:num) + (n:num) ==> (y:num) = (x:num)))
     ==> (formsubst:(num->term)->form->form)
         (\(i:num). (v:num->term) ((i:num) - (n:num)))
         ((formsubst:(num->term)->form->form)
          (\(i:num). (V:num->term) ((i:num) + (n:num)))
         (p:form)) =
         (formsubst:(num->term)->form->form)
         ((termsubst:(num->term)->term->term)
          (\(i:num). (v:num->term) ((i:num) - (n:num))) o
          (\(i:num). (V:num->term) ((i:num) + (n:num))))
         (p:form))
    ==> (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
        (formsubst:(num->term)->form->form)
        (\(i:num). (v:num->term) ((i:num) - (n:num)))
        ((formsubst:(num->term)->form->form)
         (\(i:num). (V:num->term) ((i:num) + (n:num)))
        (p:form)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),2,8,9,11;
    ((!(x:num).
          (x:num) IN (VARS:form->num->bool) (p:form)
          ==> (safe_for:num->(num->term)->bool) (x:num)
              (\(i:num). (V:num->term) ((i:num) + (n:num))))
     ==> (formsubst:(num->term)->form->form)
         (\(i:num). (v:num->term) ((i:num) - (n:num)))
         ((formsubst:(num->term)->form->form)
          (\(i:num). (V:num->term) ((i:num) + (n:num)))
         (p:form)) =
         (formsubst:(num->term)->form->form)
         ((termsubst:(num->term)->term->term)
          (\(i:num). (v:num->term) ((i:num) - (n:num))) o
          (\(i:num). (V:num->term) ((i:num) + (n:num))))
         (p:form))
    ==> (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
        (formsubst:(num->term)->form->form)
        (\(i:num). (v:num->term) ((i:num) - (n:num)))
        ((formsubst:(num->term)->form->form)
         (\(i:num). (V:num->term) ((i:num) + (n:num)))
        (p:form)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [safe_for; FVT; IN_SING]),2,8,12;
    (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
    (formsubst:(num->term)->form->form)
    (\(i:num). (v:num->term) ((i:num) - (n:num)))
    ((formsubst:(num->term)->form->form)
     (\(i:num). (V:num->term) ((i:num) + (n:num)))
    (p:form)) [14] by MIZ3_HOL_BRANCHES [""; ""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) FORMSUBST_TWICE_GENERAL))
        rand) snd)),2,8,13;
    !(x:num).
        (x:num) IN (FV:form->num->bool) (p:form)
        ==> (!(x':num).
                 (x':num) IN (FV:form->num->bool) (p:form)
                 ==> (x:num) + (n:num) IN
                     (FVT:term->num->bool)
                     ((v:num->term) (((x':num) + (n:num)) - (n:num)))
                 ==> (x:num) + (n:num) = (x':num) + (n:num) /\
                     (v:num->term) (((x:num) + (n:num)) - (n:num)) =
                     (V:num->term) ((x:num) + (n:num))) [15]
    proof
      let x be num;
      (x:num) IN (FV:form->num->bool) (p:form)
      ==> (!(x':num).
               (x':num) IN (FV:form->num->bool) (p:form)
               ==> (x:num) + (n:num) IN
                   (FVT:term->num->bool)
                   ((v:num->term) (((x':num) + (n:num)) - (n:num)))
               ==> (x:num) + (n:num) = (x':num) + (n:num) /\
                   (v:num->term) (((x:num) + (n:num)) - (n:num)) =
                   (V:num->term) ((x:num) + (n:num))) [16]
      proof
        assume (x:num) IN (FV:form->num->bool) (p:form) [17];
        !(y:num).
            (y:num) IN (FV:form->num->bool) (p:form)
            ==> (x:num) + (n:num) IN
                (FVT:term->num->bool) ((v:num->term) (y:num))
            ==> (x:num) + (n:num) = (y:num) + (n:num) /\
                (v:num->term) (x:num) =
                (V:num->term) ((x:num) + (n:num)) [18]
        proof
          let y be num;
          (x:num) + (n:num) IN
          (FVT:term->num->bool) ((v:num->term) (y:num))
          ==> (y:num) IN (FV:form->num->bool) (p:form)
          ==> (x:num) + (n:num) = (y:num) + (n:num) /\
              (v:num->term) (x:num) = (V:num->term) ((x:num) + (n:num)) [19]
          proof
            assume (x:num) + (n:num) IN
                   (FVT:term->num->bool) ((v:num->term) (y:num)) [20];
            assume (y:num) IN (FV:form->num->bool) (p:form) [21];
            ~((x:num) + (n:num) < (n:num)) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),2,17,21,20;
            ?(y:num).
                (y:num) IN (FV:form->num->bool) (p:form) /\
                (x:num) + (n:num) IN
                (FVT:term->num->bool) ((v:num->term) (y:num)) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),2,17,21,20;
            (x:num) + (n:num) IN
            (FV:form->num->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (p:form)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; IN_ELIM_THM]),2,17,21,20,23;
            ~((x:num) + (n:num) < (n:num)) /\
            (x:num) + (n:num) IN
            (FV:form->num->bool)
            ((formsubst:(num->term)->form->form) (v:num->term)
            (p:form)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,17,21,20,22,24;
            ((x:num) + (n:num) IN (VARS:form->num->bool) (p:form) \/
             (x:num) + (n:num) IN
             (FV:form->num->bool)
             ((formsubst:(num->term)->form->form) (v:num->term)
             (p:form))
             ==> (x:num) + (n:num) < (n:num))
            ==> (x:num) + (n:num) = (y:num) + (n:num) /\
                (v:num->term) (x:num) =
                (V:num->term) ((x:num) + (n:num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p /\\ q ==> (r \\/ q ==> p) ==> s"))),2,17,21,20,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x + n:num")))),2,8,17,21,20,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT DISCH_TAC),2,8,17,19;
        !(x':num).
            (x':num) IN (FV:form->num->bool) (p:form)
            ==> (x:num) + (n:num) IN
                (FVT:term->num->bool) ((v:num->term) (x':num))
            ==> (x:num) + (n:num) = (x':num) + (n:num) /\
                (v:num->term) (x:num) =
                (V:num->term) ((x:num) + (n:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num")),2,8,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_SUB; FVT]),2,8,17,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),2,8,16;
    !(x:num) (y:num).
        (x:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool)
        (\(y:num). (y:num) + (n:num))
        ((FV:form->num->bool) (p:form)) /\
        (y:num) IN
        (IMAGE:(num->num)->(num->bool)->num->bool)
        (\(y:num). (y:num) + (n:num))
        ((FV:form->num->bool) (p:form)) /\
        (x:num) IN
        (FVT:term->num->bool) ((v:num->term) ((y:num) - (n:num)))
        ==> (x:num) = (y:num) /\
            (v:num->term) ((x:num) - (n:num)) = (V:num->term) (x:num) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]),2,8,15;
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(num->bool)->bool)
       (\(y :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(x :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((?) :(num->bool)->bool)
                    (\(y :num).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (y :num))
                        ((FV :form->num->bool) (p :form))))
                      ((((=) :num->num->bool) (x :num))
                       ((((+) :num->num->num) (y :num)) (n :num)))))))
                  (x :num))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (y :num))
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(x :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((?) :(num->bool)->bool)
                     (\(y :num).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :num->(num->bool)->bool) (y :num))
                         ((FV :form->num->bool) (p :form))))
                       ((((=) :num->num->bool) (x :num))
                        ((((+) :num->num->num) (y :num)) (n :num)))))))
                   (x :num))))))))
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FVT :term->num->bool)
              ((v :num->term)
               ((((-) :num->num->num) (y :num)) (n :num))))))))
         ((((/\) :bool->bool->bool)
           ((((=) :num->num->bool) (x :num)) (y :num)))
          ((((=) :term->term->bool)
            ((v :num->term) ((((-) :num->num->num) (x :num)) (n :num))))
           ((V :num->term) (x :num))))))))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | ?y. y IN s /\\ x = f y} = IMAGE f s")]),2,8,28;
    !(x:num) (y:num).
        (x:num) IN
        (FV:form->num->bool)
        ((formsubst:(num->term)->form->form)
         (\(i:num). (V:num->term) ((i:num) + (n:num)))
        (p:form)) /\
        (y:num) IN
        (FV:form->num->bool)
        ((formsubst:(num->term)->form->form)
         (\(i:num). (V:num->term) ((i:num) + (n:num)))
        (p:form)) /\
        (x:num) IN
        (FVT:term->num->bool) ((v:num->term) ((y:num) - (n:num)))
        ==> (x:num) = (y:num) /\
            (v:num->term) ((x:num) - (n:num)) = (V:num->term) (x:num) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORMSUBST_FV; FVT; IN_SING]),2,8,29;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool) (p :form))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((FV :form->num->bool) (p :form))))
              ((((=) :num->num->bool) (x :num))
               ((((+) :num->num->num) (y :num)) (n :num))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) (x :num)) (y :num)))
            ((((=) :term->term->bool)
              ((V :num->term)
               ((((+) :num->num->num) (x :num)) (n :num))))
             ((V :num->term) (x :num))))))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [31] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "x < n /\\ y < n ==> ~(x = y + n)");
  FV_SUBSET_VARS;
  SUBSET]),2,8;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool) (p :form))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((FV :form->num->bool) (p :form))))
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool)
                ((\(i :num).
                  ((V :num->term)
                   ((((+) :num->num->num) (i :num)) (n :num))))
                 (y :num)))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) (x :num)) (y :num)))
            ((((=) :term->term->bool)
              ((\(i :num).
                ((V :num->term)
                 ((((+) :num->num->num) (i :num)) (n :num)))) (x :num)))
             ((V :num->term) (x :num))))))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool)) (p :form))) [32]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FVT; IN_SING])),2,8,31;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     (((formsubst :(num->term)->form->form)
       (\(i :num).
        ((V :num->term) ((((+) :num->num->num) (i :num)) (n :num)))))
      (p :form))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!A p v. (!x y. x IN FV p /\\\\ y IN FV p /\\\\ x IN FVT(v y)\\n                    ==> x = y /\\\\ v x = V x) /\\\\\\n             A |-- p\\n             ==> A |-- formsubst v p\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (thenl_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (REPEAT\n                                                                    GEN_TAC)\n                                                                    (WF_INDUCT_TAC\n                                                                    (parse_term\n                                                                    \"CARD {x | x IN FV(p) /\\\\ ~(v x = V x)}\")))\n                                                                    (ASM_CASES_TAC\n                                                                    (parse_term\n                                                                    \"!x. x IN FV p ==> v x = V x\")))\n                                                                    (ASM_SIMP_TAC\n                                                                    [FORMSUBST_TRIVIAL]))\n                                                                    (FIRST_X_ASSUM\n                                                                    ((o)\n                                                                    MP_TAC\n                                                                    (GEN_REWRITE_RULE\n                                                                    I\n                                                                    [NOT_FORALL_THM]))))\n                                                                  (REWRITE_TAC\n                                                                    [NOT_IMP;\n                                                                    LEFT_IMP_EXISTS_THM]))\n                                                               (X_GEN_TAC\n                                                                  (parse_term\n                                                                    \"x:num\")))\n                                                            (REPEAT STRIP_TAC))\n                                                         (FIRST_X_ASSUM\n                                                            ((o) MP_TAC\n                                                               (SPECL\n                                                                  [parse_term\n                                                                    \"p:form\";\n                                                                  parse_term\n                                                                    \"(x |-> V x) v\"]))))\n                                                      (ASM_REWRITE_TAC []))\n                                                   ANTS_TAC)\n                                                [thenl_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (MATCH_MP_TAC\n                                                               CARD_PSUBSET)\n                                                            (SIMP_TAC\n                                                               [FINITE_RESTRICT;\n                                                               FV_FINITE]))\n                                                         (REWRITE_TAC\n                                                            [PSUBSET_ALT]))\n                                                      CONJ_TAC)\n                                                   [then_\n                                                      (REWRITE_TAC\n                                                         [SUBSET;\n                                                         VALMOD;\n                                                         IN_ELIM_THM])\n                                                      (ASM_MESON_TAC []);\n                                                   then_\n                                                     (then_\n                                                        (EXISTS_TAC\n                                                           (parse_term\n                                                              \"x:num\"))\n                                                        (ASM_REWRITE_TAC\n                                                           [VALMOD;\n                                                           IN_ELIM_THM]))\n                                                     (ASM_MESON_TAC [])];\n                                                ALL_TAC]) ANTS_TAC)\n                                          [then_\n                                             (then_\n                                                (then_\n                                                   (then_ (REPEAT GEN_TAC)\n                                                      (REWRITE_TAC [VALMOD]))\n                                                   COND_CASES_TAC)\n                                                (ASM_SIMP_TAC [FVT; IN_SING]))\n                                             (ASM_MESON_TAC []);\n                                          ALL_TAC])\n                                       (SUBGOAL_THEN\n                                          (parse_term\n                                             \"formsubst v p = formsubst ((x |-> v x) v) p\")\n                                          SUBST1_TAC))\n                                    [SIMP_TAC [VALMOD_TRIVIAL]; ALL_TAC])\n                                 (DISCH_THEN\n                                    ((o)\n                                       ((o) MP_TAC\n                                          (SPEC (parse_term \"x:num\")))\n                                       (MATCH_MP gen))))\n                              (MATCH_MP_TAC\n                                 (REWRITE_RULE [IMP_CONJ] modusponens)))\n                           (MATCH_MP_TAC exists_imp)) CONJ_TAC)\n                     [ALL_TAC;\n                     then_\n                       (REWRITE_TAC\n                          [FORMSUBST_FV; IN_ELIM_THM; NOT_EXISTS_THM; VALMOD])\n                       (ASM SET_TAC [])]) (MATCH_MP_TAC modusponens))\n               (EXISTS_TAC (parse_term \"??x (V x === v x)\")))\n            (SIMP_TAC [eximp; isubst_general]))\n         (ASM_MESON_TAC [axiom_existseq]))) in\nMATCH_MP_TAC lemma"),2,8,32;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (\(i :num).
                   ((V :num->term)
                    ((((+) :num->num->num) (i :num)) (n :num)))))
                 (p :form)))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((FV :form->num->bool)
                 (((formsubst :(num->term)->form->form)
                   (\(i :num).
                    ((V :num->term)
                     ((((+) :num->num->num) (i :num)) (n :num)))))
                  (p :form)))))
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool)
                ((v :num->term)
                 ((((-) :num->num->num) (y :num)) (n :num))))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) (x :num)) (y :num)))
            ((((=) :term->term->bool)
              ((v :num->term)
               ((((-) :num->num->num) (x :num)) (n :num))))
             ((V :num->term) (x :num))))))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      (((formsubst :(num->term)->form->form)
        (\(i :num).
         ((V :num->term) ((((+) :num->num->num) (i :num)) (n :num)))))
       (p :form)))) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,8,30,33;
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(num->bool)->bool)
         (\(y :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FV :form->num->bool)
                (((formsubst :(num->term)->form->form)
                  (\(i :num).
                   ((V :num->term)
                    ((((+) :num->num->num) (i :num)) (n :num)))))
                 (p :form)))))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (y :num))
                ((FV :form->num->bool)
                 (((formsubst :(num->term)->form->form)
                   (\(i :num).
                    ((V :num->term)
                     ((((+) :num->num->num) (i :num)) (n :num)))))
                  (p :form)))))
              ((((IN) :num->(num->bool)->bool) (x :num))
               ((FVT :term->num->bool)
                ((\(i :num).
                  ((v :num->term)
                   ((((-) :num->num->num) (i :num)) (n :num))))
                 (y :num)))))))
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool) (x :num)) (y :num)))
            ((((=) :term->term->bool)
              ((\(i :num).
                ((v :num->term)
                 ((((-) :num->num->num) (i :num)) (n :num)))) (x :num)))
             ((V :num->term) (x :num))))))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      (((formsubst :(num->term)->form->form)
        (\(i :num).
         ((V :num->term) ((((+) :num->num->num) (i :num)) (n :num)))))
       (p :form)))) [35]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FVT])),2,8,34;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     (((formsubst :(num->term)->form->form)
       (\(i :num).
        ((v :num->term) ((((-) :num->num->num) (i :num)) (n :num)))))
      (((formsubst :(num->term)->form->form)
        (\(i :num).
         ((V :num->term) ((((+) :num->num->num) (i :num)) (n :num)))))
       (p :form)))) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!A p v. (!x y. x IN FV p /\\\\ y IN FV p /\\\\ x IN FVT(v y)\\n                    ==> x = y /\\\\ v x = V x) /\\\\\\n             A |-- p\\n             ==> A |-- formsubst v p\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (thenl_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (thenl_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (REPEAT\n                                                                    GEN_TAC)\n                                                                    (WF_INDUCT_TAC\n                                                                    (parse_term\n                                                                    \"CARD {x | x IN FV(p) /\\\\ ~(v x = V x)}\")))\n                                                                    (ASM_CASES_TAC\n                                                                    (parse_term\n                                                                    \"!x. x IN FV p ==> v x = V x\")))\n                                                                    (ASM_SIMP_TAC\n                                                                    [FORMSUBST_TRIVIAL]))\n                                                                    (FIRST_X_ASSUM\n                                                                    ((o)\n                                                                    MP_TAC\n                                                                    (GEN_REWRITE_RULE\n                                                                    I\n                                                                    [NOT_FORALL_THM]))))\n                                                                  (REWRITE_TAC\n                                                                    [NOT_IMP;\n                                                                    LEFT_IMP_EXISTS_THM]))\n                                                               (X_GEN_TAC\n                                                                  (parse_term\n                                                                    \"x:num\")))\n                                                            (REPEAT STRIP_TAC))\n                                                         (FIRST_X_ASSUM\n                                                            ((o) MP_TAC\n                                                               (SPECL\n                                                                  [parse_term\n                                                                    \"p:form\";\n                                                                  parse_term\n                                                                    \"(x |-> V x) v\"]))))\n                                                      (ASM_REWRITE_TAC []))\n                                                   ANTS_TAC)\n                                                [thenl_\n                                                   (then_\n                                                      (then_\n                                                         (then_\n                                                            (MATCH_MP_TAC\n                                                               CARD_PSUBSET)\n                                                            (SIMP_TAC\n                                                               [FINITE_RESTRICT;\n                                                               FV_FINITE]))\n                                                         (REWRITE_TAC\n                                                            [PSUBSET_ALT]))\n                                                      CONJ_TAC)\n                                                   [then_\n                                                      (REWRITE_TAC\n                                                         [SUBSET;\n                                                         VALMOD;\n                                                         IN_ELIM_THM])\n                                                      (ASM_MESON_TAC []);\n                                                   then_\n                                                     (then_\n                                                        (EXISTS_TAC\n                                                           (parse_term\n                                                              \"x:num\"))\n                                                        (ASM_REWRITE_TAC\n                                                           [VALMOD;\n                                                           IN_ELIM_THM]))\n                                                     (ASM_MESON_TAC [])];\n                                                ALL_TAC]) ANTS_TAC)\n                                          [then_\n                                             (then_\n                                                (then_\n                                                   (then_ (REPEAT GEN_TAC)\n                                                      (REWRITE_TAC [VALMOD]))\n                                                   COND_CASES_TAC)\n                                                (ASM_SIMP_TAC [FVT; IN_SING]))\n                                             (ASM_MESON_TAC []);\n                                          ALL_TAC])\n                                       (SUBGOAL_THEN\n                                          (parse_term\n                                             \"formsubst v p = formsubst ((x |-> v x) v) p\")\n                                          SUBST1_TAC))\n                                    [SIMP_TAC [VALMOD_TRIVIAL]; ALL_TAC])\n                                 (DISCH_THEN\n                                    ((o)\n                                       ((o) MP_TAC\n                                          (SPEC (parse_term \"x:num\")))\n                                       (MATCH_MP gen))))\n                              (MATCH_MP_TAC\n                                 (REWRITE_RULE [IMP_CONJ] modusponens)))\n                           (MATCH_MP_TAC exists_imp)) CONJ_TAC)\n                     [ALL_TAC;\n                     then_\n                       (REWRITE_TAC\n                          [FORMSUBST_FV; IN_ELIM_THM; NOT_EXISTS_THM; VALMOD])\n                       (ASM SET_TAC [])]) (MATCH_MP_TAC modusponens))\n               (EXISTS_TAC (parse_term \"??x (V x === v x)\")))\n            (SIMP_TAC [eximp; isubst_general]))\n         (ASM_MESON_TAC [axiom_existseq]))) in\nMATCH_MP_TAC lemma"),2,8,35;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     (((formsubst :(num->term)->form->form) (v :num->term)) (p :form))) [37] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "formsubst v p =\n    formsubst (\\i. v(i - n)) (formsubst (\\i. V(i + n)) p)")
  SUBST1_TAC),2,8,14,36;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),2,8,37;
qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "?n. !x. x IN VARS p \\/ x IN FV(formsubst v p) ==> x < n")
  STRIP_ASSUME_TAC),2,6,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Monotonicity and the deduction theorem.                                   *)
(* ------------------------------------------------------------------------- *)

let PROVES_MONO = Miz3_inline.prove
 (`!A B p. A SUBSET B /\ A |-- p ==> B |-- p`,
  ("@binding:Arithmetic/derived.ml:766:4:PROVES_MONO:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :((form->bool)->bool)->bool)
   (\(B :form->bool).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (A :form->bool)) (B :form->bool)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))
       ((((|--) :(form->bool)->form->bool) (B :form->bool)) (p :form))))))))) [1]
proof
  let A be form->bool;
  (((!) :((form->bool)->bool)->bool)
   (\(B :form->bool).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(form->bool)->(form->bool)->bool)
            (A :form->bool)) (B :form->bool)))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form))))
       ((((|--) :(form->bool)->form->bool) (B :form->bool)) (p :form))))))) [2]
  proof
    let B be form->bool;
    ((((==>) :bool->bool->bool)
      ((((SUBSET) :(form->bool)->(form->bool)->bool) (A :form->bool))
       (B :form->bool)))
     (((!) :(form->bool)->bool)
      (\(p :form).
       ((((==>) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (p :form)))
        ((((|--) :(form->bool)->form->bool) (B :form->bool)) (p :form)))))) [3]
    proof
      assume (A:form->bool) SUBSET (B:form->bool) [4];
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((==>) :bool->bool->bool)
            ((((\/) :bool->bool->bool) ((axiom :form->bool) (p :form)))
             ((((IN) :form->(form->bool)->bool) (p :form))
              (A :form->bool))))
           ((((|--) :(form->bool)->form->bool) (B :form->bool))
            (p :form))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(p :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((|--) :(form->bool)->form->bool) (B :form->bool))
                  ((((-->) :form->form->form) (p :form)) (q :form))))
                ((((|--) :(form->bool)->form->bool) (B :form->bool))
                 (p :form))))
              ((((|--) :(form->bool)->form->bool) (B :form->bool))
               (q :form))))))))
        (((!) :(form->bool)->bool)
         (\(p :form).
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (B :form->bool))
               (p :form)))
             ((((|--) :(form->bool)->form->bool) (B :form->bool))
              (((!! :num->form->form) (x :num)) (p :form)))))))))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [proves_RULES; SUBSET]),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC proves_INDUCT),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let DEDUCTION_LEMMA = Miz3_inline.prove
 (`!A p q. p INSERT A |-- q /\ closed p ==> A |-- p --> q`,
  ("@binding:Arithmetic/derived.ml:772:4:DEDUCTION_LEMMA:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool)
            ((((INSERT) :form->(form->bool)->form->bool) (p :form))
             (A :form->bool))) (q :form)))
         ((closed :form->bool) (p :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))))) [1]
proof
  let A be form->bool;
  (((!) :(form->bool)->bool)
   (\(p :form).
    ((((==>) :bool->bool->bool) ((closed :form->bool) (p :form)))
     (((!) :(form->bool)->bool)
      (\(q :form).
       ((((==>) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool) (p :form))
            (A :form->bool))) (q :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))))))) [2]
  proof
    let p be form;
    ((((==>) :bool->bool->bool) ((closed :form->bool) (p :form)))
     (((!) :(form->bool)->bool)
      (\(q :form).
       ((((==>) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool) (p :form))
            (A :form->bool))) (q :form)))
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form) (p :form)) (q :form))))))) [3]
    proof
      assume (closed:form->bool) (p:form) [4];
      (((!) :(form->bool)->bool)
       (\(r :form).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((axiom :form->bool) (r :form)))
           ((((IN) :form->(form->bool)->bool) (r :form))
            ((((INSERT) :form->(form->bool)->form->bool) (p :form))
             (A :form->bool)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form)) (r :form)))))) [5]
      proof
        let r be form;
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((axiom :form->bool) (r :form)))
           ((((\/) :bool->bool->bool)
             ((((=) :form->form->bool) (r :form)) (p :form)))
            ((((IN) :form->(form->bool)->bool) (r :form))
             (A :form->bool)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form)) (r :form)))) [6]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC [proves_RULES; add_assum; imp_refl]),4;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_INSERT]),4,6;
      (((!) :(form->bool)->bool)
       (\(p' :form).
        ((((==>) :bool->bool->bool)
          ((((\/) :bool->bool->bool) ((axiom :form->bool) (p' :form)))
           ((((IN) :form->(form->bool)->bool) (p' :form))
            ((((INSERT) :form->(form->bool)->form->bool) (p :form))
             (A :form->bool)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form)) (p' :form)))))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "r:form")),4,5;
      (((!) :(form->bool)->bool)
       (\(r :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form))
                ((((-->) :form->form->form) (r :form)) (q :form)))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form) (p :form)) (r :form)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form)) (q :form)))))))) [8]
      proof
        let r be form;
      qed
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC [modusponens; axiom_distribimp]),4;
      (((!) :(form->bool)->bool)
       (\(p' :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form))
                ((((-->) :form->form->form) (p' :form)) (q :form)))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form) (p :form)) (p' :form)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form)) (q :form)))))))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "r:form")),4,8;
      (((!) :(form->bool)->bool)
       (\(r :form).
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form) (p :form)) (r :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form))
             (((!! :num->form->form) (x :num)) (r :form))))))))) [10]
      proof
        let r be form;
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [gen_right; closed; NOT_IN_EMPTY]),4;
      (((!) :(form->bool)->bool)
       (\(p' :form).
        (((!) :(num->bool)->bool)
         (\(x :num).
          ((((==>) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form) (p :form)) (p' :form))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form))
             (((!! :num->form->form) (x :num)) (p' :form))))))))) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "r:form")),4,10;
      ((((/\) :bool->bool->bool)
        (((!) :(form->bool)->bool)
         (\(p' :form).
          ((((==>) :bool->bool->bool)
            ((((\/) :bool->bool->bool)
              ((axiom :form->bool) (p' :form)))
             ((((IN) :form->(form->bool)->bool) (p' :form))
              ((((INSERT) :form->(form->bool)->form->bool) (p :form))
               (A :form->bool)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((-->) :form->form->form) (p :form)) (p' :form)))))))
       ((((/\) :bool->bool->bool)
         (((!) :(form->bool)->bool)
          (\(p' :form).
           (((!) :(form->bool)->bool)
            (\(q :form).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((|--) :(form->bool)->form->bool) (A :form->bool))
                  ((((-->) :form->form->form) (p :form))
                   ((((-->) :form->form->form) (p' :form)) (q :form)))))
                ((((|--) :(form->bool)->form->bool) (A :form->bool))
                 ((((-->) :form->form->form) (p :form)) (p' :form)))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form)) (q :form)))))))))
        (((!) :(form->bool)->bool)
         (\(p' :form).
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((-->) :form->form->form) (p :form)) (p' :form))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((-->) :form->form->form) (p :form))
               (((!! :num->form->form) (x :num)) (p' :form))))))))))) [12]
        by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),4,7,9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC proves_INDUCT),4,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool) ((closed :form->bool) (p :form)))
         ((((|--) :(form->bool)->form->bool)
           ((((INSERT) :form->(form->bool)->form->bool) (p :form))
            (A :form->bool))) (q :form))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form) (p :form)) (q :form)))))))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),13;
|miz}));;

let DEDUCTION = Miz3_inline.prove
 (`!A p q. closed p ==> (A |-- p --> q <=> p INSERT A |-- q)`,
  ("@binding:Arithmetic/derived.ml:782:4:DEDUCTION:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      ((((==>) :bool->bool->bool) ((closed :form->bool) (p :form)))
       ((((=) :bool->bool->bool)
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form)) (q :form))))
        ((((|--) :(form->bool)->form->bool)
          ((((INSERT) :form->(form->bool)->form->bool) (p :form))
           (A :form->bool))) (q :form)))))))))) [1] by MESON_TAC
  [DEDUCTION_LEMMA;
  modusponens;
  IN_INSERT;
  proves_RULES;
  PROVES_MONO;
  SUBSET];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few more derived rules.                                                 *)
(* ------------------------------------------------------------------------- *)

let eq_trans = Miz3_inline.prove
 (`!A s t u. A |-- s === t --> t === u --> s === u`,
  ("@binding:Arithmetic/derived.ml:791:4:eq_trans:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           ((((===) :term->term->form) (s :term)) (t :term)))
          ((((-->) :form->form->form)
            ((((===) :term->term->form) (t :term)) (u :term)))
           ((((===) :term->term->form) (s :term)) (u :term))))))))))))) [1] by MESON_TAC
  [axiom_predcong; modusponens; imp_swap; axiom_eqrefl; imp_trans; eq_sym];
|miz}));;

let spec_right = Miz3_inline.prove
 (`!A p q x. A |-- p --> !!x q ==> A |-- p --> formsubst (x |=> t) q`,
  ("@binding:Arithmetic/derived.ml:796:4:spec_right:0", {miz|parameter t be term;
(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(form->bool)->bool)
   (\(p :form).
    (((!) :(form->bool)->bool)
     (\(q :form).
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form))
            (((!! :num->form->form) (x :num)) (q :form)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form) (p :form))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (q :form))))))))))))) [1] by MESON_TAC [imp_trans; ispec];
|miz}));;

let eq_trans_rule = Miz3_inline.prove
 (`!A s t u. A |-- s === t /\ A |-- t === u ==> A |-- s === u`,
  ("@binding:Arithmetic/derived.ml:800:4:eq_trans_rule:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((===) :term->term->form) (s :term)) (t :term))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (t :term)) (u :term)))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((===) :term->term->form) (s :term)) (u :term)))))))))))) [1] by MESON_TAC [modusponens; eq_trans];
|miz}));;

let eq_sym_rule = Miz3_inline.prove
 (`!A s t. A |-- s === t <=> A |-- t === s`,
  ("@binding:Arithmetic/derived.ml:804:4:eq_sym_rule:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((=) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((===) :term->term->form) (s :term)) (t :term))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((===) :term->term->form) (t :term)) (s :term)))))))))) [1] by MESON_TAC [modusponens; eq_sym];
|miz}));;

let allimp = Miz3_inline.prove
 (`!A x p q. A |-- p --> q ==> A |-- !!x p --> !!x q`,
  ("@binding:Arithmetic/derived.ml:808:4:allimp:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((!! :num->form->form) (x :num)) (q :form))))))))))))) [1] by MESON_TAC [axiom_allimp; modusponens; gen];
|miz}));;

let alliff = Miz3_inline.prove
 (`!A x p q. A |-- p <-> q ==> A |-- !!x p <-> !!x q`,
  ("@binding:Arithmetic/derived.ml:812:4:alliff:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((<->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((<->) :form->form->form)
            (((!! :num->form->form) (x :num)) (p :form)))
           (((!! :num->form->form) (x :num)) (q :form))))))))))))) [1] by MESON_TAC [allimp; iff_imp1; iff_imp2; imp_antisym];
|miz}));;

let exiff = Miz3_inline.prove
 (`!A x p q. A |-- p <-> q ==> A |-- ??x p <-> ??x q`,
  ("@binding:Arithmetic/derived.ml:816:4:exiff:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((<->) :form->form->form) (p :form)) (q :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((<->) :form->form->form)
            (((?? :num->form->form) (x :num)) (p :form)))
           (((?? :num->form->form) (x :num)) (q :form))))))))))))) [1] by MESON_TAC [eximp; iff_imp1; iff_imp2; imp_antisym];
|miz}));;

let cong_suc = Miz3_inline.prove
 (`!A s t. A |-- s === t ==> A |-- Suc s === Suc t`,
  ("@binding:Arithmetic/derived.ml:820:4:cong_suc:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      ((((==>) :bool->bool->bool)
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((===) :term->term->form) (s :term)) (t :term))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((===) :term->term->form) ((Suc :term->term) (s :term)))
         ((Suc :term->term) (t :term))))))))))) [1] by MESON_TAC [modusponens; axiom_funcong];
|miz}));;

let cong_add = Miz3_inline.prove
 (`!A s t u v. A |-- s === t /\ A |-- u === v ==> A |-- s ++ u === t ++ v`,
  ("@binding:Arithmetic/derived.ml:824:4:cong_add:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(v :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (s :term)) (t :term))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((===) :term->term->form) (u :term)) (v :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form)
              ((((++) :term->term->term) (s :term)) (u :term)))
             ((((++) :term->term->term) (t :term)) (v :term))))))))))))))) [1] by MESON_TAC [modusponens; axiom_funcong];
|miz}));;

let cong_mul = Miz3_inline.prove
 (`!A s t u v. A |-- s === t /\ A |-- u === v ==> A |-- s ** u === t ** v`,
  ("@binding:Arithmetic/derived.ml:828:4:cong_mul:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(v :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (s :term)) (t :term))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((===) :term->term->form) (u :term)) (v :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form)
              ((((**) :term->term->term) (s :term)) (u :term)))
             ((((**) :term->term->term) (t :term)) (v :term))))))))))))))) [1] by MESON_TAC [modusponens; axiom_funcong];
|miz}));;

let cong_eq = Miz3_inline.prove
 (`!A s t u v. A |-- s === t /\ A |-- u === v ==> A |-- s === u <-> t === v`,
  ("@binding:Arithmetic/derived.ml:832:4:cong_eq:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(v :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (s :term)) (t :term))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((===) :term->term->form) (u :term)) (v :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((<->) :form->form->form)
              ((((===) :term->term->form) (s :term)) (u :term)))
             ((((===) :term->term->form) (t :term)) (v :term))))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((==>) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (u :term)) (v :term))))
             ((((==>) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((===) :term->term->form) (s :term)) (t :term))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((<->) :form->form->form)
                 ((((===) :term->term->form) (s :term)) (u :term)))
                ((((===) :term->term->form) (t :term)) (v :term)))))))))))))))) [2]
  proof
    let A be form->bool;
    let s u t v be term;
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (u :term)) (v :term))) [3];
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (s :term)) (t :term))) [4];
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((===) :term->term->form) (s :term)) (u :term)))
        ((((===) :term->term->form) (t :term)) (v :term)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((((===) :term->term->form) (t :term)) (v :term)))
       ((((===) :term->term->form) (s :term)) (u :term))))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [modusponens; axiom_predcong; eq_sym]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC imp_antisym),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let cong_le = Miz3_inline.prove
 (`!A s t u v. A |-- s === t /\ A |-- u === v ==> A |-- s <<= u <-> t <<= v`,
  ("@binding:Arithmetic/derived.ml:837:4:cong_le:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(v :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (s :term)) (t :term))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((===) :term->term->form) (u :term)) (v :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((<->) :form->form->form)
              ((((<<=) :term->term->form) (s :term)) (u :term)))
             ((((<<=) :term->term->form) (t :term)) (v :term))))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((==>) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (u :term)) (v :term))))
             ((((==>) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((===) :term->term->form) (s :term)) (t :term))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((<->) :form->form->form)
                 ((((<<=) :term->term->form) (s :term)) (u :term)))
                ((((<<=) :term->term->form) (t :term)) (v :term)))))))))))))))) [2]
  proof
    let A be form->bool;
    let s u t v be term;
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (u :term)) (v :term))) [3];
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (s :term)) (t :term))) [4];
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((<<=) :term->term->form) (s :term)) (u :term)))
        ((((<<=) :term->term->form) (t :term)) (v :term)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((((<<=) :term->term->form) (t :term)) (v :term)))
       ((((<<=) :term->term->form) (s :term)) (u :term))))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [modusponens; axiom_predcong; eq_sym]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC imp_antisym),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let cong_lt = Miz3_inline.prove
 (`!A s t u v. A |-- s === t /\ A |-- u === v ==> A |-- s << u <-> t << v`,
  ("@binding:Arithmetic/derived.ml:842:4:cong_lt:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(term->bool)->bool)
   (\(s :term).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(v :term).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (s :term)) (t :term))))
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              ((((===) :term->term->form) (u :term)) (v :term)))))
           ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((<->) :form->form->form)
              ((((<<) :term->term->form) (s :term)) (u :term)))
             ((((<<) :term->term->form) (t :term)) (v :term))))))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(s :term).
      (((!) :(term->bool)->bool)
       (\(u :term).
        (((!) :(term->bool)->bool)
         (\(t :term).
          (((!) :(term->bool)->bool)
           (\(v :term).
            ((((==>) :bool->bool->bool)
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((===) :term->term->form) (u :term)) (v :term))))
             ((((==>) :bool->bool->bool)
               ((((|--) :(form->bool)->form->bool) (A :form->bool))
                ((((===) :term->term->form) (s :term)) (t :term))))
              ((((|--) :(form->bool)->form->bool) (A :form->bool))
               ((((<->) :form->form->form)
                 ((((<<) :term->term->form) (s :term)) (u :term)))
                ((((<<) :term->term->form) (t :term)) (v :term)))))))))))))))) [2]
  proof
    let A be form->bool;
    let s u t v be term;
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (u :term)) (v :term))) [3];
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            ((((===) :term->term->form) (s :term)) (t :term))) [4];
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         ((((<<) :term->term->form) (s :term)) (u :term)))
        ((((<<) :term->term->form) (t :term)) (v :term)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((((<<) :term->term->form) (t :term)) (v :term)))
       ((((<<) :term->term->form) (s :term)) (u :term))))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [modusponens; axiom_predcong; eq_sym]),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC imp_antisym),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let iexists = Miz3_inline.prove
 (`!A x t p. A |-- formsubst (x |=> t) p --> ??x p`,
  ("@binding:Arithmetic/derived.ml:847:4:iexists:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((|--) :(form->bool)->form->bool) (A :form->bool))
         ((((-->) :form->form->form)
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))) (((?? :num->form->form) (x :num)) (p :form)))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(num->bool)->bool)
       (\(x :num).
        (((!) :(form->bool)->bool)
         (\(p :form).
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           ((((-->) :form->form->form)
             (((formsubst :(num->term)->form->form)
               ((((|=>) :num->term->num->term) (x :num)) (t :term)))
              (p :form))) (((?? :num->form->form) (x :num)) (p :form)))))))))))) [2]
  proof
    let A be form->bool;
    let t be term;
    let x be num;
    let p be form;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form)
    (((formsubst :(num->term)->form->form)
     ((((|=>) :num->term->num->term) (x :num)) (t :term))) (p :form)))
    ((Not :form->form)
    ((Not :form->form)
    (((formsubst :(num->term)->form->form)
      ((((|=>) :num->term->num->term) (x :num)) (t :term))) (p :form)))))) [3]
      by MESON_TAC [not_not; iff_imp2];
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (x :num)) (t :term)))
        (p :form)))
      ((Not :form->form)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (x :num)) (t :term)))
        ((Not :form->form) (p :form)))))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst]),3;
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (t :term)))
          (p :form)))
        ((Not :form->form)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (t :term)))
          ((Not :form->form) (p :form)))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((Not :form->form)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (t :term)))
          ((Not :form->form) (p :form)))))
       ((Not :form->form)
        (((!! :num->form->form) (x :num))
         ((Not :form->form) (p :form))))))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [contrapos_eq; ispec]),4;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((formsubst :(num->term)->form->form)
         ((((|=>) :num->term->num->term) (x :num)) (t :term)))
        (p :form)))
      ((Not :form->form)
       (((!! :num->form->form) (x :num)) ((Not :form->form) (p :form)))))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC imp_trans (parse_term "Not(formsubst (x |=> t) (Not p))")),5;
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       ((Not :form->form)
        (((!! :num->form->form) (x :num))
         ((Not :form->form) (p :form)))))
      (((?? :num->form->form) (x :num)) (p :form)))) [7]
      from MESON_TAC [axiom_exists; iff_imp2];
    ((((/\) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((formsubst :(num->term)->form->form)
           ((((|=>) :num->term->num->term) (x :num)) (t :term)))
          (p :form)))
        ((Not :form->form)
         (((!! :num->form->form) (x :num))
          ((Not :form->form) (p :form)))))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        ((Not :form->form)
         (((!! :num->form->form) (x :num))
          ((Not :form->form) (p :form)))))
       (((?? :num->form->form) (x :num)) (p :form))))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC imp_trans (parse_term "Not(!!x (Not p))")),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let exists_intro = Miz3_inline.prove
 (`!A x t p. A |-- formsubst (x |=> t) p ==> A |-- ??x p`,
  ("@binding:Arithmetic/derived.ml:855:4:exists_intro:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(term->bool)->bool)
     (\(t :term).
      (((!) :(form->bool)->bool)
       (\(p :form).
        ((((==>) :bool->bool->bool)
          ((((|--) :(form->bool)->form->bool) (A :form->bool))
           (((formsubst :(num->term)->form->form)
             ((((|=>) :num->term->num->term) (x :num)) (t :term)))
            (p :form))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          (((?? :num->form->form) (x :num)) (p :form)))))))))))) [1] by MESON_TAC [iexists; modusponens];
|miz}));;

let impex = Miz3_inline.prove
 (`!A x p. ~(x IN FV p) ==> A |-- (??x p) --> p`,
  ("@binding:Arithmetic/derived.ml:859:4:impex:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((IN) :num->(num->bool)->bool) (x :num))
          ((FV :form->num->bool) (p :form)))))
       ((((|--) :(form->bool)->form->bool) (A :form->bool))
        ((((-->) :form->form->form)
          (((?? :num->form->form) (x :num)) (p :form))) (p :form)))))))))) [1]
proof
  let A be form->bool;
  let x be num;
  let p be form;
  assume ~((x:num) IN (FV:form->num->bool) (p:form)) [2];
  ((((|--) :(form->bool)->form->bool) (A :form->bool))
   ((((-->) :form->form->form)
     (((?? :num->form->form) (x :num)) (p :form)))
    ((Not :form->form)
     (((!! :num->form->form) (x :num)) ((Not :form->form) (p :form)))))) [3]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [axiom_exists; iff_imp1]),2;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((?? :num->form->form) (x :num)) (p :form)))
      ((Not :form->form)
       (((!! :num->form->form) (x :num)) ((Not :form->form) (p :form)))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form)
      ((Not :form->form)
       (((!! :num->form->form) (x :num)) ((Not :form->form) (p :form)))))
     ((Not :form->form) ((Not :form->form) (p :form)))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [contrapos_eq; axiom_impall; FV]),2,3;
  ((((|--) :(form->bool)->form->bool) (A :form->bool))
   ((((-->) :form->form->form)
     (((?? :num->form->form) (x :num)) (p :form)))
    ((Not :form->form) ((Not :form->form) (p :form))))) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC imp_trans (parse_term "Not(!!x (Not p))")),2,4;
  ((((|--) :(form->bool)->form->bool) (A :form->bool))
   ((((-->) :form->form->form)
     ((Not :form->form) ((Not :form->form) (p :form)))) (p :form))) [6]
    by MIZ3_HOL_CONTEXT [""] (MESON_TAC [not_not; iff_imp1]),2;
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((?? :num->form->form) (x :num)) (p :form)))
      ((Not :form->form) ((Not :form->form) (p :form))))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((-->) :form->form->form)
      ((Not :form->form) ((Not :form->form) (p :form)))) (p :form)))) [7]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,5,6;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (TRANS_TAC imp_trans (parse_term "Not(Not p)")),2,7;
|miz}));;

let ichoose = Miz3_inline.prove
 (`!A x p q. A |-- !!x (p --> q) /\ ~(x IN FV q) ==> A |-- (??x p) --> q`,
  ("@binding:Arithmetic/derived.ml:867:4:ichoose:0", {miz|(((!) :((form->bool)->bool)->bool)
 (\(A :form->bool).
  (((!) :(num->bool)->bool)
   (\(x :num).
    (((!) :(form->bool)->bool)
     (\(p :form).
      (((!) :(form->bool)->bool)
       (\(q :form).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             (((!! :num->form->form) (x :num))
              ((((-->) :form->form->form) (p :form)) (q :form)))))
           (((~) :bool->bool)
            ((((IN) :num->(num->bool)->bool) (x :num))
             ((FV :form->num->bool) (q :form))))))
         ((((|--) :(form->bool)->form->bool) (A :form->bool))
          ((((-->) :form->form->form)
            (((?? :num->form->form) (x :num)) (p :form))) (q :form)))))))))))) [1]
proof
  (((!) :((form->bool)->bool)->bool)
   (\(A :form->bool).
    (((!) :(num->bool)->bool)
     (\(x :num).
      (((!) :(form->bool)->bool)
       (\(p :form).
        (((!) :(form->bool)->bool)
         (\(q :form).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :num->(num->bool)->bool) (x :num))
              ((FV :form->num->bool) (q :form)))))
           ((((==>) :bool->bool->bool)
             ((((|--) :(form->bool)->form->bool) (A :form->bool))
              (((!! :num->form->form) (x :num))
               ((((-->) :form->form->form) (p :form)) (q :form)))))
            ((((|--) :(form->bool)->form->bool) (A :form->bool))
             ((((-->) :form->form->form)
               (((?? :num->form->form) (x :num)) (p :form))) (q :form))))))))))))) [2]
  proof
    let A be form->bool;
    let x be num;
    let p q be form;
    assume ~((x:num) IN (FV:form->num->bool) (q:form)) [3];
    assume ((((|--) :(form->bool)->form->bool) (A :form->bool))
            (((!! :num->form->form) (x :num))
             ((((-->) :form->form->form) (p :form)) (q :form)))) [4];
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((-->) :form->form->form)
       (((?? :num->form->form) (x :num)) (q :form))) (q :form))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [impex]),4,3;
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form)
         (((?? :num->form->form) (x :num)) (p :form)))
        (((?? :num->form->form) (x :num)) (q :form)))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((?? :num->form->form) (x :num)) (p :form))) (q :form)))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] imp_trans)),4,3,5;
    ((((==>) :bool->bool->bool)
      ((((|--) :(form->bool)->form->bool) (A :form->bool))
       ((((-->) :form->form->form) (p :form)) (q :form))))
     ((((|--) :(form->bool)->form->bool) (A :form->bool))
      ((((-->) :form->form->form)
        (((?? :num->form->form) (x :num)) (p :form))) (q :form)))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "x:num"))) (MATCH_MP eximp))),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP spec_var))),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let eq_trans_imp = Miz3_inline.prove
 (`A |-- s === s' /\ A |-- t === t' ==> A |-- s === t --> s' === t'`,
  ("@binding:Arithmetic/derived.ml:875:4:eq_trans_imp:0", {miz|parameter A be form->bool;
parameter s t s' t' be term;
((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((|--) :(form->bool)->form->bool) (A :form->bool))
     ((((===) :term->term->form) (s :term)) (s' :term))))
   ((((|--) :(form->bool)->form->bool) (A :form->bool))
    ((((===) :term->term->form) (t :term)) (t' :term)))))
 ((((|--) :(form->bool)->form->bool) (A :form->bool))
  ((((-->) :form->form->form)
    ((((===) :term->term->form) (s :term)) (t :term)))
   ((((===) :term->term->form) (s' :term)) (t' :term))))) [1] by MESON_TAC [axiom_predcong; modusponens];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some conversions for performing explicit substitution operations in what  *)
(* we hope is the common case where no variable renaming occurs.             *)
(* ------------------------------------------------------------------------- *)

let fv_theorems = ref
 [FV; FV_AXIOM; FV_DIAGONALIZE; FV_DIVIDES; FV_FINITE; FV_FIXPOINT; FV_FORM;
  FV_FORM1; FV_FREEFORM; FV_FREEFORM1; FV_FREETERM; FV_FREETERM1;
  FV_GNUMERAL; FV_GNUMERAL1; FV_GNUMERAL1'; FV_GSENTENCE;
  FV_HSENTENCE; FV_PRIME; FV_PRIMEPOW; FV_PRIMREC; FV_PRIMRECSTEP; FV_PROV;
  FV_PROV1; FV_QDIAG; FV_QSUBST; FV_RTC; FV_RTCP; FV_SUBSET_VARS; FV_TERM;
  FV_TERM1; FVT; FVT_NUMERAL];;

let IN_FV_RULE ths tm =
  try EQT_ELIM
       ((GEN_REWRITE_CONV TOP_DEPTH_CONV
             ([IN_UNION; IN_DELETE; NOT_IN_EMPTY; IN_INSERT] @
              ths @ !fv_theorems) THENC
         NUM_REDUCE_CONV) tm)
  with Failure _ -> ASSUME tm;;

let rec SAFE_FOR_RULE tm =
  try PART_MATCH I SAFE_FOR_V tm
  with Failure _ ->
  try let th1 = PART_MATCH lhand SAFE_FOR_ASSIGN tm in
      let th2 = IN_FV_RULE [] (rand(concl th1)) in
      EQ_MP (SYM th1) th2
  with Failure _ ->
      let th1 = PART_MATCH rand SAFE_FOR_VALMOD tm in
      let l,r = dest_conj(lhand(concl th1)) in
      let th2 = CONJ (SAFE_FOR_RULE l) (IN_FV_RULE [] r) in
      MP th1 th2;;

let VALMOD_CONV =
  GEN_REWRITE_CONV TOP_DEPTH_CONV [ASSIGN; VALMOD] THENC NUM_REDUCE_CONV;;

let TERMSUBST_NUMERAL = Miz3_inline.prove
 (`!v n. termsubst v (numeral n) = numeral n`,
  ("@binding:Arithmetic/derived.ml:915:4:TERMSUBST_NUMERAL:0", {miz|!(v:num->term) (n:num).
    (termsubst:(num->term)->term->term) (v:num->term)
    ((numeral:num->term) (n:num)) =
    (numeral:num->term) (n:num) [1] by SIMP_TAC [TERMSUBST_TRIVIAL; FVT_NUMERAL; NOT_IN_EMPTY];
|miz}));;

let rec TERMSUBST_CONV tm =
  (GEN_REWRITE_CONV I [CONJ TERMSUBST_NUMERAL (CONJUNCT1 termsubst)] ORELSEC
   (GEN_REWRITE_CONV I [el 1 (CONJUNCTS termsubst)] THENC
    VALMOD_CONV) ORELSEC
   (GEN_REWRITE_CONV I [el 2 (CONJUNCTS termsubst)] THENC
    RAND_CONV TERMSUBST_CONV) ORELSEC
   (GEN_REWRITE_CONV I [funpow 3 CONJUNCT2 termsubst] THENC
    BINOP_CONV TERMSUBST_CONV)) tm;;

let rec FORMSUBST_CONV tm =
  (GEN_REWRITE_CONV I
    [el 0 (CONJUNCTS formsubst); el 1 (CONJUNCTS formsubst)] ORELSEC
   (GEN_REWRITE_CONV I
    [el 2 (CONJUNCTS formsubst); el 3 (CONJUNCTS formsubst);
     el 4 (CONJUNCTS formsubst)] THENC BINOP_CONV TERMSUBST_CONV) ORELSEC
   (GEN_REWRITE_CONV I [el 5 (CONJUNCTS formsubst)] THENC
    RAND_CONV FORMSUBST_CONV) ORELSEC
   (GEN_REWRITE_CONV I
     [el 6 (CONJUNCTS formsubst); el 7 (CONJUNCTS formsubst);
      el 8 (CONJUNCTS formsubst); el 9 (CONJUNCTS formsubst)] THENC
    BINOP_CONV FORMSUBST_CONV) ORELSEC
   ((fun tm ->
     let th =
       try PART_MATCH (lhand o rand) (CONJUNCT1 FORMSUBST_SAFE_FOR) tm
       with Failure _ ->
           PART_MATCH (lhand o rand) (CONJUNCT2 FORMSUBST_SAFE_FOR) tm in
     MP th (SAFE_FOR_RULE (lhand(concl th)))) THENC
    RAND_CONV FORMSUBST_CONV)) tm;;

(* ------------------------------------------------------------------------- *)
(* Hence a more convenient specialization rule.                              *)
(* ------------------------------------------------------------------------- *)

let spec_var_rule th = MATCH_MP spec_var th;;

let spec_all_rule = repeat spec_var_rule;;

let instantiate_rule ilist th =
  let v_tm = `(|->):num->term->(num->term)->(num->term)` in
  let v = itlist (fun (t,x) v ->
        mk_comb(mk_comb(mk_comb(v_tm,mk_small_numeral x),t),v)) ilist `V` in
  CONV_RULE (RAND_CONV FORMSUBST_CONV)
            (SPEC v (MATCH_MP instantiation th));;

let specl_rule tms th =
  let avs = striplist (dest_binop `!!`) (rand(concl th)) in
  let vs = fst(chop_list(length tms) avs) in
  let ilist = map2 (fun t v -> (t,dest_small_numeral v)) tms vs in
  instantiate_rule ilist (funpow (length vs) spec_var_rule th);;

let spec_rule t th = specl_rule [t] th;;

let gen_rule t th = SPEC (mk_small_numeral t) (MATCH_MP gen th);;

let gens_tac ns (asl,w) =
  let avs,bod = nsplit dest_forall ns w in
  let nvs = map (curry mk_comb `V` o mk_small_numeral) ns in
  let bod' = subst (zip nvs avs) bod in
  let th = GENL avs (instantiate_rule (zip avs ns) (ASSUME bod')) in
  MATCH_MP_TAC (DISCH_ALL th) (asl,w);;

let gen_tac n = gens_tac [n];;

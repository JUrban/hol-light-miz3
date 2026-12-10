(* ========================================================================= *)
(* Prolog-style backchaining for definite and Horn clauses.                  *)
(* ========================================================================= *)

let SATISFIES_IMAGE = Miz3_inline.prove
 (`M satisfies (IMAGE f s) <=>
   !x v. valuation(M) v /\ x IN s ==> holds M v (f x)`,
  ("@binding:Logic/prolog.ml:5:4:SATISFIES_IMAGE:0", {miz|parameter s be ?241207->bool;
parameter M be (?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool);
parameter f be ?241207->form;
((M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)) satisfies
 (IMAGE:(?241207->form)->(?241207->bool)->form->bool) (f:?241207->form)
 (s:?241207->bool)) =
(!(x:?241207) (v:num->?241180).
     (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
     (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
     (v:num->?241180) /\
     (x:?241207) IN (s:?241207->bool)
     ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
         (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
         (v:num->?241180)
         ((f:?241207->form) (x:?241207))) [1]
proof
  (!(v:num->?241180) (p:form).
       (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
       (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
       (v:num->?241180) /\
       (?(x:?241207).
            (p:form) = (f:?241207->form) (x:?241207) /\
            (x:?241207) IN (s:?241207->bool))
       ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
           (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
           (v:num->?241180)
           (p:form)) =
  (!(x:?241207) (v:num->?241180).
       (valuation:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->bool)
       (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
       (v:num->?241180) /\
       (x:?241207) IN (s:?241207->bool)
       ==> (holds:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool)->(num->?241180)->form->bool)
           (M:(?241180->bool)#(num->(?241180)list->?241180)#(num->(?241180)list->bool))
           (v:num->?241180)
           ((f:?241207->form) (x:?241207))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; IN_IMAGE]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definitions of definite and Horn clauses.                                 *)
(* ------------------------------------------------------------------------- *)

let definite = new_definition
  `definite(cl) <=> clause(cl) /\ (CARD {p | p IN cl /\ positive p} = 1)`;;

let horn = new_definition
  `horn(cl) <=> clause(cl) /\ CARD {p | p IN cl /\ positive p} <= 1`;;

(* ------------------------------------------------------------------------- *)
(* Trivially, definite is a special case of Horn.                            *)
(* ------------------------------------------------------------------------- *)

let DEFINITE_IMP_HORN = Miz3_inline.prove
 (`!cl. definite(cl) ==> horn(cl)`,
  ("@binding:Logic/prolog.ml:24:4:DEFINITE_IMP_HORN:0", {miz|!(cl:form->bool).
    (definite:(form->bool)->bool) (cl:form->bool)
    ==> (horn:(form->bool)->bool) (cl:form->bool) [1] by SIMP_TAC [definite; horn; LE_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show first how to reduce the Horn case to the definite case.              *)
(* ------------------------------------------------------------------------- *)

let falsify = new_definition
  `falsify ff cl = if definite(cl) then cl else ff INSERT cl`;;

let FALSIFY_FINITE = Miz3_inline.prove
 (`FINITE(cl) ==> FINITE(falsify ff cl)`,
  ("@binding:Logic/prolog.ml:35:4:FALSIFY_FINITE:0", {miz|parameter ff be form;
parameter cl be form->bool;
(FINITE:(form->bool)->bool) (cl:form->bool)
==> (FINITE:(form->bool)->bool)
    ((falsify:form->(form->bool)->form->bool) (ff:form)
    (cl:form->bool)) [1]
proof
  (definite:(form->bool)->bool) (cl:form->bool)
  ==> (FINITE:(form->bool)->bool) (cl:form->bool)
  ==> (FINITE:(form->bool)->bool) (cl:form->bool) [2]
  proof
    assume (definite:(form->bool)->bool) (cl:form->bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_RULES]),3;
  ~(definite:(form->bool)->bool) (cl:form->bool)
  ==> (FINITE:(form->bool)->bool) (cl:form->bool)
  ==> (FINITE:(form->bool)->bool) ((ff:form) INSERT (cl:form->bool)) [4]
  proof
    assume ~(definite:(form->bool)->bool) (cl:form->bool) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [FINITE_RULES]),5;
  (FINITE:(form->bool)->bool) (cl:form->bool)
  ==> (FINITE:(form->bool)->bool)
      (if (definite:(form->bool)->bool) (cl:form->bool)
       then (cl:form->bool)
       else (ff:form) INSERT (cl:form->bool)) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [falsify]),6;
|miz}));;

let FALSIFY_DEFINITE = Miz3_inline.prove
 (`horn(cl) ==> definite(falsify (Atom P args) cl)`,
  ("@binding:Logic/prolog.ml:40:4:FALSIFY_DEFINITE:0", {miz|parameter P be num;
parameter args be (term)list;
parameter cl be form->bool;
(horn:(form->bool)->bool) (cl:form->bool)
==> (definite:(form->bool)->bool)
    ((falsify:form->(form->bool)->form->bool)
     ((Atom:num->(term)list->form) (P:num) (args:(term)list))
    (cl:form->bool)) [1]
proof
  (definite:(form->bool)->bool) (cl:form->bool)
  ==> (horn:(form->bool)->bool) (cl:form->bool)
  ==> (T:bool) [2]
  proof
    assume (definite:(form->bool)->bool) (cl:form->bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~(definite:(form->bool)->bool) (cl:form->bool)
  ==> (horn:(form->bool)->bool) (cl:form->bool)
  ==> (definite:(form->bool)->bool)
      ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
       (cl:form->bool)) [4]
  proof
    assume ~(definite:(form->bool)->bool) (cl:form->bool) [5];
    ((((==>) :bool->bool->bool)
      ((clause :(form->bool)->bool) (cl :form->bool)))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((/\) :bool->bool->bool)
          ((clause :(form->bool)->bool) (cl :form->bool)))
         ((((=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((clause :(form->bool)->bool) (cl :form->bool)))
         ((((<=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((clause :(form->bool)->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (((Atom :num->(term)list->form) (P :num))
             (args :(term)list))) (cl :form->bool))))
        ((((=) :num->num->bool)
          ((CARD :(form->bool)->num)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((((INSERT) :form->(form->bool)->form->bool)
                      (((Atom :num->(term)list->form) (P :num))
                       (args :(term)list))) (cl :form->bool))))
                  ((positive :form->bool) (p :form)))) (p :form))))))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [6]
    proof
      assume (clause:(form->bool)->bool) (cl:form->bool) [7];
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((/\) :bool->bool->bool)
          ((clause :(form->bool)->bool)
           ((((INSERT) :form->(form->bool)->form->bool)
             (((Atom :num->(term)list->form) (P :num))
              (args :(term)list))) (cl :form->bool))))
         ((((=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     ((((INSERT) :form->(form->bool)->form->bool)
                       (((Atom :num->(term)list->form) (P :num))
                        (args :(term)list))) (cl :form->bool))))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [8]
      proof
        assume ~((CARD:(form->bool)->num)
                 {(p:form) | (p:form) IN (cl:form->bool) /\
                             (positive:form->bool) (p:form)} =
                 1) [9];
        ~(?(q:form).
              (Atom:num->(term)list->form) (P:num) (args:(term)list) =
              (Not:form->form) (q:form)) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [Not_DEF; form_DISTINCT]),7,9;
        (positive:form->bool)
        ((Atom:num->(term)list->form) (P:num) (args:(term)list)) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [positive; negative; ATOM]),7,9,10;
        !(x:form).
            (((x:form) =
              (Atom:num->(term)list->form) (P:num) (args:(term)list) \/
              (x:form) IN (cl:form->bool)) /\
             (positive:form->bool) (x:form)) =
            ((x:form) =
             (Atom:num->(term)list->form) (P:num) (args:(term)list) \/
             (x:form) IN (cl:form->bool) /\
             (positive:form->bool) (x:form)) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "positive(Atom P args)") (fun th -> MESON_TAC [th])),7,9,11;
        {(p:form) | (p:form) IN
                    (Atom:num->(term)list->form) (P:num)
                    (args:(term)list) INSERT
                    (cl:form->bool) /\
                    (positive:form->bool) (p:form)} =
        (Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT]),7,9,12;
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((CARD :(form->bool)->num)
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (cl :form->bool)))
                    ((positive :form->bool) (p :form)))) (p :form))))))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((((/\) :bool->bool->bool)
           ((clause :(form->bool)->bool)
            ((((INSERT) :form->(form->bool)->form->bool)
              (((Atom :num->(term)list->form) (P :num))
               (args :(term)list))) (cl :form->bool))))
          ((((=) :num->num->bool)
            ((CARD :(form->bool)->num)
             ((((INSERT) :form->(form->bool)->form->bool)
               (((Atom :num->(term)list->form) (P :num))
                (args :(term)list)))
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (cl :form->bool)))
                     ((positive :form->bool) (p :form)))) (p :form)))))))))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [14]
        proof
          assume (CARD:(form->bool)->num)
                 {(p:form) | (p:form) IN (cl:form->bool) /\
                             (positive:form->bool) (p:form)} <=
                 1 [15];
          (FINITE:(form->bool)->bool) (cl:form->bool) /\
          (!(p:form).
               (p:form) =
               (Atom:num->(term)list->form) (P:num) (args:(term)list) \/
               (p:form) IN (cl:form->bool)
               ==> (literal:form->bool) (p:form)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [clause; literal; ATOM]),7,9,15;
          (clause:(form->bool)->bool)
          ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
           (cl:form->bool)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [clause; IN_INSERT; FINITE_INSERT]),7,9,15,16;
          (FINITE:(form->bool)->bool) (cl:form->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [clause]),7,9,15;
          (FINITE:(form->bool)->bool) (cl:form->bool) /\
          {(p:form) | (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)} SUBSET
          (cl:form->bool) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),7,9,15,18;
          ?(t:form->bool).
              (FINITE:(form->bool)->bool) (t:form->bool) /\
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} SUBSET
              (t:form->bool) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),7,9,15,19;
          (FINITE:(form->bool)->bool)
          {(p:form) | (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)} [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),7,9,15,20;
          ((((==>) :bool->bool->bool)
            ((FINITE :(form->bool)->bool)
             ((GSPEC :(form->bool)->form->bool)
              (\(v :form).
               (((?) :(form->bool)->bool)
                (\(p :form).
                 ((((SETSPEC :form->bool->form->bool) (v :form))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (cl :form->bool)))
                    ((positive :form->bool) (p :form)))) (p :form))))))))
           ((((=) :num->num->bool)
             ((CARD :(form->bool)->num)
              ((((INSERT) :form->(form->bool)->form->bool)
                (((Atom :num->(term)list->form) (P :num))
                 (args :(term)list)))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (cl :form->bool)))
                      ((positive :form->bool) (p :form)))) (p :form)))))))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [22]
          proof
            assume (FINITE:(form->bool)->bool)
                   {(p:form) | (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)} [23];
            ((((==>) :bool->bool->bool)
              ((((IN) :form->(form->bool)->bool)
                (((Atom :num->(term)list->form) (P :num))
                 (args :(term)list)))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (cl :form->bool)))
                      ((positive :form->bool) (p :form)))) (p :form))))))))
             ((((=) :num->num->bool)
               ((CARD :(form->bool)->num)
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (cl :form->bool)))
                       ((positive :form->bool) (p :form)))) (p :form))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [24]
            proof
              assume (Atom:num->(term)list->form) (P:num)
                     (args:(term)list) IN
                     {(p:form) | (p:form) IN (cl:form->bool) /\
                                 (positive:form->bool) (p:form)} [25];
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :(form->bool)->num)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (cl :form->bool)))
                          ((positive :form->bool) (p :form))))
                        (p :form))))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((~) :bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(form->bool)->num)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (cl :form->bool)))
                          ((positive :form->bool) (p :form))))
                        (p :form))))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [26]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),7,9,15,23;
              (CARD:(form->bool)->num)
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} =
              0 [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= 1 /\\ ~(x = 1) ==> (x = 0)"))),7,9,15,23,26;
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} HAS_SIZE
              0 [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE]),7,9,15,23,27;
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} =
              {} [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM HAS_SIZE_0]),7,9,15,23,28;
              ((((==>) :bool->bool->bool)
                ((((IN) :form->(form->bool)->bool)
                  (((Atom :num->(term)list->form) (P :num))
                   (args :(term)list)))
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (cl :form->bool)))
                        ((positive :form->bool) (p :form)))) (p :form))))))))
               ((((=) :num->num->bool)
                 ((CARD :(form->bool)->num)
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (cl :form->bool)))
                         ((positive :form->bool) (p :form))))
                       (p :form))))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "{p | p IN cl /\\ positive p} = {}")
  (fun th -> REWRITE_TAC [th; NOT_IN_EMPTY])),7,9,15,23,29;
              (CARD:(form->bool)->num)
              {(p:form) | (p:form) IN (cl:form->bool) /\
                          (positive:form->bool) (p:form)} =
              1 [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Atom P args IN {p | p IN cl /\\ positive p}")),7,9,15,23,25,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),7,9,15,23,25,31;
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((IN) :form->(form->bool)->bool)
                 (((Atom :num->(term)list->form) (P :num))
                  (args :(term)list)))
                ((GSPEC :(form->bool)->form->bool)
                 (\(v :form).
                  (((?) :(form->bool)->bool)
                   (\(p :form).
                    ((((SETSPEC :form->bool->form->bool) (v :form))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (cl :form->bool)))
                       ((positive :form->bool) (p :form)))) (p :form)))))))))
             ((((=) :num->num->bool)
               ((SUC :num->num)
                ((CARD :(form->bool)->num)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (cl :form->bool)))
                        ((positive :form->bool) (p :form)))) (p :form)))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [32]
            proof
              assume ~((Atom:num->(term)list->form) (P:num)
                       (args:(term)list) IN
                       {(p:form) | (p:form) IN (cl:form->bool) /\
                                   (positive:form->bool) (p:form)}) [33];
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((CARD :(form->bool)->num)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (cl :form->bool)))
                          ((positive :form->bool) (p :form))))
                        (p :form))))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((~) :bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(form->bool)->num)
                   ((GSPEC :(form->bool)->form->bool)
                    (\(v :form).
                     (((?) :(form->bool)->bool)
                      (\(p :form).
                       ((((SETSPEC :form->bool->form->bool) (v :form))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :form->(form->bool)->bool)
                             (p :form)) (cl :form->bool)))
                          ((positive :form->bool) (p :form))))
                        (p :form))))))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [34]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,9,15,23,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "x <= 1 /\\ ~(x = 1) ==> (SUC x = 1)"))),7,9,15,23,33,34;
            ((((=) :num->num->bool)
              ((((COND :bool->num->num->num)
                 ((((IN) :form->(form->bool)->bool)
                   (((Atom :num->(term)list->form) (P :num))
                    (args :(term)list)))
                  ((GSPEC :(form->bool)->form->bool)
                   (\(v :form).
                    (((?) :(form->bool)->bool)
                     (\(p :form).
                      ((((SETSPEC :form->bool->form->bool) (v :form))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :form->(form->bool)->bool) (p :form))
                           (cl :form->bool)))
                         ((positive :form->bool) (p :form))))
                       (p :form))))))))
                ((CARD :(form->bool)->num)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (cl :form->bool)))
                        ((positive :form->bool) (p :form)))) (p :form))))))))
               ((SUC :num->num)
                ((CARD :(form->bool)->num)
                 ((GSPEC :(form->bool)->form->bool)
                  (\(v :form).
                   (((?) :(form->bool)->bool)
                    (\(p :form).
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :form->(form->bool)->bool) (p :form))
                          (cl :form->bool)))
                        ((positive :form->bool) (p :form)))) (p :form))))))))))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),7,9,15,23,24,32;
            (CARD:(form->bool)->num)
            ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
             {(p:form) | (p:form) IN (cl:form->bool) /\
                         (positive:form->bool) (p:form)}) =
            1 [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES]),7,9,15,23,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),7,9,15,23,36;
          (CARD:(form->bool)->num)
          ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
           {(p:form) | (p:form) IN (cl:form->bool) /\
                       (positive:form->bool) (p:form)}) =
          1 [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {p | p IN cl /\\ positive p}") ASSUME_TAC),7,9,15,21,22;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,9,15,17,37;
        (CARD:(form->bool)->num)
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} <=
        1
        ==> (clause:(form->bool)->bool)
            ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
             (cl:form->bool)) /\
            (CARD:(form->bool)->num)
            {(p:form) | (p:form) IN
                        (Atom:num->(term)list->form) (P:num)
                        (args:(term)list) INSERT
                        (cl:form->bool) /\
                        (positive:form->bool) (p:form)} =
            1 [38] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{p | p IN Atom P args INSERT cl /\\ positive p} =\n                (Atom P args) INSERT {p | p IN cl /\\ positive p}")
  SUBST1_TAC),7,9,13,14;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,9,38;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),7,8;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((clause :(form->bool)->bool) (cl :form->bool))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((/\) :bool->bool->bool)
          ((clause :(form->bool)->bool) (cl :form->bool)))
         ((((=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((clause :(form->bool)->bool) (cl :form->bool)))
         ((((<=) :num->num->bool)
           ((CARD :(form->bool)->num)
            ((GSPEC :(form->bool)->form->bool)
             (\(v :form).
              (((?) :(form->bool)->bool)
               (\(p :form).
                ((((SETSPEC :form->bool->form->bool) (v :form))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :form->(form->bool)->bool) (p :form))
                     (cl :form->bool)))
                   ((positive :form->bool) (p :form)))) (p :form))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((clause :(form->bool)->bool)
          ((((INSERT) :form->(form->bool)->form->bool)
            (((Atom :num->(term)list->form) (P :num))
             (args :(term)list))) (cl :form->bool))))
        ((((=) :num->num->bool)
          ((CARD :(form->bool)->num)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    ((((INSERT) :form->(form->bool)->form->bool)
                      (((Atom :num->(term)list->form) (P :num))
                       (args :(term)list))) (cl :form->bool))))
                  ((positive :form->bool) (p :form)))) (p :form))))))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [39]
    proof
      assume ~(clause:(form->bool)->bool) (cl:form->bool) [40];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),40;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((/\) :bool->bool->bool)
         ((clause :(form->bool)->bool) (cl :form->bool)))
        ((((=) :num->num->bool)
          ((CARD :(form->bool)->num)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (cl :form->bool)))
                  ((positive :form->bool) (p :form)))) (p :form))))))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((clause :(form->bool)->bool) (cl :form->bool)))
        ((((<=) :num->num->bool)
          ((CARD :(form->bool)->num)
           ((GSPEC :(form->bool)->form->bool)
            (\(v :form).
             (((?) :(form->bool)->bool)
              (\(p :form).
               ((((SETSPEC :form->bool->form->bool) (v :form))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (cl :form->bool)))
                  ((positive :form->bool) (p :form)))) (p :form))))))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((/\) :bool->bool->bool)
        ((clause :(form->bool)->bool)
         ((((INSERT) :form->(form->bool)->form->bool)
           (((Atom :num->(term)list->form) (P :num))
            (args :(term)list))) (cl :form->bool))))
       ((((=) :num->num->bool)
         ((CARD :(form->bool)->num)
          ((GSPEC :(form->bool)->form->bool)
           (\(v :form).
            (((?) :(form->bool)->bool)
             (\(p :form).
              ((((SETSPEC :form->bool->form->bool) (v :form))
                ((((/\) :bool->bool->bool)
                  ((((IN) :form->(form->bool)->bool) (p :form))
                   ((((INSERT) :form->(form->bool)->form->bool)
                     (((Atom :num->(term)list->form) (P :num))
                      (args :(term)list))) (cl :form->bool))))
                 ((positive :form->bool) (p :form)))) (p :form))))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [41]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "clause cl")),6,39;
    ~(definite:(form->bool)->bool) (cl:form->bool)
    ==> (horn:(form->bool)->bool) (cl:form->bool)
    ==> (definite:(form->bool)->bool)
        ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
         (cl:form->bool)) [42]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [horn; definite]),41;
    (horn:(form->bool)->bool) (cl:form->bool)
    ==> (definite:(form->bool)->bool)
        ((Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
         (cl:form->bool)) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "~(definite cl)")),5,42;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,43;
  (horn:(form->bool)->bool) (cl:form->bool)
  ==> (definite:(form->bool)->bool)
      (if (definite:(form->bool)->bool) (cl:form->bool)
       then (cl:form->bool)
       else (Atom:num->(term)list->form) (P:num) (args:(term)list) INSERT
            (cl:form->bool)) [44]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [falsify]),44;
|miz}));;

let HOLDS_FALSIFY = Miz3_inline.prove
 (`FINITE(cl) /\ holds M v (interp cl)
   ==> holds M v (interp(falsify ff cl))`,
  ("@binding:Logic/prolog.ml:71:4:HOLDS_FALSIFY:0", {miz|parameter M be (?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool);
parameter v be num->?241478;
parameter ff be form;
parameter cl be form->bool;
(FINITE:(form->bool)->bool) (cl:form->bool) /\
(holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
(M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
(v:num->?241478)
((interp:(form->bool)->form) (cl:form->bool))
==> (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
    (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
    (v:num->?241478)
    ((interp:(form->bool)->form)
    ((falsify:form->(form->bool)->form->bool) (ff:form)
    (cl:form->bool))) [1]
proof
  (FINITE:(form->bool)->bool) (cl:form->bool)
  ==> (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
      (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
      (v:num->?241478)
      ((interp:(form->bool)->form) (cl:form->bool))
  ==> (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
      (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
      (v:num->?241478)
      ((interp:(form->bool)->form)
      ((falsify:form->(form->bool)->form->bool) (ff:form)
      (cl:form->bool))) [2]
  proof
    assume (FINITE:(form->bool)->bool) (cl:form->bool) [3];
    (definite:(form->bool)->bool) (cl:form->bool)
    ==> (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form))
    ==> (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form)) [4]
    proof
      assume (definite:(form->bool)->bool) (cl:form->bool) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [IN_INSERT]),3,5;
    ~(definite:(form->bool)->bool) (cl:form->bool)
    ==> (?(p:form).
             (p:form) IN (cl:form->bool) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form))
    ==> (?(p:form).
             (p:form) IN (ff:form) INSERT (cl:form->bool) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form)) [6]
    proof
      assume ~(definite:(form->bool)->bool) (cl:form->bool) [7];
      (?(p:form).
           (p:form) IN (cl:form->bool) /\
           (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
           (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
           (v:num->?241478)
           (p:form))
      ==> (?(p:form).
               ((p:form) = (ff:form) \/ (p:form) IN (cl:form->bool)) /\
               (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
               (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
               (v:num->?241478)
               (p:form)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),3,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_INSERT]),3,7,8;
    (?(p:form).
         (p:form) IN (cl:form->bool) /\
         (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
         (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
         (v:num->?241478)
         (p:form))
    ==> (?(p:form).
             (p:form) IN
             (if (definite:(form->bool)->bool) (cl:form->bool)
              then (cl:form->bool)
              else (ff:form) INSERT (cl:form->bool)) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form)) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,6;
    (?(p:form).
         (p:form) IN (cl:form->bool) /\
         (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
         (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
         (v:num->?241478)
         (p:form))
    ==> (?(p:form).
             (p:form) IN
             (falsify:form->(form->bool)->form->bool) (ff:form)
             (cl:form->bool) /\
             (holds:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool)->(num->?241478)->form->bool)
             (M:(?241478->bool)#(num->(?241478)list->?241478)#(num->(?241478)list->bool))
             (v:num->?241478)
             (p:form)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [falsify]),3,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FALSIFY_FINITE; HOLDS_INTERP]),3,10;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let REDUCE_HORN_DEFINITE = Miz3_inline.prove
 (`(!c. c IN s ==> clause c) /\
   ~((Atom ff []) IN UNIONS s) /\ ~(Not(Atom ff []) IN UNIONS s)
   ==> (~(satisfiable (U:A->bool) (IMAGE interp s)) <=>
        !M. ~(Dom M = {}) /\
            M satisfies (IMAGE interp (IMAGE (falsify (Atom ff [])) s))
            ==> !v:num->A. valuation(M) v ==> holds M v (Atom ff []))`,
  ("@binding:Logic/prolog.ml:79:4:REDUCE_HORN_DEFINITE:0", {miz|parameter U be A->bool;
parameter s be (form->bool)->bool;
parameter ff be num;
(!(c:form->bool).
     (c:form->bool) IN (s:(form->bool)->bool)
     ==> (clause:(form->bool)->bool) (c:form->bool)) /\
~((Atom:num->(term)list->form) (ff:num) [] IN
  (UNIONS:((form->bool)->bool)->form->bool) (s:(form->bool)->bool)) /\
~((Not:form->form) ((Atom:num->(term)list->form) (ff:num) []) IN
  (UNIONS:((form->bool)->bool)->form->bool) (s:(form->bool)->bool))
==> ~(satisfiable:(A->bool)->(form->bool)->bool) (U:A->bool)
     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
     (s:(form->bool)->bool)) =
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) /\
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
         ((IMAGE:((form->bool)->form->bool)->((form->bool)->bool)->(form->bool)->bool)
          ((falsify:form->(form->bool)->form->bool)
          ((Atom:num->(term)list->form) (ff:num) []))
         (s:(form->bool)->bool))
         ==> (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((Atom:num->(term)list->form) (ff:num) []))) [1]
proof
  ~((Not:form->form) ((Atom:num->(term)list->form) (ff:num) []) IN
    (UNIONS:((form->bool)->bool)->form->bool) (s:(form->bool)->bool))
  ==> ~((Atom:num->(term)list->form) (ff:num) [] IN
        (UNIONS:((form->bool)->bool)->form->bool)
        (s:(form->bool)->bool))
  ==> (!(c:form->bool).
           (c:form->bool) IN (s:(form->bool)->bool)
           ==> (clause:(form->bool)->bool) (c:form->bool))
  ==> ~(?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (s:(form->bool)->bool)) =
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           ((IMAGE:((form->bool)->form->bool)->((form->bool)->bool)->(form->bool)->bool)
            ((falsify:form->(form->bool)->form->bool)
            ((Atom:num->(term)list->form) (ff:num) []))
           (s:(form->bool)->bool))
           ==> (!(v:num->A).
                    (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((Atom:num->(term)list->form) (ff:num) []))) [2]
  proof
    assume ~((Not:form->form)
             ((Atom:num->(term)list->form) (ff:num) []) IN
             (UNIONS:((form->bool)->bool)->form->bool)
             (s:(form->bool)->bool)) [3];
    assume ~((Atom:num->(term)list->form) (ff:num) [] IN
             (UNIONS:((form->bool)->bool)->form->bool)
             (s:(form->bool)->bool)) [4];
    assume !(c:form->bool).
               (c:form->bool) IN (s:(form->bool)->bool)
               ==> (clause:(form->bool)->bool) (c:form->bool) [5];
    !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (!(x:form->bool) (v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (x:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (x:form->bool))))
        ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (!(x:form->bool) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (x:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (((interp:(form->bool)->form) o
                       (falsify:form->(form->bool)->form->bool)
                       ((Atom:num->(term)list->form) (ff:num) []))
                     (x:form->bool)))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Atom:num->(term)list->form) (ff:num) [])) [6]
    proof
      let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}
      ==> ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (!(x:form->bool) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (x:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (x:form->bool))))
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (!(x:form->bool) (v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (x:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (((interp:(form->bool)->form) o
                     (falsify:form->(form->bool)->form->bool)
                     ((Atom:num->(term)list->form) (ff:num) []))
                   (x:form->bool)))
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((Atom:num->(term)list->form) (ff:num) [])) [7]
      proof
        assume (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {} [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8;
      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
        {})
      ==> ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (!(x:form->bool) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (x:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (x:form->bool))))
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (!(x:form->bool) (v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (x:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (((interp:(form->bool)->form) o
                     (falsify:form->(form->bool)->form->bool)
                     ((Atom:num->(term)list->form) (ff:num) []))
                   (x:form->bool)))
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((Atom:num->(term)list->form) (ff:num) [])) [9]
      proof
        assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) [10];
        !(v:num->A) (cl:form->bool).
            ~((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A) /\
              (cl:form->bool) IN (s:(form->bool)->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ((interp:(form->bool)->form) (cl:form->bool)))
            ==> (!(x:form->bool) (v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A) /\
                     (x:form->bool) IN (s:(form->bool)->bool)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (((interp:(form->bool)->form) o
                           (falsify:form->(form->bool)->form->bool)
                           ((Atom:num->(term)list->form) (ff:num) []))
                         (x:form->bool)))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [11]
        proof
          let v be num->A;
          let cl be form->bool;
          ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool))
          ==> (cl:form->bool) IN (s:(form->bool)->bool)
          ==> (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
          ==> (!(x:form->bool) (v:num->A).
                   (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A) /\
                   (x:form->bool) IN (s:(form->bool)->bool)
                   ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       (((interp:(form->bool)->form) o
                         (falsify:form->(form->bool)->form->bool)
                         ((Atom:num->(term)list->form) (ff:num) []))
                       (x:form->bool)))
          ==> (!(v:num->A).
                   (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((Atom:num->(term)list->form) (ff:num) [])) [12]
          proof
            assume ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((interp:(form->bool)->form) (cl:form->bool)) [13];
            assume (cl:form->bool) IN (s:(form->bool)->bool) [14];
            assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A) [15];
            (definite:(form->bool)->bool) (cl:form->bool)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((interp:(form->bool)->form) (cl:form->bool))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [16]
            proof
              assume (definite:(form->bool)->bool) (cl:form->bool) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,17;
            ~(definite:(form->bool)->bool) (cl:form->bool)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((interp:(form->bool)->form)
                ((Atom:num->(term)list->form) (ff:num) [] INSERT
                 (cl:form->bool)))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [18]
            proof
              assume ~(definite:(form->bool)->bool) (cl:form->bool) [19];
              (FINITE:(form->bool)->bool) (cl:form->bool) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,10,15,14,13,19;
              (FINITE:(form->bool)->bool) (cl:form->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ((interp:(form->bool)->form)
                  ((Atom:num->(term)list->form) (ff:num) [] INSERT
                   (cl:form->bool))) =
                  ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((Atom:num->(term)list->form) (ff:num) []) \/
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (cl:form->bool))) [21]
              proof
                assume (FINITE:(form->bool)->bool) (cl:form->bool) [22];
                ~(?(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      (p:form))
                ==> (?(p:form).
                         ((p:form) =
                          (Atom:num->(term)list->form) (ff:num) [] \/
                          (p:form) IN (cl:form->bool)) /\
                         (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (p:form)) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((Atom:num->(term)list->form) (ff:num) []) [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,10,15,14,19,22;
                ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool))
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((interp:(form->bool)->form)
                    ((Atom:num->(term)list->form) (ff:num) [] INSERT
                     (cl:form->bool))) =
                    ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Atom:num->(term)list->form) (ff:num) []) \/
                     (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (cl:form->bool))) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_INTERP; FINITE_INSERT; IN_INSERT]),5,4,3,10,15,14,19,22,23;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((interp:(form->bool)->form)
                ((Atom:num->(term)list->form) (ff:num) [] INSERT
                 (cl:form->bool))) =
                ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((Atom:num->(term)list->form) (ff:num) []) \/
                 (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (cl:form->bool))) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(holds M (v:num->A) (interp cl))")),5,4,3,10,15,14,13,19,22,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,10,15,14,13,19,22,25;
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ((interp:(form->bool)->form)
              ((Atom:num->(term)list->form) (ff:num) [] INSERT
               (cl:form->bool))) =
              ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((Atom:num->(term)list->form) (ff:num) []) \/
               (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((interp:(form->bool)->form) (cl:form->bool))) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (cl:form->bool)") ASSUME_TAC),5,4,3,10,15,14,13,19,20,21;
              !(v':num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v':num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((Atom:num->(term)list->form) (ff:num) [])
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v':num->A)
                      ((Atom:num->(term)list->form) (ff:num) []) [27]
              proof
                let v' be num->A;
                assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v':num->A) [28];
                !(x:num).
                    (x:num) IN
                    (FV:form->num->bool)
                    ((Atom:num->(term)list->form) (ff:num) [])
                    ==> (v:num->A) (x:num) = (v':num->A) (x:num) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FV; NOT_IN_EMPTY; MAP; LIST_UNION]),5,4,3,10,15,14,13,19,28;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                ((Atom:num->(term)list->form) (ff:num) []) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v':num->A)
                ((Atom:num->(term)list->form) (ff:num) []) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),5,4,3,10,15,14,13,19,28,29;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,10,15,14,13,19,28,30;
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ((Atom:num->(term)list->form) (ff:num) [])
              ==> (!(v:num->A).
                       (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Atom:num->(term)list->form) (ff:num) [])) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th))),5,4,3,10,15,14,13,19,27;
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ((Atom:num->(term)list->form) (ff:num) []) \/
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ((interp:(form->bool)->form) (cl:form->bool))
              ==> (!(v:num->A).
                       (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Atom:num->(term)list->form) (ff:num) [])) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,19,31;
              (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ((interp:(form->bool)->form)
              ((Atom:num->(term)list->form) (ff:num) [] INSERT
               (cl:form->bool)))
              ==> (!(v:num->A).
                       (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (v:num->A)
                           ((Atom:num->(term)list->form) (ff:num) [])) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds M (v:num->A) (interp (Atom ff [] INSERT cl)) <=>\n                  holds M v (Atom ff []) \\/ holds M v (interp cl)")
  SUBST1_TAC),5,4,3,10,15,14,13,19,26,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,19,33;
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((interp:(form->bool)->form)
            (if (definite:(form->bool)->bool) (cl:form->bool)
             then (cl:form->bool)
             else (Atom:num->(term)list->form) (ff:num) [] INSERT
                  (cl:form->bool)))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,10,15,14,13,16,18;
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (((interp:(form->bool)->form) o
              (falsify:form->(form->bool)->form->bool)
              ((Atom:num->(term)list->form) (ff:num) []))
            (cl:form->bool))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM; falsify]),5,4,3,10,15,14,13,34;
            ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) /\
             (cl:form->bool) IN (s:(form->bool)->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (((interp:(form->bool)->form) o
                   (falsify:form->(form->bool)->form->bool)
                   ((Atom:num->(term)list->form) (ff:num) []))
                 (cl:form->bool)))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,15,14,13,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "cl:form->bool"; parse_term "v:num->A"]))),5,4,3,10,15,14,13,36;
          ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A) /\
           (cl:form->bool) IN (s:(form->bool)->bool)) /\
          ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ((interp:(form->bool)->form) (cl:form->bool))
          ==> (!(x:form->bool) (v:num->A).
                   (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A) /\
                   (x:form->bool) IN (s:(form->bool)->bool)
                   ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       (((interp:(form->bool)->form) o
                         (falsify:form->(form->bool)->form->bool)
                         ((Atom:num->(term)list->form) (ff:num) []))
                       (x:form->bool)))
          ==> (!(v:num->A).
                   (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       ((Atom:num->(term)list->form) (ff:num) [])) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,10,37;
        !(x:form->bool) (v:num->A).
            ~((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A) /\
              (x:form->bool) IN (s:(form->bool)->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ((interp:(form->bool)->form) (x:form->bool)))
            ==> (!(x:form->bool) (v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A) /\
                     (x:form->bool) IN (s:(form->bool)->bool)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (((interp:(form->bool)->form) o
                           (falsify:form->(form->bool)->form->bool)
                           ((Atom:num->(term)list->form) (ff:num) []))
                         (x:form->bool)))
            ==> (!(v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((Atom:num->(term)list->form) (ff:num) [])) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "cl:form->bool"; parse_term "v:num->A"]),5,4,3,10,11;
        (?(x:form->bool) (v:num->A).
             ~((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (x:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (x:form->bool))))
        ==> (!(x:form->bool) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (x:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (((interp:(form->bool)->form) o
                       (falsify:form->(form->bool)->form->bool)
                       ((Atom:num->(term)list->form) (ff:num) []))
                     (x:form->bool)))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Atom:num->(term)list->form) (ff:num) [])) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,10,38;
        ~(!(x:form->bool) (v:num->A).
              (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A) /\
              (x:form->bool) IN (s:(form->bool)->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ((interp:(form->bool)->form) (x:form->bool)))
        ==> (!(x:form->bool) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (x:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (((interp:(form->bool)->form) o
                       (falsify:form->(form->bool)->form->bool)
                       ((Atom:num->(term)list->form) (ff:num) []))
                     (x:form->bool)))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((Atom:num->(term)list->form) (ff:num) [])) [40]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM]),5,4,3,10,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,40;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(Dom M):A->bool = {}")),5,4,3,7,9;
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (!(x:form->bool) (v:num->A).
                (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A) /\
                (x:form->bool) IN (s:(form->bool)->bool)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((interp:(form->bool)->form) (x:form->bool)))))
    ==> (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {}) /\
             (!(x:form->bool) (v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A) /\
                  (x:form->bool) IN (s:(form->bool)->bool)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      (((interp:(form->bool)->form) o
                        (falsify:form->(form->bool)->form->bool)
                        ((Atom:num->(term)list->form) (ff:num) []))
                      (x:form->bool)))
             ==> (!(v:num->A).
                      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((Atom:num->(term)list->form) (ff:num) []))) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),5,4,3,6;
    !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (!(x:form->bool) (v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) /\
             (x:form->bool) IN (s:(form->bool)->bool)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((interp:(form->bool)->form) (x:form->bool)))
        ==> (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) /\
                 (!(x:form->bool) (v:num->A).
                      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A) /\
                      (x:form->bool) IN (s:(form->bool)->bool)
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          (((interp:(form->bool)->form) o
                            (falsify:form->(form->bool)->form->bool)
                            ((Atom:num->(term)list->form) (ff:num) []))
                          (x:form->bool)))
                 ==> (!(v:num->A).
                          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (v:num->A)
                              ((Atom:num->(term)list->form) (ff:num)
                              [])))
        ==> (F:bool) [42]
    proof
      let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
      assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {}) /\
             (!(x:form->bool) (v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A) /\
                  (x:form->bool) IN (s:(form->bool)->bool)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((interp:(form->bool)->form) (x:form->bool))) [43];
      !(v:num->A) (cl:form->bool).
          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (\(p:num) (args:(A)list).
                if (p:num) = (ff:num) /\ (args:(A)list) = []
                then (F:bool)
                else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (p:num)
                     (args:(A)list)))
          (v:num->A) /\
          (cl:form->bool) IN (s:(form->bool)->bool)
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (\(p:num) (args:(A)list).
                    if (p:num) = (ff:num) /\ (args:(A)list) = []
                    then (F:bool)
                    else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (p:num)
                         (args:(A)list)))
              (v:num->A)
              (((interp:(form->bool)->form) o
                (falsify:form->(form->bool)->form->bool)
                ((Atom:num->(term)list->form) (ff:num) []))
              (cl:form->bool)) [44]
      proof
        let v be num->A;
        let cl be form->bool;
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (\(p:num) (args:(A)list).
              if (p:num) = (ff:num) /\ (args:(A)list) = []
              then (F:bool)
              else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (p:num)
                   (args:(A)list)))
        (v:num->A) =
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [valuation; Dom_DEF]),5,4,3,43;
        (cl:form->bool) IN (s:(form->bool)->bool)
        ==> (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A)
            (((interp:(form->bool)->form) o
              (falsify:form->(form->bool)->form->bool)
              ((Atom:num->(term)list->form) (ff:num) []))
            (cl:form->bool)) [46]
        proof
          assume (cl:form->bool) IN (s:(form->bool)->bool) [47];
          assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) [48];
          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
          ==> ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (\(p:num) (args:(A)list).
                    if (p:num) = (ff:num) /\ (args:(A)list) = []
                    then (F:bool)
                    else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (p:num)
                         (args:(A)list)))
              (v:num->A)
              (((interp:(form->bool)->form) o
                (falsify:form->(form->bool)->form->bool)
                ((Atom:num->(term)list->form) (ff:num) []))
              (cl:form->bool)) [49]
          proof
            assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) [50];
            (FINITE:(form->bool)->bool) (cl:form->bool) [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,48,47,50;
            (FINITE:(form->bool)->bool) (cl:form->bool)
            ==> ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (cl:form->bool) IN (s:(form->bool)->bool)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((interp:(form->bool)->form) (cl:form->bool)))
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (((interp:(form->bool)->form) o
                  (falsify:form->(form->bool)->form->bool)
                  ((Atom:num->(term)list->form) (ff:num) []))
                (cl:form->bool)) [52]
            proof
              assume (FINITE:(form->bool)->bool) (cl:form->bool) [53];
              !(p:form).
                  (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (p:form)
                  ==> (p:form) IN (cl:form->bool)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                       (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                       (\(p:num) (args:(A)list).
                            if (p:num) = (ff:num) /\
                               (args:(A)list) = []
                            then (F:bool)
                            else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 (p:num)
                                 (args:(A)list)))
                      (v:num->A)
                      ((interp:(form->bool)->form)
                      ((falsify:form->(form->bool)->form->bool)
                       ((Atom:num->(term)list->form) (ff:num) [])
                      (cl:form->bool))) [54]
              proof
                let p be form;
                assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (v:num->A)
                       (p:form) [55];
                assume (p:form) IN (cl:form->bool) [56];
                !(r:num) (zs:(A)list).
                    (r:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                    (predicates_form:form->num#num->bool) (p:form)
                    ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (r:num)
                        (zs:(A)list) =
                        (if (r:num) = (ff:num) /\ (zs:(A)list) = []
                         then (F:bool)
                         else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (r:num)
                              (zs:(A)list)) [57]
                proof
                  let r be num;
                  let zs be (A)list;
                  (r:num) = (ff:num) /\ (zs:(A)list) = []
                  ==> (r:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (predicates_form:form->num#num->bool) (p:form)
                  ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (r:num)
                      (zs:(A)list) =
                      (F:bool) [58]
                  proof
                    assume (r:num) = (ff:num) /\ (zs:(A)list) = [] [59];
                    ~(?(t:form->bool).
                          (t:form->bool) IN (s:(form->bool)->bool) /\
                          (Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (t:form->bool))
                    ==> ~(?(t:form->bool).
                              (t:form->bool) IN (s:(form->bool)->bool) /\
                              (Atom:num->(term)list->form) (ff:num) [] IN
                              (t:form->bool))
                    ==> ~((Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool)) /\
                        ~((Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (cl:form->bool)) [60]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,48,47,50,53,56,59;
                    ~((Not:form->form)
                      ((Atom:num->(term)list->form) (ff:num) []) IN
                      (UNIONS:((form->bool)->bool)->form->bool)
                      (s:(form->bool)->bool))
                    ==> ~((Atom:num->(term)list->form) (ff:num) [] IN
                          (UNIONS:((form->bool)->bool)->form->bool)
                          (s:(form->bool)->bool))
                    ==> ~((Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool)) /\
                        ~((Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (cl:form->bool)) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS]),5,48,47,50,53,56,59,60;
                    ~((Atom:num->(term)list->form) (ff:num) [] IN
                      (UNIONS:((form->bool)->bool)->form->bool)
                      (s:(form->bool)->bool))
                    ==> ~((Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool)) /\
                        ~((Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (cl:form->bool)) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(Not(Atom ff []) IN UNIONS s)")),5,3,48,47,50,53,56,59,61;
                    ~((Atom:num->(term)list->form) (ff:num) [] IN
                      (cl:form->bool)) /\
                    ~((Not:form->form)
                      ((Atom:num->(term)list->form) (ff:num) []) IN
                      (cl:form->bool)) [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~((Atom ff []) IN UNIONS s)")),5,4,3,48,47,50,53,56,59,62;
                    (literal:form->bool) (p:form) [64]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),5,4,3,48,47,50,53,56,59;
                    !(q:num) (l:(term)list).
                        (p:form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (ff:num),0 IN
                            (predicates_form:form->num#num->bool)
                            (p:form)
                        ==> (Atom:num->(term)list->form) (ff:num) [] IN
                            (cl:form->bool) \/
                            (Not:form->form)
                            ((Atom:num->(term)list->form) (ff:num) []) IN
                            (cl:form->bool) [65]
                    proof
                      let q be num;
                      let l be (term)list;
                      assume (p:form) =
                             (Atom:num->(term)list->form) (q:num)
                             (l:(term)list) [66];
                      (Atom:num->(term)list->form) (q:num)
                      (l:(term)list) IN
                      (cl:form->bool)
                      ==> (ff:num) = (q:num) /\
                          0 = (LENGTH:(term)list->num) (l:(term)list)
                      ==> (Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool) \/
                          (Atom:num->(term)list->form) (ff:num) [] -->
                          (False:form) IN
                          (cl:form->bool) [67]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LENGTH_EQ_NIL]),5,4,3,48,47,50,53,59,66;
                      (p:form) IN (cl:form->bool)
                      ==> (ff:num),0 IN
                          (predicates_form:form->num#num->bool)
                          (p:form)
                      ==> (Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool) \/
                          (Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (cl:form->bool) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [predicates_form;
  IN_INSERT;
  NOT_IN_EMPTY;
  PAIR_EQ;
  Not_DEF;
  IN_UNION;
  NOT_IN_EMPTY]),5,4,3,48,47,50,53,59,66,67;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN cl")),5,4,3,48,47,50,53,56,59,66,68;
                    !(q:form) (q':num) (l:(term)list).
                        (p:form) = (Not:form->form) (q:form)
                        ==> (q:form) =
                            (Atom:num->(term)list->form) (q':num)
                            (l:(term)list)
                        ==> (ff:num),0 IN
                            (predicates_form:form->num#num->bool)
                            (p:form)
                        ==> (Atom:num->(term)list->form) (ff:num) [] IN
                            (cl:form->bool) \/
                            (Not:form->form)
                            ((Atom:num->(term)list->form) (ff:num) []) IN
                            (cl:form->bool) [69]
                    proof
                      let q be form;
                      let q' be num;
                      let l be (term)list;
                      assume (p:form) = (Not:form->form) (q:form) [70];
                      assume (q:form) =
                             (Atom:num->(term)list->form) (q':num)
                             (l:(term)list) [71];
                      (Atom:num->(term)list->form) (q':num)
                      (l:(term)list) -->
                      (False:form) IN
                      (cl:form->bool)
                      ==> (ff:num) = (q':num) /\
                          0 = (LENGTH:(term)list->num) (l:(term)list)
                      ==> (Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool) \/
                          (Atom:num->(term)list->form) (ff:num) [] -->
                          (False:form) IN
                          (cl:form->bool) [72]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LENGTH_EQ_NIL]),5,4,3,48,47,50,53,59,71,70;
                      (p:form) IN (cl:form->bool)
                      ==> (ff:num),0 IN
                          (predicates_form:form->num#num->bool)
                          (p:form)
                      ==> (Atom:num->(term)list->form) (ff:num) [] IN
                          (cl:form->bool) \/
                          (Not:form->form)
                          ((Atom:num->(term)list->form) (ff:num) []) IN
                          (cl:form->bool) [73] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [predicates_form;
  IN_INSERT;
  NOT_IN_EMPTY;
  PAIR_EQ;
  Not_DEF;
  IN_UNION;
  NOT_IN_EMPTY]),5,4,3,48,47,50,53,59,71,70,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN cl")),5,4,3,48,47,50,53,56,59,71,70,73;
                    (?(q:num) (l:(term)list).
                         (p:form) =
                         (Atom:num->(term)list->form) (q:num)
                         (l:(term)list)) \/
                    (?(q:form).
                         (?(q':num) (l:(term)list).
                              (q:form) =
                              (Atom:num->(term)list->form) (q':num)
                              (l:(term)list)) /\
                         (p:form) = (Not:form->form) (q:form))
                    ==> (ff:num),0 IN
                        (predicates_form:form->num#num->bool) (p:form)
                    ==> (Atom:num->(term)list->form) (ff:num) [] IN
                        (cl:form->bool) \/
                        (Not:form->form)
                        ((Atom:num->(term)list->form) (ff:num) []) IN
                        (cl:form->bool) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,4,3,48,47,50,53,56,59,65,69;
                    (literal:form->bool) (p:form)
                    ==> (ff:num),0 IN
                        (predicates_form:form->num#num->bool) (p:form)
                    ==> (Atom:num->(term)list->form) (ff:num) [] IN
                        (cl:form->bool) \/
                        (Not:form->form)
                        ((Atom:num->(term)list->form) (ff:num) []) IN
                        (cl:form->bool) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [literal; ATOM]),5,4,3,48,47,50,53,56,59,74;
                    (ff:num),0 IN
                    (predicates_form:form->num#num->bool) (p:form)
                    ==> (Atom:num->(term)list->form) (ff:num) [] IN
                        (cl:form->bool) \/
                        (Not:form->form)
                        ((Atom:num->(term)list->form) (ff:num) []) IN
                        (cl:form->bool) [76]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "literal p") MP_TAC),5,4,3,48,47,50,53,56,59,64,75;
                    ~((Atom:num->(term)list->form) (ff:num) [] IN
                      (cl:form->bool)) /\
                    ~((Not:form->form)
                      ((Atom:num->(term)list->form) (ff:num) []) IN
                      (cl:form->bool))
                    ==> ~((ff:num),0 IN
                          (predicates_form:form->num#num->bool)
                          (p:form)) [77]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~a /\\ ~b ==> ~c <=> c ==> a \\/ b")]),5,4,3,48,47,50,53,56,59,76;
                    ~((ff:num),0 IN
                      (predicates_form:form->num#num->bool) (p:form)) [78]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~((Atom ff []) IN cl) /\\ ~(Not(Atom ff []) IN cl)") MP_TAC),5,4,3,48,47,50,53,56,59,63,77;
                    (ff:num),0 IN
                    (predicates_form:form->num#num->bool) (p:form)
                    ==> ~(Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (ff:num)
                         [] [79]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~a ==> a ==> b"))),5,4,3,48,47,50,53,56,59,78;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),5,4,3,48,47,50,53,56,59,79;
                  ~((r:num) = (ff:num) /\ (zs:(A)list) = [])
                  ==> (r:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (predicates_form:form->num#num->bool) (p:form)
                  ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (r:num)
                      (zs:(A)list) =
                      (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (r:num)
                      (zs:(A)list) [80]
                  proof
                    assume ~((r:num) = (ff:num) /\ (zs:(A)list) = []) [81];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LENGTH]),5,4,3,48,47,50,53,56,81;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,48,47,50,53,56,58,80;
                !(P:num) (zs:(A)list).
                    (P:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                    (predicates_form:form->num#num->bool) (p:form)
                    ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (P:num)
                        (zs:(A)list) =
                        (if (P:num) = (ff:num) /\ (zs:(A)list) = []
                         then (F:bool)
                         else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (P:num)
                              (zs:(A)list)) [82]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "r:num"; parse_term "zs:(A)list"]),5,4,3,48,47,50,53,56,57;
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list))) /\
                (!(f:num) (zs:(A)list).
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (f:num)
                     (zs:(A)list) =
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                      (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                      (\(p:num) (args:(A)list).
                           if (p:num) = (ff:num) /\ (args:(A)list) = []
                           then (F:bool)
                           else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                (p:num)
                                (args:(A)list)))
                     (f:num)
                     (zs:(A)list)) /\
                (!(P:num) (zs:(A)list).
                     (P:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                     (predicates_form:form->num#num->bool) (p:form)
                     ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (P:num)
                         (zs:(A)list) =
                         (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                          (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                          (\(p:num) (args:(A)list).
                               if (p:num) = (ff:num) /\
                                  (args:(A)list) = []
                               then (F:bool)
                               else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    (p:num)
                                    (args:(A)list)))
                         (P:num)
                         (zs:(A)list)) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF; Dom_DEF; Pred_DEF]),5,4,3,48,47,50,53,56,82;
                !(v:num->A).
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    (p:form) =
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (\(p:num) (args:(A)list).
                          if (p:num) = (ff:num) /\ (args:(A)list) = []
                          then (F:bool)
                          else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (p:num)
                               (args:(A)list)))
                    (v:num->A)
                    (p:form) [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_PREDICATES),5,4,3,48,47,50,53,56,83;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form) =
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (p:form) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),5,4,3,48,47,50,53,56,84;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A)
                (p:form)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (\(p:num) (args:(A)list).
                          if (p:num) = (ff:num) /\ (args:(A)list) = []
                          then (F:bool)
                          else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (p:num)
                               (args:(A)list)))
                    (v:num->A)
                    (p:form) [86]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),5,4,3,48,47,50,53,56,85;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (p:form) [87]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds M (v:num->A) p")),5,4,3,48,47,50,53,56,55,86;
                (p:form) IN (cl:form->bool) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (p:form) [88]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,48,47,50,53,56,55,87;
                ?(p:form).
                    (p:form) IN (cl:form->bool) /\
                    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (\(p:num) (args:(A)list).
                          if (p:num) = (ff:num) /\ (args:(A)list) = []
                          then (F:bool)
                          else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (p:num)
                               (args:(A)list)))
                    (v:num->A)
                    (p:form) [89]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:form")),5,4,3,48,47,50,53,56,55,88;
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                ((interp:(form->bool)->form) (cl:form->bool)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HOLDS_INTERP]),5,4,3,48,47,50,53,56,55,89;
                (FINITE:(form->bool)->bool) (cl:form->bool) /\
                (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                ((interp:(form->bool)->form) (cl:form->bool)) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,48,47,50,53,56,55,90;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FALSIFY),5,4,3,48,47,50,53,56,55,91;
              (?(p:form).
                   (p:form) IN (cl:form->bool) /\
                   (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form))
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                   (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                   (\(p:num) (args:(A)list).
                        if (p:num) = (ff:num) /\ (args:(A)list) = []
                        then (F:bool)
                        else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (p:num)
                             (args:(A)list)))
                  (v:num->A)
                  ((interp:(form->bool)->form)
                  ((falsify:form->(form->bool)->form->bool)
                   ((Atom:num->(term)list->form) (ff:num) [])
                  (cl:form->bool))) [92]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:form") STRIP_ASSUME_TAC)),5,4,3,48,47,50,53,54;
              ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((interp:(form->bool)->form) (cl:form->bool)))
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                   (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                   (\(p:num) (args:(A)list).
                        if (p:num) = (ff:num) /\ (args:(A)list) = []
                        then (F:bool)
                        else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                             (p:num)
                             (args:(A)list)))
                  (v:num->A)
                  (((interp:(form->bool)->form) o
                    (falsify:form->(form->bool)->form->bool)
                    ((Atom:num->(term)list->form) (ff:num) []))
                  (cl:form->bool)) [93]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM; HOLDS_INTERP; FINITE_INSERT; IN_INSERT]),5,4,3,48,47,50,53,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,48,47,50,53,93;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE (cl:form->bool)") ASSUME_TAC),5,4,3,48,47,50,51,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) MP_TAC (SPECL [parse_term "cl:form->bool"; parse_term "v:num->A"])))),5,4,3,43,48,47,49;
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (cl:form->bool) IN (s:(form->bool)->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A)
            (((interp:(form->bool)->form) o
              (falsify:form->(form->bool)->form->bool)
              ((Atom:num->(term)list->form) (ff:num) []))
            (cl:form->bool)) [94]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,43,46;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "valuation(Dom M,Fun M,\n         (\\p args. if (p = ff) /\\ (args = []) then F else Pred M p args)) v =\n    valuation M (v:num->A)")
  SUBST1_TAC),5,4,3,43,45,94;
      !(x:form->bool) (v:num->A).
          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (\(p:num) (args:(A)list).
                if (p:num) = (ff:num) /\ (args:(A)list) = []
                then (F:bool)
                else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (p:num)
                     (args:(A)list)))
          (v:num->A) /\
          (x:form->bool) IN (s:(form->bool)->bool)
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
               (\(p:num) (args:(A)list).
                    if (p:num) = (ff:num) /\ (args:(A)list) = []
                    then (F:bool)
                    else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (p:num)
                         (args:(A)list)))
              (v:num->A)
              (((interp:(form->bool)->form) o
                (falsify:form->(form->bool)->form->bool)
                ((Atom:num->(term)list->form) (ff:num) []))
              (x:form->bool)) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "cl:form->bool"; parse_term "v:num->A"]),5,4,3,43,44;
      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (\(p:num) (args:(A)list).
              if (p:num) = (ff:num) /\ (args:(A)list) = []
              then (F:bool)
              else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (p:num)
                   (args:(A)list))) =
        {}) /\
      (!(x:form->bool) (v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
            (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
            (\(p:num) (args:(A)list).
                 if (p:num) = (ff:num) /\ (args:(A)list) = []
                 then (F:bool)
                 else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (p:num)
                      (args:(A)list)))
           (v:num->A) /\
           (x:form->bool) IN (s:(form->bool)->bool)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                (\(p:num) (args:(A)list).
                     if (p:num) = (ff:num) /\ (args:(A)list) = []
                     then (F:bool)
                     else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (p:num)
                          (args:(A)list)))
               (v:num->A)
               (((interp:(form->bool)->form) o
                 (falsify:form->(form->bool)->form->bool)
                 ((Atom:num->(term)list->form) (ff:num) []))
               (x:form->bool))) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [Dom_DEF]),5,4,3,43,95;
      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
         (\(p:num) (args:(A)list).
              if (p:num) = (ff:num) /\ (args:(A)list) = []
              then (F:bool)
              else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (p:num)
                   (args:(A)list))) =
        {}) [97]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [Dom_DEF]),5,4,3,43;
      ?(v:num->A).
          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (\(p:num) (args:(A)list).
                if (p:num) = (ff:num) /\ (args:(A)list) = []
                then (F:bool)
                else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (p:num)
                     (args:(A)list)))
          (v:num->A) [98]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),5,4,3,43,97;
      ~(!(v:num->A).
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                ((Atom:num->(term)list->form) (ff:num) [])) [99]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [holds; Pred_DEF; MAP; NOT_FORALL_THM]),5,4,3,43,98;
      (~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
          (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
          (\(p:num) (args:(A)list).
               if (p:num) = (ff:num) /\ (args:(A)list) = []
               then (F:bool)
               else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (p:num)
                    (args:(A)list))) =
         {}) /\
       (!(x:form->bool) (v:num->A).
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A) /\
            (x:form->bool) IN (s:(form->bool)->bool)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (((interp:(form->bool)->form) o
                  (falsify:form->(form->bool)->form->bool)
                  ((Atom:num->(term)list->form) (ff:num) []))
                (x:form->bool)))) /\
      ~(!(v:num->A).
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                ((Atom:num->(term)list->form) (ff:num) [])) [100]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,43,96,99;
      (~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
          (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
          (\(p:num) (args:(A)list).
               if (p:num) = (ff:num) /\ (args:(A)list) = []
               then (F:bool)
               else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (p:num)
                    (args:(A)list))) =
         {}) /\
       (!(x:form->bool) (v:num->A).
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
             (\(p:num) (args:(A)list).
                  if (p:num) = (ff:num) /\ (args:(A)list) = []
                  then (F:bool)
                  else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (p:num)
                       (args:(A)list)))
            (v:num->A) /\
            (x:form->bool) IN (s:(form->bool)->bool)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                (((interp:(form->bool)->form) o
                  (falsify:form->(form->bool)->form->bool)
                  ((Atom:num->(term)list->form) (ff:num) []))
                (x:form->bool)))
       ==> (!(v:num->A).
                (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                 (\(p:num) (args:(A)list).
                      if (p:num) = (ff:num) /\ (args:(A)list) = []
                      then (F:bool)
                      else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           (p:num)
                           (args:(A)list)))
                (v:num->A)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
                     (\(p:num) (args:(A)list).
                          if (p:num) = (ff:num) /\ (args:(A)list) = []
                          then (F:bool)
                          else (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               (p:num)
                               (args:(A)list)))
                    (v:num->A)
                    ((Atom:num->(term)list->form) (ff:num) [])))
      ==> (F:bool) [101]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,43,100;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "((Dom M):A->bool),Fun M,\n    (\\p args. if (p = ff) /\\ (args = []) then F else Pred M p args)")))),5,4,3,43,101;
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) /\
         (!(x:form->bool) (v:num->A).
              (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A) /\
              (x:form->bool) IN (s:(form->bool)->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (((interp:(form->bool)->form) o
                    (falsify:form->(form->bool)->form->bool)
                    ((Atom:num->(term)list->form) (ff:num) []))
                  (x:form->bool)))
         ==> (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((Atom:num->(term)list->form) (ff:num) [])))
    ==> (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (!(x:form->bool) (v:num->A).
                    (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A) /\
                    (x:form->bool) IN (s:(form->bool)->bool)
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((interp:(form->bool)->form) (x:form->bool))))) [102]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (then_ GEN_TAC DISCH_TAC) (MP_TAC th))),5,4,3,42;
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (!(x:form->bool) (v:num->A).
                (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (v:num->A) /\
                (x:form->bool) IN (s:(form->bool)->bool)
                ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ((interp:(form->bool)->form) (x:form->bool))))) =
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) /\
         (!(x:form->bool) (v:num->A).
              (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A) /\
              (x:form->bool) IN (s:(form->bool)->bool)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (((interp:(form->bool)->form) o
                    (falsify:form->(form->bool)->form->bool)
                    ((Atom:num->(term)list->form) (ff:num) []))
                  (x:form->bool)))
         ==> (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((Atom:num->(term)list->form) (ff:num) []))) [103]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,41,102;
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~(~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           (s:(form->bool)->bool))) =
    (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) /\
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         ((interp:(form->bool)->form) o
          (falsify:form->(form->bool)->form->bool)
          ((Atom:num->(term)list->form) (ff:num) []))
         (s:(form->bool)->bool)
         ==> (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((Atom:num->(term)list->form) (ff:num) []))) [104]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SATISFIES_IMAGE]),5,4,3,103;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; GSYM IMAGE_o]),5,4,3,104;
  (!(c:form->bool).
       (c:form->bool) IN (s:(form->bool)->bool)
       ==> (clause:(form->bool)->bool) (c:form->bool)) /\
  ~((Atom:num->(term)list->form) (ff:num) [] IN
    (UNIONS:((form->bool)->bool)->form->bool) (s:(form->bool)->bool)) /\
  ~((Not:form->form) ((Atom:num->(term)list->form) (ff:num) []) IN
    (UNIONS:((form->bool)->bool)->form->bool) (s:(form->bool)->bool))
  ==> ~(?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (s:(form->bool)->bool)) =
      (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           ((IMAGE:((form->bool)->form->bool)->((form->bool)->bool)->(form->bool)->bool)
            ((falsify:form->(form->bool)->form->bool)
            ((Atom:num->(term)list->form) (ff:num) []))
           (s:(form->bool)->bool))
           ==> (!(v:num->A).
                    (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A)
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        ((Atom:num->(term)list->form) (ff:num) []))) [105]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfiable]),105;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Minimal model.                                                            *)
(* ------------------------------------------------------------------------- *)

let minmodel = new_definition
  `minmodel s =
     herbase(functions s),
     Fn,
     (\p zs. !H. (Dom(H) = herbase(functions s)) /\
                 (Fun(H) = Fn) /\
                 H satisfies s
                 ==> Pred(H) p zs)`;;

(* ------------------------------------------------------------------------- *)
(* Is minimal w.r.t. deduction of atomic formulas.                           *)
(* ------------------------------------------------------------------------- *)

let MINMODEL_MINIMAL = Miz3_inline.prove
 (`!p v s.
        atom p
        ==> (holds (minmodel s) v p <=>
             !H. (Dom(H) = herbase(functions s)) /\
                 (Fun(H) = Fn) /\ H satisfies s
                 ==> holds H v p)`,
  ("@binding:Logic/prolog.ml:174:4:MINMODEL_MINIMAL:0", {miz|!(p:form) (v:num->term) (s:form->bool).
    (atom:form->bool) (p:form)
    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (s:form->bool))
        (v:num->term)
        (p:form) =
        (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             (Fn:num->(term)list->term) /\
             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 (p:form)) [1]
proof
  !(s:form->bool) (v:num->term) (p:form).
      (atom:form->bool) (p:form)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          (s:form->bool))
          (v:num->term)
          (p:form) =
          (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   (p:form)) [2]
  proof
    let s be form->bool;
    let v be num->term;
    let p be form;
    !(p':num) (args:(term)list).
        (p:form) =
        (Atom:num->(term)list->form) (p':num) (args:(term)list)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (s:form->bool))
            (v:num->term)
            (p:form) =
            (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) /\
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) /\
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (s:form->bool)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form)) [3]
    proof
      let p be num;
      let args be (term)list;
      !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
          (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      (s:form->bool)),
                      (Fn:num->(term)list->term),
                      (\(p:num) (zs:(term)list).
                           !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               (s:form->bool)) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (s:form->bool)
                               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (p:num)
                                   (zs:(term)list)))
                    (v:num->term))
                   (args:(term)list)))
          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term))
                   (args:(term)list)))
          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [4]
      proof
        let H be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool)
        ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
            (Fn:num->(term)list->term)
        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
            (herbase:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool))
        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                        (s:form->bool)
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
             (v:num->term))
            (args:(term)list)) =
            (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term))
            (args:(term)list)) [5]
        proof
          assume (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (s:form->bool) [6];
          assume (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) [7];
          assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) [8];
          !(v:num->term).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                        (s:form->bool)
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
              (v:num->term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (v:num->term) [9]
          proof
            let v be num->term;
            !(t:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)),
                 (Fn:num->(term)list->term),
                 (\(p:num) (zs:(term)list).
                      !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          (s:form->bool)) /\
                          (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (Fn:num->(term)list->term) /\
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                          (s:form->bool)
                          ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (p:num)
                              (zs:(term)list)))
                (v:num->term)
                (t:term) =
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                (t:term) [10]
            proof
              let t be term;
              !(f:num) (zs:(term)list).
                  (f:num),(LENGTH:(term)list->num) (zs:(term)list) IN
                  (functions_term:term->num#num->bool) (t:term)
                  ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       (s:form->bool)),
                       (Fn:num->(term)list->term),
                       (\(p:num) (zs:(term)list).
                            !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                (s:form->bool)) /\
                                (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (Fn:num->(term)list->term) /\
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                (s:form->bool)
                                ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                    (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (p:num)
                                    (zs:(term)list)))
                      (f:num)
                      (zs:(term)list) =
                      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                      (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (f:num)
                      (zs:(term)list) [11]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [Fun_DEF]),8,7,6;
              !(v:num->term).
                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   (s:form->bool)),
                   (Fn:num->(term)list->term),
                   (\(p:num) (zs:(term)list).
                        !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (herbase:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            (s:form->bool)) /\
                            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (Fn:num->(term)list->term) /\
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                            (s:form->bool)
                            ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (p:num)
                                (zs:(term)list)))
                  (v:num->term)
                  (t:term) =
                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (v:num->term)
                  (t:term) [12]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_FUNCTIONS),8,7,6,11;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),8,7,6,12;
            !(x:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)),
                 (Fn:num->(term)list->term),
                 (\(p:num) (zs:(term)list).
                      !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          (s:form->bool)) /\
                          (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (Fn:num->(term)list->term) /\
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                          (s:form->bool)
                          ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (p:num)
                              (zs:(term)list)))
                (v:num->term)
                (x:term) =
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                (x:term) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),8,7,6,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),8,7,6,13;
          !(x:num->term).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                        (s:form->bool)
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
              (x:num->term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (x:num->term) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->term")),8,7,6,9;
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)),
           (Fn:num->(term)list->term),
           (\(p:num) (zs:(term)list).
                !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                    (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (herbase:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    (s:form->bool)) /\
                    (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                    (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (Fn:num->(term)list->term) /\
                    (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                    (s:form->bool)
                    ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (p:num)
                        (zs:(term)list))) =
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),8,7,6,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "termval\n    (herbase (functions s),\n     Fn,\n     (\\p zs.\n          !H. (Dom H = herbase (functions s)) /\\ (Fun H = Fn) /\\ H satisfies s\n              ==> Pred H p zs)) =\n    termval H")
  (fun th -> REWRITE_TAC [th])),8,7,6,15;
        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        (herbase:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        (Fn:num->(term)list->term) /\
        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool)
        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                        (s:form->bool)
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
             (v:num->term))
            (args:(term)list)) =
            (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term))
            (args:(term)list)) [16]
          by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (herbase:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (Fn:num->(term)list->term) /\
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool)
         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (p:num)
             ((MAP:(term->term)->(term)list->(term)list)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               ((herbase:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                (s:form->bool)),
                (Fn:num->(term)list->term),
                (\(p:num) (zs:(term)list).
                     !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                         (herbase:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         (s:form->bool)) /\
                         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                         (Fn:num->(term)list->term) /\
                         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                         (s:form->bool)
                         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (p:num)
                             (zs:(term)list)))
              (v:num->term))
             (args:(term)list))) =
        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (herbase:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (Fn:num->(term)list->term) /\
         (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool)
         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (p:num)
             ((MAP:(term->term)->(term)list->(term)list)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (v:num->term))
             (args:(term)list))) [17]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),16;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),17;
      !(x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
          (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      (s:form->bool)),
                      (Fn:num->(term)list->term),
                      (\(p:num) (zs:(term)list).
                           !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               (s:form->bool)) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (s:form->bool)
                               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (p:num)
                                   (zs:(term)list)))
                    (v:num->term))
                   (args:(term)list)))
          (x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (s:form->bool)
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term))
                   (args:(term)list)))
          (x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC
  (parse_term
     "H:(term->bool)#((num->((term)list->term))#(num->((term)list->bool)))"))),4;
      (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((herbase:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (s:form->bool)),
                  (Fn:num->(term)list->term),
                  (\(p:num) (zs:(term)list).
                       !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           (s:form->bool)) /\
                           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (Fn:num->(term)list->term) /\
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                           (s:form->bool)
                           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (p:num)
                               (zs:(term)list)))
                (v:num->term))
               (args:(term)list))) =
      (\(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term))
               (args:(term)list))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),18;
      (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((herbase:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (s:form->bool)),
                  (Fn:num->(term)list->term),
                  (\(p:num) (zs:(term)list).
                       !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           (s:form->bool)) /\
                           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (Fn:num->(term)list->term) /\
                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                           (s:form->bool)
                           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (p:num)
                               (zs:(term)list)))
                (v:num->term))
               (args:(term)list))) =
      (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term))
               (args:(term)list))) [20]
        by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),19;
      (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
      ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      (s:form->bool))
      (v:num->term)
      ((Atom:num->(term)list->form) (p:num) (args:(term)list)) =
      (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((Atom:num->(term)list->form) (p:num) (args:(term)list))) [21]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds; minmodel; Pred_DEF; Fun_DEF]),20;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST_ALL_TAC),21;
    !(q:num) (l:(term)list).
        (p:form) = (Atom:num->(term)list->form) (q:num) (l:(term)list)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (s:form->bool))
            (v:num->term)
            (p:form) =
            (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) /\
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) /\
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (s:form->bool)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form)) [22]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "args:term list"]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ATOM; LEFT_IMP_EXISTS_THM]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And_DEF is indeed a model of the original clauses.                            *)
(* ------------------------------------------------------------------------- *)

let HOLDS_ITLIST_IMP = Miz3_inline.prove
 (`!M v asm c.
        holds M v (ITLIST (-->) asm c) <=>
        (?p. MEM p asm /\ ~(holds M v p)) \/ holds M v c`,
  ("@binding:Logic/prolog.ml:208:4:HOLDS_ITLIST_IMP:0", {miz|!(M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)) 
    (v:num->?241981) (asm:(form)list) (c:form).
    (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
    (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
    (v:num->?241981)
    ((ITLIST:(form->form->form)->(form)list->form->form)
     ((-->):form->form->form)
     (asm:(form)list)
    (c:form)) =
    ((?(p:form).
          (MEM:form->(form)list->bool) (p:form) (asm:(form)list) /\
          ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
           (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
           (v:num->?241981)
           (p:form)) \/
     (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
     (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
     (v:num->?241981)
     (c:form)) [1]
proof
  let M be (?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool);
  !(v:num->?241981) (asm:(form)list) (c:form).
      (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
      (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
      (v:num->?241981)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((-->):form->form->form)
       (asm:(form)list)
      (c:form)) =
      ((?(p:form).
            (MEM:form->(form)list->bool) (p:form) (asm:(form)list) /\
            ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
             (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
             (v:num->?241981)
             (p:form)) \/
       (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
       (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
       (v:num->?241981)
       (c:form)) [2]
  proof
    let v be num->?241981;
    !(c:form) (asm:(form)list).
        (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
        (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
        (v:num->?241981)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((-->):form->form->form)
         (asm:(form)list)
        (c:form)) =
        ((?(p:form).
              (MEM:form->(form)list->bool) (p:form) (asm:(form)list) /\
              ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
               (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
               (v:num->?241981)
               (p:form)) \/
         (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
         (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
         (v:num->?241981)
         (c:form)) [3]
    proof
      let c be form;
      (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
      (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
      (v:num->?241981)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((-->):form->form->form)
       []
      (c:form)) =
      ((?(p:form).
            (MEM:form->(form)list->bool) (p:form) [] /\
            ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
             (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
             (v:num->?241981)
             (p:form)) \/
       (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
       (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
       (v:num->?241981)
       (c:form)) [4] by ASM_REWRITE_TAC [MEM; ITLIST; HOLDS];
      !(h:form) (t:(form)list).
          (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
          (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
          (v:num->?241981)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((-->):form->form->form)
           (t:(form)list)
          (c:form)) =
          ((?(p:form).
                (MEM:form->(form)list->bool) (p:form) (t:(form)list) /\
                ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
                 (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
                 (v:num->?241981)
                 (p:form)) \/
           (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
           (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
           (v:num->?241981)
           (c:form))
          ==> (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
              (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
              (v:num->?241981)
              ((ITLIST:(form->form->form)->(form)list->form->form)
               ((-->):form->form->form)
               ((CONS:form->(form)list->(form)list) (h:form)
               (t:(form)list))
              (c:form)) =
              ((?(p:form).
                    (MEM:form->(form)list->bool) (p:form)
                    ((CONS:form->(form)list->(form)list) (h:form)
                    (t:(form)list)) /\
                    ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
                     (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
                     (v:num->?241981)
                     (p:form)) \/
               (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
               (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
               (v:num->?241981)
               (c:form)) [5]
      proof
        let h be form;
        let t be (form)list;
        assume (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
               (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
               (v:num->?241981)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                (t:(form)list)
               (c:form)) =
               ((?(p:form).
                     (MEM:form->(form)list->bool) (p:form)
                     (t:(form)list) /\
                     ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
                      (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
                      (v:num->?241981)
                      (p:form)) \/
                (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
                (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
                (v:num->?241981)
                (c:form)) [6];
        ((holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
         (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
         (v:num->?241981)
         (h:form)
         ==> (?(p:form).
                  (MEM:form->(form)list->bool) (p:form) (t:(form)list) /\
                  ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
                   (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
                   (v:num->?241981)
                   (p:form)) \/
             (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
             (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
             (v:num->?241981)
             (c:form)) =
        ((?(p:form).
              ((p:form) = (h:form) \/
               (MEM:form->(form)list->bool) (p:form) (t:(form)list)) /\
              ~(holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
               (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
               (v:num->?241981)
               (p:form)) \/
         (holds:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool)->(num->?241981)->form->bool)
         (M:(?241981->bool)#(num->(?241981)list->?241981)#(num->(?241981)list->bool))
         (v:num->?241981)
         (c:form)) [7] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),6;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [MEM; ITLIST; HOLDS]),6,7;
    qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let breakhorn = new_definition
  `breakhorn(cl) =
        if definite cl then
          let p = @p. p IN cl /\ positive p in
          MAP (~~) (list_of_set(cl DELETE p)),p
        else MAP (~~) (list_of_set cl),False`;;

let hypotheses = new_definition
  `hypotheses cl = FST(breakhorn cl)`;;

let conclusion = new_definition
  `conclusion cl = SND(breakhorn cl)`;;

let HOLDS_HORN = prove
 (`!cl. horn(cl)
        ==> ALL atom (hypotheses cl) /\
            (if definite(cl) then atom(conclusion cl)
             else (conclusion cl = False)) /\
            !M (v:num->A).
                holds M v (interp cl) <=>
                holds M v (ITLIST (-->) (hypotheses cl) (conclusion cl))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[horn] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
   `x <= 1 ==> (x = 0) \/ (x = 1)`)) THEN
  ASM_REWRITE_TAC[definite; ARITH; conclusion; hypotheses; breakhorn] THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `ALL (\p. literal p /\ negative p) (list_of_set cl)`
      MP_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[clause]) THEN
        ASM_SIMP_TAC[GSYM ALL_MEM; MEM_LIST_OF_SET] THEN
        SUBGOAL_THEN `{p | p IN cl /\ positive p} = {}` MP_TAC THENL
         [ONCE_REWRITE_TAC[GSYM HAS_SIZE_0] THEN
          ASM_REWRITE_TAC[HAS_SIZE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `cl:form->bool` THEN ASM_REWRITE_TAC[] THEN
          SIMP_TAC[SUBSET; IN_ELIM_THM];
          REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
          MESON_TAC[positive]];
        REWRITE_TAC[ALL_MAP] THEN MATCH_MP_TAC(ONCE_REWRITE_RULE
         [IMP_CONJ] ALL_IMP) THEN
        SIMP_TAC[o_THM; negate] THEN X_GEN_TAC `p:form` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `q:form` SUBST_ALL_TAC o
                      GEN_REWRITE_RULE I [negative]) THEN
        REWRITE_TAC[Not_DEF; form_INJ] THEN
        UNDISCH_TAC `literal (Not q)` THEN
        SIMP_TAC[literal; ATOM; Not_DEF; form_DISTINCT; form_INJ] THEN
        MESON_TAC[]];
      REPEAT GEN_TAC THEN REWRITE_TAC[interp] THEN
      SPEC_TAC(`list_of_set(cl:form->bool)`,`l:form list`) THEN
      LIST_INDUCT_TAC THEN
      ASM_REWRITE_TAC[ITLIST; HOLDS; MAP; HOLDS_NEGATE] THEN
      CONV_TAC TAUT]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {p | p IN cl /\ positive p}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `cl:form->bool` THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[clause]; ALL_TAC] THEN
  SUBGOAL_THEN `{p | p IN cl /\ positive p} HAS_SIZE (SUC 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[ARITH; HAS_SIZE]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE_SUC] THEN STRIP_TAC THEN LET_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `p IN cl /\ positive p` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `~({p | p IN cl /\ positive p} = {})` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `p:form`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE_0] THEN
  REWRITE_TAC[EXTENSION; IN_DELETE; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ALL (\p. literal p /\ negative p)
                      (list_of_set(cl DELETE p))`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[clause]) THEN
      ASM_SIMP_TAC[GSYM ALL_MEM; MEM_LIST_OF_SET; FINITE_DELETE] THEN
      SUBGOAL_THEN `!q. q IN (cl DELETE p) ==> literal q /\ ~(positive q)`
       (fun th -> MESON_TAC[th; positive]) THEN
      REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ALL_MAP] THEN MATCH_MP_TAC(ONCE_REWRITE_RULE
     [IMP_CONJ] ALL_IMP) THEN
    SIMP_TAC[o_THM; negate] THEN X_GEN_TAC `r:form` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:form` SUBST_ALL_TAC o
                  GEN_REWRITE_RULE I [negative]) THEN
    REWRITE_TAC[Not_DEF; form_INJ] THEN
    UNDISCH_TAC `literal (Not q)` THEN
    SIMP_TAC[literal; ATOM; Not_DEF; form_DISTINCT; form_INJ] THEN
    MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `literal p` MP_TAC THENL
     [ASM_MESON_TAC[clause]; ALL_TAC] THEN
    REWRITE_TAC[literal] THEN STRIP_TAC THEN
    UNDISCH_TAC `positive p` THEN ASM_REWRITE_TAC[positive; negative] THEN
    REWRITE_TAC[Not_DEF; form_INJ; GSYM EXISTS_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[clause]) THEN
  ASM_SIMP_TAC[HOLDS_INTERP] THEN
  REWRITE_TAC[HOLDS_ITLIST_IMP; MEM_MAP] THEN
  ASM_SIMP_TAC[MEM_LIST_OF_SET; FINITE_DELETE] THEN
  REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[HOLDS_NEGATE]);;

let MINMODEL_MODEL = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> minmodel(IMAGE interp s) satisfies (IMAGE interp s)`,
  ("@binding:Logic/prolog.ml:313:4:MINMODEL_MODEL:0", {miz|parameter s be (form->bool)->bool;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool))
==> (minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
     (interp:(form->bool)->form)
    (s:(form->bool)->bool)) satisfies
    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
    (interp:(form->bool)->form)
    (s:(form->bool)->bool) [1]
proof
  assume !(cl:form->bool).
             (cl:form->bool) IN (s:(form->bool)->bool)
             ==> (definite:(form->bool)->bool) (cl:form->bool) [2];
  !(p:form).
      (p:form) IN
      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
      (s:(form->bool)->bool)
      ==> (!(v:num->term).
               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   (p:form)) [3]
  proof
    let p be form;
    !(cl:form->bool).
        (p:form) = (interp:(form->bool)->form) (cl:form->bool) /\
        (cl:form->bool) IN (s:(form->bool)->bool)
        ==> (!(v:num->term).
                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     (p:form)) [4]
    proof
      let cl be form->bool;
      (cl:form->bool) IN (s:(form->bool)->bool)
      ==> (!(v:num->term).
               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((interp:(form->bool)->form) (cl:form->bool))) [5]
      proof
        assume (cl:form->bool) IN (s:(form->bool)->bool) [6];
        (definite:(form->bool)->bool) (cl:form->bool) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,6;
        (definite:(form->bool)->bool) (cl:form->bool)
        ==> (!(v:num->term).
                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     ((interp:(form->bool)->form) (cl:form->bool))) [8]
        proof
          assume (definite:(form->bool)->bool) (cl:form->bool) [9];
          (horn:(form->bool)->bool) (cl:form->bool) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),2,6,9;
          (horn:(form->bool)->bool) (cl:form->bool)
          ==> (!(v:num->term).
                   (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                   ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((interp:(form->bool)->form) (cl:form->bool))) [11]
          proof
            assume (horn:(form->bool)->bool) (cl:form->bool) [12];
            !(asm:(form)list) (c:form).
                (conclusion:(form->bool)->form) (cl:form->bool) =
                (c:form)
                ==> (hypotheses:(form->bool)->(form)list)
                    (cl:form->bool) =
                    (asm:(form)list)
                ==> (ALL:(form->bool)->(form)list->bool)
                    (atom:form->bool)
                    (asm:(form)list) /\
                    (if (definite:(form->bool)->bool) (cl:form->bool)
                     then (atom:form->bool) (c:form)
                     else (c:form) = (False:form)) /\
                    (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                         (v:num->term).
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool)) =
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((ITLIST:(form->form->form)->(form)list->form->form)
                          ((-->):form->form->form)
                          (asm:(form)list)
                         (c:form)))
                ==> (!(v:num->term).
                         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool)))
                             (v:num->term)
                             ((interp:(form->bool)->form)
                             (cl:form->bool))) [13]
            proof
              let asm be (form)list;
              let c be form;
              assume (conclusion:(form->bool)->form) (cl:form->bool) =
                     (c:form) [14];
              assume (hypotheses:(form->bool)->(form)list)
                     (cl:form->bool) =
                     (asm:(form)list) [15];
              (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                   (v:num->term).
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   ((interp:(form->bool)->form) (cl:form->bool)) =
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((-->):form->form->form)
                    (asm:(form)list)
                   (c:form)))
              ==> (atom:form->bool) (c:form)
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  (asm:(form)list)
              ==> (!(v:num->term).
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           ((interp:(form->bool)->form)
                           (cl:form->bool))) [16]
              proof
                assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                           (v:num->term).
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           (v:num->term)
                           ((interp:(form->bool)->form)
                           (cl:form->bool)) =
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           (v:num->term)
                           ((ITLIST:(form->form->form)->(form)list->form->form)
                            ((-->):form->form->form)
                            (asm:(form)list)
                           (c:form)) [17];
                assume (atom:form->bool) (c:form) [18];
                assume (ALL:(form->bool)->(form)list->bool)
                       (atom:form->bool)
                       (asm:(form)list) [19];
                !(v:num->term).
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        ((ITLIST:(form->form->form)->(form)list->form->form)
                         ((-->):form->form->form)
                         (asm:(form)list)
                        (c:form)) [20]
                proof
                  let v be num->term;
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((-->):form->form->form)
                       (asm:(form)list)
                      (c:form)) [21]
                  proof
                    assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term) [22];
                    (ALL:(form->bool)->(form)list->bool)
                    ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                    (v:num->term))
                    (asm:(form)list)
                    ==> (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                             (s:(form->bool)->bool)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form)) [23]
                    proof
                      assume (ALL:(form->bool)->(form)list->bool)
                             ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                             (s:(form->bool)->bool)))
                             (v:num->term))
                             (asm:(form)list) [24];
                      !(x:form).
                          (MEM:form->(form)list->bool) (x:form)
                          (asm:(form)list) /\
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool)))
                          (v:num->term)
                          (x:form)
                          ==> (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                   (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                   (herbase:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))) /\
                                   (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                   (Fn:num->(term)list->term) /\
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                   (s:(form->bool)->bool)
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term)
                                       (x:form)) [25]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ALL_MEM; MINMODEL_MINIMAL]),2,6,9,12,15,14,19,18,17,22,24;
                      (!(x:form).
                           (MEM:form->(form)list->bool) (x:form)
                           (asm:(form)list) /\
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           (x:form)
                           ==> (\(c:form).
                                    !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                        (herbase:(num#num->bool)->term->bool)
                                        ((functions:(form->bool)->num#num->bool)
                                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                         (interp:(form->bool)->form)
                                        (s:(form->bool)->bool))) /\
                                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                        (Fn:num->(term)list->term) /\
                                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                        (s:(form->bool)->bool)
                                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                            (v:num->term)
                                            (c:form))
                               (x:form)) /\
                      (ALL:(form->bool)->(form)list->bool)
                      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                      (v:num->term))
                      (asm:(form)list) [26]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),2,6,9,12,15,14,19,18,17,22,24,25;
                      ?(P:form->bool).
                          (!(x:form).
                               (MEM:form->(form)list->bool) (x:form)
                               (asm:(form)list) /\
                               (P:form->bool) (x:form)
                               ==> (\(c:form).
                                        !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                            (herbase:(num#num->bool)->term->bool)
                                            ((functions:(form->bool)->num#num->bool)
                                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                             (interp:(form->bool)->form)
                                            (s:(form->bool)->bool))) /\
                                            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                            (Fn:num->(term)list->term) /\
                                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                            (interp:(form->bool)->form)
                                            (s:(form->bool)->bool)
                                            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                (v:num->term)
                                                (c:form))
                                   (x:form)) /\
                          (ALL:(form->bool)->(form)list->bool)
                          (P:form->bool)
                          (asm:(form)list) [27]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "holds (minmodel (IMAGE interp s)) v"))),2,6,9,12,15,14,19,18,17,22,24,26;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(c:form).
                           !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (s:(form->bool)->bool)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                      (asm:(form)list) [28]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),2,6,9,12,15,14,19,18,17,22,24,27;
                      !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (ALL:(form->bool)->(form)list->bool)
                          (\(c:form).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (s:(form->bool)->bool)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                          (asm:(form)list)
                          ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                              (herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                              (s:(form->bool)->bool))) /\
                              (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                              (Fn:num->(term)list->term) /\
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                              (s:(form->bool)->bool)
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (c:form) [29]
                      proof
                        let H be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                        (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                        (s:(form->bool)->bool)
                        ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (Fn:num->(term)list->term)
                        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (herbase:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool)))
                        ==> (ALL:(form->bool)->(form)list->bool)
                            (\(c:form).
                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))) /\
                                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (Fn:num->(term)list->term) /\
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                 (s:(form->bool)->bool)
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (c:form))
                            (asm:(form)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [30]
                        proof
                          assume (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                 (s:(form->bool)->bool) [31];
                          assume (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (Fn:num->(term)list->term) [32];
                          assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))) [33];
                          (!(v:num->term) (p:form).
                               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term) /\
                               (?(x:form->bool).
                                    (p:form) =
                                    (interp:(form->bool)->form)
                                    (x:form->bool) /\
                                    (x:form->bool) IN
                                    (s:(form->bool)->bool))
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (p:form))
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              ((interp:(form->bool)->form)
                              (cl:form->bool)) [34]
                          proof
                            assume !(v:num->term) (p:form).
                                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                       (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term) /\
                                       (?(x:form->bool).
                                            (p:form) =
                                            (interp:(form->bool)->form)
                                            (x:form->bool) /\
                                            (x:form->bool) IN
                                            (s:(form->bool)->bool))
                                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                           (v:num->term)
                                           (p:form) [35];
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool)))
                            (v:num->term)
                            ==> (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term) [36]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valuation; Dom_DEF; minmodel]),2,6,9,12,15,14,19,18,17,24,33,32,35;
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term) [37]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation (minmodel (IMAGE interp s)) v")),2,6,9,12,15,14,19,18,17,22,24,33,32,35,36;
                            ?(x:form->bool).
                                (interp:(form->bool)->form)
                                (cl:form->bool) =
                                (interp:(form->bool)->form)
                                (x:form->bool) /\
                                (x:form->bool) IN
                                (s:(form->bool)->bool) [38]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,35;
                            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                            (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term) /\
                            (?(x:form->bool).
                                 (interp:(form->bool)->form)
                                 (cl:form->bool) =
                                 (interp:(form->bool)->form)
                                 (x:form->bool) /\
                                 (x:form->bool) IN
                                 (s:(form->bool)->bool)) [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,35,37,38;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,35,39;
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((interp:(form->bool)->form) (cl:form->bool)) [40]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [satisfies; IN_IMAGE])),2,6,9,12,15,14,19,18,17,22,24,33,32,31,34;
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((ITLIST:(form->form->form)->(form)list->form->form)
                           ((-->):form->form->form)
                           (asm:(form)list)
                          (c:form)) [41]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),2,6,9,12,15,14,19,18,17,22,24,33,32,31,40;
                          (?(p:form).
                               (MEM:form->(form)list->bool) (p:form)
                               (asm:(form)list) /\
                               ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                (p:form)) \/
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          (c:form)
                          ==> (!(x:form).
                                   (MEM:form->(form)list->bool)
                                   (x:form)
                                   (asm:(form)list)
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term)
                                       (x:form))
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (c:form) [42]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,31;
                          (?(p:form).
                               (MEM:form->(form)list->bool) (p:form)
                               (asm:(form)list) /\
                               ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                (p:form)) \/
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          (c:form)
                          ==> (ALL:(form->bool)->(form)list->bool)
                              (\(c:form).
                                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                              (asm:(form)list)
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (c:form) [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,6,9,12,15,14,19,18,17,22,24,33,32,31,42;
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((ITLIST:(form->form->form)->(form)list->form->form)
                           ((-->):form->form->form)
                           (asm:(form)list)
                          (c:form))
                          ==> (ALL:(form->bool)->(form)list->bool)
                              (\(c:form).
                                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                              (asm:(form)list)
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (c:form) [44]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,6,9,12,15,14,19,18,17,22,24,33,32,31,43;
                          (ALL:(form->bool)->(form)list->bool)
                          (\(c:form).
                               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               (c:form))
                          (asm:(form)list)
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (c:form) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds H (v:num->term) (ITLIST (-->) asm c)") MP_TAC),2,6,9,12,15,14,19,18,17,22,24,33,32,31,41,44;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,19,18,17,22,24,33,32,31,45;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),2,6,9,12,15,14,19,18,17,22,24,30;
                      (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (ALL:(form->bool)->(form)list->bool)
                           (\(c:form).
                                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (s:(form->bool)->bool))) /\
                                (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (Fn:num->(term)list->term) /\
                                (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                                (s:(form->bool)->bool)
                                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                    (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    (c:form))
                           (asm:(form)list))
                      ==> (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (s:(form->bool)->bool)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form)) [46]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),2,6,9,12,15,14,19,18,17,22,24,29;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(c:form).
                           !(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (s:(form->bool)->bool)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                      (asm:(form)list)
                      ==> (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                               (s:(form->bool)->bool)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form)) [47]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORALL_ALL]),2,6,9,12,15,14,19,18,17,22,24,46;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (\\c. !H. (Dom H = herbase (functions (IMAGE interp s))) /\\\n                 (Fun H = Fn) /\\\n                 H satisfies IMAGE interp s\n                 ==> holds H v c) asm")
  MP_TAC),2,6,9,12,15,14,19,18,17,22,24,28,47;
                    (ALL:(form->bool)->(form)list->bool)
                    ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                    (v:num->term))
                    (asm:(form)list)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (c:form) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MINMODEL_MINIMAL]),2,6,9,12,15,14,19,18,17,22,23;
                    (ALL:(form->bool)->(form)list->bool)
                    (\(p:form).
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         (p:form))
                    (asm:(form)list)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (c:form) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2,6,9,12,15,14,19,18,17,22,48;
                    (!(p:form).
                         (MEM:form->(form)list->bool) (p:form)
                         (asm:(form)list)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool)))
                             (v:num->term)
                             (p:form))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (c:form) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),2,6,9,12,15,14,19,18,17,22,49;
                    (!(p:form).
                         ~((MEM:form->(form)list->bool) (p:form)
                           (asm:(form)list) /\
                           ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool)))
                            (v:num->term)
                            (p:form)))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (c:form) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),2,6,9,12,15,14,19,18,17,22,50;
                    ~(?(p:form).
                          (MEM:form->(form)list->bool) (p:form)
                          (asm:(form)list) /\
                          ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           (p:form))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (c:form) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2,6,9,12,15,14,19,18,17,22,51;
                    (?(p:form).
                         (MEM:form->(form)list->bool) (p:form)
                         (asm:(form)list) /\
                         ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool)))
                          (v:num->term)
                          (p:form)) \/
                    (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    (c:form) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b")]),2,6,9,12,15,14,19,18,17,22,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,6,9,12,15,14,19,18,17,22,53;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,6,9,12,15,14,19,18,17,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,19,18,17,20;
              (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
              (asm:(form)list) /\
              (atom:form->bool) (c:form) /\
              (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                   (v:num->term).
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   ((interp:(form->bool)->form) (cl:form->bool)) =
                   (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   ((ITLIST:(form->form->form)->(form)list->form->form)
                    ((-->):form->form->form)
                    (asm:(form)list)
                   (c:form)))
              ==> (!(v:num->term).
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           ((interp:(form->bool)->form)
                           (cl:form->bool))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,6,9,12,15,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,9,12,15,14,54;
            (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
            (if (definite:(form->bool)->bool) (cl:form->bool)
             then (atom:form->bool)
                  ((conclusion:(form->bool)->form) (cl:form->bool))
             else (conclusion:(form->bool)->form) (cl:form->bool) =
                  (False:form)) /\
            (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                 (v:num->term).
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool))
                 ((conclusion:(form->bool)->form) (cl:form->bool))))
            ==> (!(v:num->term).
                     (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool))) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "asm = hypotheses cl"; parse_term "c = conclusion cl"]),2,6,9,12,13;
            !(v:num->term).
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((interp:(form->bool)->form) (cl:form->bool)) [56] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),2,6,9,12,55;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,6,9,12,56;
          !(v:num->term).
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  ((interp:(form->bool)->form) (cl:form->bool)) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") ASSUME_TAC),2,6,9,10,11;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,6,9,57;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "definite cl") ASSUME_TAC),2,6,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),2,5;
    (?(x:form->bool).
         (p:form) = (interp:(form->bool)->form) (x:form->bool) /\
         (x:form->bool) IN (s:(form->bool)->bool))
    ==> (!(v:num->term).
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form)) [58]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "cl:form->bool") MP_TAC)),2,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_IMAGE]),2,58;
  !(p:form) (v:num->term).
      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
      ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
       (interp:(form->bool)->form)
      (s:(form->bool)->bool)))
      (v:num->term) /\
      (p:form) IN
      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
      (s:(form->bool)->bool)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          (p:form) [59]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM]),2,3;
  !(v:num->term) (p:form).
      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
      ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
       (interp:(form->bool)->form)
      (s:(form->bool)->bool)))
      (v:num->term) /\
      (p:form) IN
      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
      (s:(form->bool)->bool)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          (p:form) [60]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2,59;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [satisfies]),2,60;
|miz}));;

let CONCLUSION_DEFINITE = Miz3_inline.prove
 (`!cl p. definite cl /\ p IN cl /\ positive p
          ==> (conclusion cl = p)`,
  ("@binding:Logic/prolog.ml:361:4:CONCLUSION_DEFINITE:0", {miz|!(cl:form->bool) (p:form).
    (definite:(form->bool)->bool) (cl:form->bool) /\
    (p:form) IN (cl:form->bool) /\
    (positive:form->bool) (p:form)
    ==> (conclusion:(form->bool)->form) (cl:form->bool) = (p:form) [1]
proof
  !(cl:form->bool) (p:form).
      (positive:form->bool) (p:form)
      ==> (p:form) IN (cl:form->bool)
      ==> (definite:(form->bool)->bool) (cl:form->bool)
      ==> (conclusion:(form->bool)->form) (cl:form->bool) = (p:form) [2]
  proof
    let cl be form->bool;
    let p be form;
    assume (positive:form->bool) (p:form) [3];
    assume (p:form) IN (cl:form->bool) [4];
    assume (definite:(form->bool)->bool) (cl:form->bool) [5];
    !(q:form).
        (\(p:form).
             (p:form) IN (cl:form->bool) /\
             (positive:form->bool) (p:form))
        (q:form) =
        (q:form) =
        (p:form) [6]
    proof
      let q be form;
      (positive:form->bool) (q:form)
      ==> (q:form) IN (cl:form->bool)
      ==> (q:form) = (p:form) [7]
      proof
        assume (positive:form->bool) (q:form) [8];
        assume (q:form) IN (cl:form->bool) [9];
        (clause:(form->bool)->bool) (cl:form->bool)
        ==> (CARD:(form->bool)->num)
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} =
            1
        ==> (q:form) = (p:form) [10]
        proof
          assume (clause:(form->bool)->bool) (cl:form->bool) [11];
          ~((q:form) = (p:form))
          ==> ~((CARD:(form->bool)->num)
                {(p:form) | (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)} =
                1) [12]
          proof
            assume ~((q:form) = (p:form)) [13];
            2 <= (CARD:(form->bool)->num) {(p:form), (q:form)} [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; IN_SING; NOT_IN_EMPTY; ARITH]),4,3,9,8,11,13;
            !(x:form).
                (x:form) = (p:form) \/ (x:form) = (q:form)
                ==> (x:form) IN (cl:form->bool) /\
                    (positive:form->bool) (x:form) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,8,11,13;
            {(p:form), (q:form)} SUBSET
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),4,3,9,8,11,13,15;
            (FINITE:(form->bool)->bool) (cl:form->bool) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [clause]),4,3,9,8,11,13;
            (FINITE:(form->bool)->bool) (cl:form->bool) /\
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} SUBSET
            (cl:form->bool) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM]),4,3,9,8,11,13,17;
            ?(t:form->bool).
                (FINITE:(form->bool)->bool) (t:form->bool) /\
                {(p:form) | (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)} SUBSET
                (t:form->bool) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "cl:form->bool")),4,3,9,8,11,13,18;
            (FINITE:(form->bool)->bool)
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,3,9,8,11,13,19;
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(form->bool)->(form->bool)->bool)
                ((((INSERT) :form->(form->bool)->form->bool) (p :form))
                 ((((INSERT) :form->(form->bool)->form->bool)
                   (q :form)) (EMPTY :form->bool))))
               ((GSPEC :(form->bool)->form->bool)
                (\(v :form).
                 (((?) :(form->bool)->bool)
                  (\(p :form).
                   ((((SETSPEC :form->bool->form->bool) (v :form))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :form->(form->bool)->bool) (p :form))
                        (cl :form->bool)))
                      ((positive :form->bool) (p :form)))) (p :form))))))))
             ((FINITE :(form->bool)->bool)
              ((GSPEC :(form->bool)->form->bool)
               (\(v :form).
                (((?) :(form->bool)->bool)
                 (\(p :form).
                  ((((SETSPEC :form->bool->form->bool) (v :form))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :form->(form->bool)->bool) (p :form))
                       (cl :form->bool)))
                     ((positive :form->bool) (p :form)))) (p :form)))))))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,8,11,13,16,20;
            (CARD:(form->bool)->num) {(p:form), (q:form)} <=
            (CARD:(form->bool)->num)
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),4,3,9,8,11,13,21;
            2 <= (CARD:(form->bool)->num) {(p:form), (q:form)} /\
            (CARD:(form->bool)->num) {(p:form), (q:form)} <=
            (CARD:(form->bool)->num)
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,8,11,13,14,22;
            ?(n:num).
                2 <= (n:num) /\
                (n:num) <=
                (CARD:(form->bool)->num)
                {(p:form) | (p:form) IN (cl:form->bool) /\
                            (positive:form->bool) (p:form)} [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD {p, (q:form)}")),4,3,9,8,11,13,23;
            2 <=
            (CARD:(form->bool)->num)
            {(p:form) | (p:form) IN (cl:form->bool) /\
                        (positive:form->bool) (p:form)} [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),4,3,9,8,11,13,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 <= a ==> ~(a = 1)"))),4,3,9,8,11,13,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> ~b ==> ~a")]),4,3,9,8,11,12;
        (clause:(form->bool)->bool) (cl:form->bool) /\
        (CARD:(form->bool)->num)
        {(p:form) | (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)} =
        1
        ==> (q:form) = (p:form) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,3,9,8,10;
        (definite:(form->bool)->bool) (cl:form->bool)
        ==> (q:form) = (p:form) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [definite]),4,3,9,8,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "definite cl")),5,4,3,9,8,27;
      (q:form) IN (cl:form->bool) /\ (positive:form->bool) (q:form)
      ==> (q:form) = (p:form) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,3,7;
      (q:form) = (p:form)
      ==> (q:form) IN (cl:form->bool) /\ (positive:form->bool) (q:form) [29]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),5,4,3;
      ((q:form) IN (cl:form->bool) /\ (positive:form->bool) (q:form)) =
      (q:form) =
      (p:form) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,28,29;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),5,4,3,30;
    !(y:form).
        (\(p:form).
             (p:form) IN (cl:form->bool) /\
             (positive:form->bool) (p:form))
        (y:form) =
        (y:form) =
        (p:form) [31]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "q:form"))),5,4,3,6;
    (@(p:form).
         (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form)) =
    (p:form) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SELECT_UNIQUE),5,4,3,31;
    (SND:(form)list#form->form)
    ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
     ((list_of_set:(form->bool)->(form)list)
     ((cl:form->bool) DELETE
      (@(p:form).
           (p:form) IN (cl:form->bool) /\
           (positive:form->bool) (p:form)))),
     (@(p:form).
          (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form))) =
    (p:form) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SND]),5,4,3,32;
    (SND:(form)list#form->form)
    (let (p:form) =
         (@(p:form).
              (p:form) IN (cl:form->bool) /\
              (positive:form->bool) (p:form)) in
     (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
     ((list_of_set:(form->bool)->(form)list)
     ((cl:form->bool) DELETE (p:form))),
     (p:form)) =
    (p:form) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),5,4,3,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [conclusion; breakhorn]),5,4,3,34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let CONCLUSION_DEFINITE_ALT = Miz3_inline.prove
 (`!cl p. clause cl /\ p IN cl /\ positive p /\
          (!q. q IN cl /\ ~(q = p) ==> negative q)
          ==> (conclusion cl = p)`,
  ("@binding:Logic/prolog.ml:382:4:CONCLUSION_DEFINITE_ALT:0", {miz|!(cl:form->bool) (p:form).
    (clause:(form->bool)->bool) (cl:form->bool) /\
    (p:form) IN (cl:form->bool) /\
    (positive:form->bool) (p:form) /\
    (!(q:form).
         (q:form) IN (cl:form->bool) /\ ~((q:form) = (p:form))
         ==> (negative:form->bool) (q:form))
    ==> (conclusion:(form->bool)->form) (cl:form->bool) = (p:form) [1]
proof
  !(cl:form->bool) (p:form).
      (!(q:form).
           (q:form) IN (cl:form->bool) /\ ~((q:form) = (p:form))
           ==> (negative:form->bool) (q:form))
      ==> (positive:form->bool) (p:form)
      ==> (p:form) IN (cl:form->bool)
      ==> (clause:(form->bool)->bool) (cl:form->bool)
      ==> (conclusion:(form->bool)->form) (cl:form->bool) = (p:form) [2]
  proof
    let cl be form->bool;
    let p be form;
    assume !(q:form).
               (q:form) IN (cl:form->bool) /\ ~((q:form) = (p:form))
               ==> (negative:form->bool) (q:form) [3];
    assume (positive:form->bool) (p:form) [4];
    assume (p:form) IN (cl:form->bool) [5];
    assume (clause:(form->bool)->bool) (cl:form->bool) [6];
    !(x:form).
        ((x:form) IN (cl:form->bool) /\ (positive:form->bool) (x:form)) =
        (x:form) =
        (p:form) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [positive]),6,5,4,3;
    {(p:form) | (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)} =
    {(p:form)} [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_SING]),6,5,4,3,7;
    (CARD:(form->bool)->num) {(p:form)} = 1 [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SIMP_TAC [CARD_CLAUSES; NOT_IN_EMPTY; FINITE_RULES; ARITH]),6,5,4,3;
    (CARD:(form->bool)->num)
    {(p:form) | (p:form) IN (cl:form->bool) /\
                (positive:form->bool) (p:form)} =
    1 [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "{p | p IN cl /\\ positive p} = {p}") SUBST1_TAC),6,5,4,3,8,9;
    (definite:(form->bool)->bool) (cl:form->bool) /\
    (p:form) IN (cl:form->bool) /\
    (positive:form->bool) (p:form) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [definite]),6,5,4,3,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONCLUSION_DEFINITE),6,5,4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let HYPOTHESES_CONCLUSION = Miz3_inline.prove
 (`!cl. definite cl
        ==> (set_of_list(hypotheses cl) =
             IMAGE (~~) (cl DELETE (conclusion cl)))`,
  ("@binding:Logic/prolog.ml:393:4:HYPOTHESES_CONCLUSION:0", {miz|!(cl:form->bool).
    (definite:(form->bool)->bool) (cl:form->bool)
    ==> (set_of_list:(form)list->form->bool)
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) =
        (IMAGE:(form->form)->(form->bool)->form->bool) (~~ :form->form)
        ((cl:form->bool) DELETE
         (conclusion:(form->bool)->form) (cl:form->bool)) [1]
proof
  let cl be form->bool;
  assume (definite:(form->bool)->bool) (cl:form->bool) [2];
  ((FINITE:(form->bool)->bool) (cl:form->bool) /\
   (!(p:form).
        (p:form) IN (cl:form->bool) ==> (literal:form->bool) (p:form))) /\
  (CARD:(form->bool)->num)
  {(p:form) | (p:form) IN (cl:form->bool) /\
              (positive:form->bool) (p:form)} =
  1
  ==> (!(x:form).
           (?(x':form).
                (MEM:form->(form)list->bool) (x':form)
                ((list_of_set:(form->bool)->(form)list)
                ((cl:form->bool) DELETE
                 (@(p:form).
                      (p:form) IN (cl:form->bool) /\
                      (positive:form->bool) (p:form)))) /\
                (x:form) = (~~ :form->form) (x':form)) =
           (?(x':form).
                (x:form) = (~~ :form->form) (x':form) /\
                (x':form) IN (cl:form->bool) /\
                ~((x':form) =
                  (@(p:form).
                       (p:form) IN (cl:form->bool) /\
                       (positive:form->bool) (p:form))))) [3]
  proof
    assume ((FINITE:(form->bool)->bool) (cl:form->bool) /\
            (!(p:form).
                 (p:form) IN (cl:form->bool)
                 ==> (literal:form->bool) (p:form))) /\
           (CARD:(form->bool)->num)
           {(p:form) | (p:form) IN (cl:form->bool) /\
                       (positive:form->bool) (p:form)} =
           1 [4];
    !(x:form).
        (?(x':form).
             ((x':form) IN (cl:form->bool) /\
              ~((x':form) =
                (@(p:form).
                     (p:form) IN (cl:form->bool) /\
                     (positive:form->bool) (p:form)))) /\
             (x:form) = (~~ :form->form) (x':form)) =
        (?(x':form).
             (x:form) = (~~ :form->form) (x':form) /\
             (x':form) IN (cl:form->bool) /\
             ~((x':form) =
               (@(p:form).
                    (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)))) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [CONJ_ACI]),4;
    !(x:form).
        (?(x':form).
             (x':form) IN
             (cl:form->bool) DELETE
             (@(p:form).
                  (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)) /\
             (x:form) = (~~ :form->form) (x':form)) =
        (?(x':form).
             (x:form) = (~~ :form->form) (x':form) /\
             (x':form) IN (cl:form->bool) /\
             ~((x':form) =
               (@(p:form).
                    (p:form) IN (cl:form->bool) /\
                    (positive:form->bool) (p:form)))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_DELETE]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [MEM_LIST_OF_SET; FINITE_DELETE]),4,6;
  !(x:form).
      (?(x':form).
           (MEM:form->(form)list->bool) (x':form)
           ((list_of_set:(form->bool)->(form)list)
           ((cl:form->bool) DELETE
            (@(p:form).
                 (p:form) IN (cl:form->bool) /\
                 (positive:form->bool) (p:form)))) /\
           (x:form) = (~~ :form->form) (x':form)) =
      (?(x':form).
           (x:form) = (~~ :form->form) (x':form) /\
           (x':form) IN (cl:form->bool) /\
           ~((x':form) =
             (@(p:form).
                  (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [definite; clause])),2,3;
  !(x:form).
      (MEM:form->(form)list->bool) (x:form)
      ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
      ((list_of_set:(form->bool)->(form)list)
      ((cl:form->bool) DELETE
       (@(p:form).
            (p:form) IN (cl:form->bool) /\
            (positive:form->bool) (p:form))))) =
      (?(x':form).
           (x:form) = (~~ :form->form) (x':form) /\
           (x':form) IN (cl:form->bool) /\
           ~((x':form) =
             (@(p:form).
                  (p:form) IN (cl:form->bool) /\
                  (positive:form->bool) (p:form)))) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM_MAP]),2,7;
  (set_of_list:(form)list->form->bool)
  ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
  ((list_of_set:(form->bool)->(form)list)
  ((cl:form->bool) DELETE
   (@(p:form).
        (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form))))) =
  (IMAGE:(form->form)->(form->bool)->form->bool) (~~ :form->form)
  ((cl:form->bool) DELETE
   (@(p:form).
        (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form))) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_IMAGE; EXTENSION; IN_SET_OF_LIST; IN_DELETE]),2,8;
  (set_of_list:(form)list->form->bool)
  ((FST:(form)list#form->(form)list)
  ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
   ((list_of_set:(form->bool)->(form)list)
   ((cl:form->bool) DELETE
    (@(p:form).
         (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form)))),
   (@(p:form).
        (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form)))) =
  (IMAGE:(form->form)->(form->bool)->form->bool) (~~ :form->form)
  ((cl:form->bool) DELETE
   (SND:(form)list#form->form)
   ((MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
    ((list_of_set:(form->bool)->(form)list)
    ((cl:form->bool) DELETE
     (@(p:form).
          (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form)))),
    (@(p:form).
         (p:form) IN (cl:form->bool) /\ (positive:form->bool) (p:form)))) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FST; SND]),2,9;
  (set_of_list:(form)list->form->bool)
  ((FST:(form)list#form->(form)list)
  (let (p:form) =
       (@(p:form).
            (p:form) IN (cl:form->bool) /\
            (positive:form->bool) (p:form)) in
   (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
   ((list_of_set:(form->bool)->(form)list)
   ((cl:form->bool) DELETE (p:form))),
   (p:form))) =
  (IMAGE:(form->form)->(form->bool)->form->bool) (~~ :form->form)
  ((cl:form->bool) DELETE
   (SND:(form)list#form->form)
   (let (p:form) =
        (@(p:form).
             (p:form) IN (cl:form->bool) /\
             (positive:form->bool) (p:form)) in
    (MAP:(form->form)->(form)list->(form)list) (~~ :form->form)
    ((list_of_set:(form->bool)->(form)list)
    ((cl:form->bool) DELETE (p:form))),
    (p:form))) [11]
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),2,10;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [hypotheses; breakhorn; conclusion]),2,11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Backchaining.                                                             *)
(* ------------------------------------------------------------------------- *)

let gbackchain_RULES,gbackchain_INDUCT,gbackchain_CASES =
   new_inductive_definition
    `!cl i ns. cl IN s /\
               (!x. i(x) IN herbase(functions(IMAGE interp s))) /\
               ALL2 (gbackchain s) ns (MAP (formsubst i) (hypotheses cl))
               ==> gbackchain s (ITLIST (+) ns 1)
                                (formsubst i (conclusion cl))`;;

let ALL2_TRIV = Miz3_inline.prove
 (`!l1 l2. ALL2 (\n. P) l1 l2 <=> (LENGTH l1 = LENGTH l2) /\ ALL P l2`,
  ("@binding:Logic/prolog.ml:417:4:ALL2_TRIV:0", {miz|parameter P be ?242659->bool;
!(l1:(?242661)list) (l2:(?242659)list).
    (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
    (\(n:?242661). (P:?242659->bool))
    (l1:(?242661)list)
    (l2:(?242659)list) =
    ((LENGTH:(?242661)list->num) (l1:(?242661)list) =
     (LENGTH:(?242659)list->num) (l2:(?242659)list) /\
     (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
     (l2:(?242659)list)) [1]
proof
  (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
  (\(n:?242661). (P:?242659->bool))
  []
  [] =
  ((LENGTH:(?242661)list->num) [] = (LENGTH:(?242659)list->num) [] /\
   (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool) []) [2]
    by ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ];
  !(h:?242659) (t:(?242659)list).
      (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
      (\(n:?242661). (P:?242659->bool))
      []
      (t:(?242659)list) =
      ((LENGTH:(?242661)list->num) [] =
       (LENGTH:(?242659)list->num) (t:(?242659)list) /\
       (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
       (t:(?242659)list))
      ==> (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
          (\(n:?242661). (P:?242659->bool))
          []
          ((CONS:?242659->(?242659)list->(?242659)list) (h:?242659)
          (t:(?242659)list)) =
          ((LENGTH:(?242661)list->num) [] =
           (LENGTH:(?242659)list->num)
           ((CONS:?242659->(?242659)list->(?242659)list) (h:?242659)
           (t:(?242659)list)) /\
           (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
           ((CONS:?242659->(?242659)list->(?242659)list) (h:?242659)
           (t:(?242659)list))) [3]
  proof
    let h be ?242659;
    let t be (?242659)list;
    assume (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
           (\(n:?242661). (P:?242659->bool))
           []
           (t:(?242659)list) =
           ((LENGTH:(?242661)list->num) [] =
            (LENGTH:(?242659)list->num) (t:(?242659)list) /\
            (ALL:(?242659->bool)->(?242659)list->bool)
            (P:?242659->bool)
            (t:(?242659)list)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),4;
  !(l2:(?242659)list).
      (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
      (\(n:?242661). (P:?242659->bool))
      []
      (l2:(?242659)list) =
      ((LENGTH:(?242661)list->num) [] =
       (LENGTH:(?242659)list->num) (l2:(?242659)list) /\
       (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
       (l2:(?242659)list)) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !(h:?242661) (t:(?242661)list).
      (!(l2:(?242659)list).
           (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
           (\(n:?242661). (P:?242659->bool))
           (t:(?242661)list)
           (l2:(?242659)list) =
           ((LENGTH:(?242661)list->num) (t:(?242661)list) =
            (LENGTH:(?242659)list->num) (l2:(?242659)list) /\
            (ALL:(?242659->bool)->(?242659)list->bool)
            (P:?242659->bool)
            (l2:(?242659)list)))
      ==> (!(l2:(?242659)list).
               (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
               (\(n:?242661). (P:?242659->bool))
               ((CONS:?242661->(?242661)list->(?242661)list)
                (h:?242661)
               (t:(?242661)list))
               (l2:(?242659)list) =
               ((LENGTH:(?242661)list->num)
                ((CONS:?242661->(?242661)list->(?242661)list)
                 (h:?242661)
                (t:(?242661)list)) =
                (LENGTH:(?242659)list->num) (l2:(?242659)list) /\
                (ALL:(?242659->bool)->(?242659)list->bool)
                (P:?242659->bool)
                (l2:(?242659)list))) [6]
  proof
    let h be ?242661;
    let t be (?242661)list;
    assume !(l2:(?242659)list).
               (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
               (\(n:?242661). (P:?242659->bool))
               (t:(?242661)list)
               (l2:(?242659)list) =
               ((LENGTH:(?242661)list->num) (t:(?242661)list) =
                (LENGTH:(?242659)list->num) (l2:(?242659)list) /\
                (ALL:(?242659->bool)->(?242659)list->bool)
                (P:?242659->bool)
                (l2:(?242659)list)) [7];
    (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
    (\(n:?242661). (P:?242659->bool))
    ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
    (t:(?242661)list))
    [] =
    ((LENGTH:(?242661)list->num)
     ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
     (t:(?242661)list)) =
     (LENGTH:(?242659)list->num) [] /\
     (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool) []) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),7;
    !(h':?242659) (t':(?242659)list).
        (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
        (\(n:?242661). (P:?242659->bool))
        ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
        (t:(?242661)list))
        (t':(?242659)list) =
        ((LENGTH:(?242661)list->num)
         ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
         (t:(?242661)list)) =
         (LENGTH:(?242659)list->num) (t':(?242659)list) /\
         (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
         (t':(?242659)list))
        ==> (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
            (\(n:?242661). (P:?242659->bool))
            ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
            (t:(?242661)list))
            ((CONS:?242659->(?242659)list->(?242659)list) (h':?242659)
            (t':(?242659)list)) =
            ((LENGTH:(?242661)list->num)
             ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
             (t:(?242661)list)) =
             (LENGTH:(?242659)list->num)
             ((CONS:?242659->(?242659)list->(?242659)list) (h':?242659)
             (t':(?242659)list)) /\
             (ALL:(?242659->bool)->(?242659)list->bool)
             (P:?242659->bool)
             ((CONS:?242659->(?242659)list->(?242659)list) (h':?242659)
             (t':(?242659)list))) [9]
    proof
      let h' be ?242659;
      let t' be (?242659)list;
      assume (ALL2:(?242661->?242659->bool)->(?242661)list->(?242659)list->bool)
             (\(n:?242661). (P:?242659->bool))
             ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
             (t:(?242661)list))
             (t':(?242659)list) =
             ((LENGTH:(?242661)list->num)
              ((CONS:?242661->(?242661)list->(?242661)list) (h:?242661)
              (t:(?242661)list)) =
              (LENGTH:(?242659)list->num) (t':(?242659)list) /\
              (ALL:(?242659->bool)->(?242659)list->bool)
              (P:?242659->bool)
              (t':(?242659)list)) [10];
      ((P:?242659->bool) (h':?242659) /\
       (LENGTH:(?242661)list->num) (t:(?242661)list) =
       (LENGTH:(?242659)list->num) (t':(?242659)list) /\
       (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
       (t':(?242659)list)) =
      ((LENGTH:(?242661)list->num) (t:(?242661)list) =
       (LENGTH:(?242659)list->num) (t':(?242659)list) /\
       (P:?242659->bool) (h':?242659) /\
       (ALL:(?242659->bool)->(?242659)list->bool) (P:?242659->bool)
       (t':(?242659)list)) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [CONJ_ACI]),7,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ALL2; ALL; LENGTH; NOT_SUC; SUC_INJ]),7,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),7,8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),5,6;
|miz}));;

let GBACKCHAIN_SOUND = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\ valuation (minmodel (IMAGE interp s)) v
   ==> !n p. gbackchain s n p ==> holds (minmodel(IMAGE interp s)) v p`,
  ("@binding:Logic/prolog.ml:423:4:GBACKCHAIN_SOUND:0", {miz|parameter s be (form->bool)->bool;
parameter v be num->term;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
(valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
 (interp:(form->bool)->form)
(s:(form->bool)->bool)))
(v:num->term)
==> (!(n:num) (p:form).
         (gbackchain:((form->bool)->bool)->num->form->bool)
         (s:(form->bool)->bool)
         (n:num)
         (p:form)
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form)) [1]
proof
  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
   (interp:(form->bool)->form)
  (s:(form->bool)->bool)))
  (v:num->term)
  ==> (!(cl:form->bool).
           (cl:form->bool) IN (s:(form->bool)->bool)
           ==> (definite:(form->bool)->bool) (cl:form->bool))
  ==> (!(n:num) (p:form).
           (gbackchain:((form->bool)->bool)->num->form->bool)
           (s:(form->bool)->bool)
           (n:num)
           (p:form)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               (p:form)) [2]
  proof
    assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term) [3];
    assume !(cl:form->bool).
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (definite:(form->bool)->bool) (cl:form->bool) [4];
    !(ns:(num)list) (i:num->term) (cl:form->bool).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (LENGTH:(num)list->num) (ns:(num)list) =
        (LENGTH:(form)list->num)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form))
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [5]
    proof
      let ns be (num)list;
      let i be num->term;
      let cl be form->bool;
      (ALL:(form->bool)->(form)list->bool)
      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
       (s:(form->bool)->bool)))
      (v:num->term))
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (LENGTH:(num)list->num) (ns:(num)list) =
          (LENGTH:(form)list->num)
          ((MAP:(form->form)->(form)list->(form)list)
           ((formsubst:(num->term)->form->form) (i:num->term))
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (!(x:num).
               (i:num->term) (x:num) IN
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))))
      ==> (cl:form->bool) IN (s:(form->bool)->bool)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool))) [6]
      proof
        assume (ALL:(form->bool)->(form)list->bool)
               ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
               (v:num->term))
               ((MAP:(form->form)->(form)list->(form)list)
                ((formsubst:(num->term)->form->form) (i:num->term))
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) [7];
        assume (LENGTH:(num)list->num) (ns:(num)list) =
               (LENGTH:(form)list->num)
               ((MAP:(form->form)->(form)list->(form)list)
                ((formsubst:(num->term)->form->form) (i:num->term))
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) [8];
        assume !(x:num).
                   (i:num->term) (x:num) IN
                   (herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))) [9];
        assume (cl:form->bool) IN (s:(form->bool)->bool) [10];
        !(x:num).
            (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((i:num->term) (x:num)) IN
            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))) [11]
        proof
          let x be num;
          (i:num->term) (x:num) IN
          (herbase:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,10,9,8,7;
          !(t:term).
              (t:term) IN
              (herbase:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  (t:term) IN
                  (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) [13]
          proof
            let t be term;
            (t:term) IN
            (herbase:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                (t:term) IN
                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) [14]
            proof
              assume (t:term) IN
                     (herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))) [15];
              !(any:num#num->bool).
                  (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                  ((functions_term:term->num#num->bool) (t:term),
                   (any:num#num->bool))
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) /\
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) [16]
              proof
                let any be num#num->bool;
                (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)),
                 (predicates:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [herbrand; minmodel; Dom_DEF; Fun_DEF]),4,3,10,9,8,7,15;
                (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)),
                 (predicates:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HERBRAND_INTERPRETATION),4,3,10,9,8,7,15,17;
                (functions_term:term->num#num->bool) (t:term) SUBSET
                (functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)) [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [HERBASE_FUNCTIONS]),4,3,10,9,8,7,15;
                (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)),
                 (predicates:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                    ((functions_term:term->num#num->bool) (t:term),
                     (any:num#num->bool))
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),4,3,10,9,8,7,15,19;
                (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                ((functions_term:term->num#num->bool) (t:term),
                 (any:num#num->bool))
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (functions(IMAGE interp s),predicates(IMAGE interp s))\n                   (minmodel (IMAGE interp s))")
  MP_TAC),4,3,10,9,8,7,15,18,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,8,7,15,21;
              ?(any:num#num->bool).
                  (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                  ((functions_term:term->num#num->bool) (t:term),
                   (any:num#num->bool))
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) /\
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) EXISTS_TAC fst) dest_exists) snd)),4,3,10,9,8,7,15,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),4,3,10,9,8,7,15,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,10,9,8,7,14;
          (i:num->term) (x:num) IN
          (herbase:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((i:num->term) (x:num)) IN
              (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(i:num->term) x"), (parse_term "t:term"))),4,3,10,9,8,7,13;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i(x:num) IN herbase (functions (IMAGE interp s))")
  MP_TAC),4,3,10,9,8,7,12,23;
        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
         (s:(form->bool)->bool)))
         (v:num->term) o
         (i:num->term)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; o_THM]),4,3,10,9,8,7,11;
        (interp:(form->bool)->form) (cl:form->bool) IN
        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
        (s:(form->bool)->bool) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_IMAGE]),4,3,10,9,8,7;
        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
         (s:(form->bool)->bool)))
         (v:num->term) o
         (i:num->term)) /\
        (interp:(form->bool)->form) (cl:form->bool) IN
        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
        (s:(form->bool)->bool) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,10,9,8,7,24,25;
        (horn:(form->bool)->bool) (cl:form->bool) [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),4,3,10,9,8,7;
        (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
             (v:num->term).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
             ((conclusion:(form->bool)->form) (cl:form->bool))))
        ==> (if (definite:(form->bool)->bool) (cl:form->bool)
             then (atom:form->bool)
                  ((conclusion:(form->bool)->form) (cl:form->bool))
             else (conclusion:(form->bool)->form) (cl:form->bool) =
                  (False:form))
        ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term) o
             (i:num->term))
            ((interp:(form->bool)->form) (cl:form->bool))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [28]
        proof
          assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                     (v:num->term).
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((interp:(form->bool)->form) (cl:form->bool)) =
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((-->):form->form->form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                     ((conclusion:(form->bool)->form) (cl:form->bool))) [29];
          assume if (definite:(form->bool)->bool) (cl:form->bool)
                  then (atom:form->bool)
                      ((conclusion:(form->bool)->form) (cl:form->bool))
                  else (conclusion:(form->bool)->form) (cl:form->bool) =
                      (False:form) [30];
          assume (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                 ((hypotheses:(form->bool)->(form)list)
                 (cl:form->bool)) [31];
          (!(x:form).
               (MEM:form->(form)list->bool) (x:form)
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((formsubst:(num->term)->form->form) (i:num->term)
                   (x:form)))
          ==> (?(p:form).
                   (MEM:form->(form)list->bool) (p:form)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool)) /\
                   ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))) \/
              (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [32]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,10,9,8,31,30,29;
          (!(x:form).
               (MEM:form->(form)list->bool) (x:form)
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
               ==> ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term) o
                    (formsubst:(num->term)->form->form) (i:num->term))
                   (x:form))
          ==> (?(p:form).
                   (MEM:form->(form)list->bool) (p:form)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool)) /\
                   ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))) \/
              (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),4,3,10,9,8,31,30,29,32;
          (ALL:(form->bool)->(form)list->bool)
          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term) o
           (formsubst:(num->term)->form->form) (i:num->term))
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
          ==> (?(p:form).
                   (MEM:form->(form)list->bool) (p:form)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool)) /\
                   ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))) \/
              (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),4,3,10,9,8,31,30,29,33;
          (ALL:(form->bool)->(form)list->bool)
          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
          (v:num->term))
          ((MAP:(form->form)->(form)list->(form)list)
           ((formsubst:(num->term)->form->form) (i:num->term))
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
          ==> (?(p:form).
                   (MEM:form->(form)list->bool) (p:form)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool)) /\
                   ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((formsubst:(num->term)->form->form) (i:num->term)
                    (p:form))) \/
              (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),4,3,10,9,8,31,30,29,34;
          (?(p:form).
               (MEM:form->(form)list->bool) (p:form)
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
               ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ((formsubst:(num->term)->form->form) (i:num->term)
                (p:form))) \/
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "ALL (holds (minmodel (IMAGE interp s)) v)\n                     (MAP (formsubst i) (hypotheses cl))")),4,3,10,9,8,7,31,30,29,35;
          (?(p:form).
               (MEM:form->(form)list->bool) (p:form)
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
               ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term) o
                 (i:num->term))
                (p:form)) \/
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term) o
           (i:num->term))
          ((conclusion:(form->bool)->form) (cl:form->bool))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM HOLDS_FORMSUBST]),4,3,10,9,8,7,31,30,29,36;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term) o
           (i:num->term))
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((-->):form->form->form)
           ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
          ((conclusion:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),4,3,10,9,8,7,31,30,29,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,8,7,31,30,29,38;
        (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
        (if (definite:(form->bool)->bool) (cl:form->bool)
         then (atom:form->bool)
              ((conclusion:(form->bool)->form) (cl:form->bool))
         else (conclusion:(form->bool)->form) (cl:form->bool) =
              (False:form)) /\
        (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
             (v:num->term).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ((interp:(form->bool)->form) (cl:form->bool)) =
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((-->):form->form->form)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
             ((conclusion:(form->bool)->form) (cl:form->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term) o
             (i:num->term))
            ((interp:(form->bool)->form) (cl:form->bool))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,10,9,8,7,28;
        (horn:(form->bool)->bool) (cl:form->bool)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term) o
             (i:num->term))
            ((interp:(form->bool)->form) (cl:form->bool))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [40] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),4,3,10,9,8,7,39;
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
         (s:(form->bool)->bool)))
         (v:num->term) o
         (i:num->term))
        ((interp:(form->bool)->form) (cl:form->bool))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [41]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),4,3,10,9,8,7,27,40;
        ((valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
         ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
         (s:(form->bool)->bool)))
         ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term) o
          (i:num->term)) /\
         (interp:(form->bool)->form) (cl:form->bool) IN
         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
         (s:(form->bool)->bool)
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term) o
              (i:num->term))
             ((interp:(form->bool)->form) (cl:form->bool)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,10,9,8,7,26,41;
        (!(p:form).
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term) o
              (i:num->term)) /\
             (p:form) IN
             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
             (s:(form->bool)->bool)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) o
                  (i:num->term))
                 (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "interp cl")))),4,3,10,9,8,7,42;
        (!(v:num->term) (p:form).
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term) /\
             (p:form) IN
             (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
             (s:(form->bool)->bool)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "termval (minmodel (IMAGE interp s)) (v:num->term) o (i:num->term)")))),4,3,10,9,8,7,43;
        (minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)) satisfies
        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
        (s:(form->bool)->bool)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),4,3,10,9,8,7,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP MINMODEL_MODEL))),4,3,10,9,8,7,45;
      (cl:form->bool) IN (s:(form->bool)->bool) /\
      (!(x:num).
           (i:num->term) (x:num) IN
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))) /\
      (LENGTH:(num)list->num) (ns:(num)list) =
      (LENGTH:(form)list->num)
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
      (ALL:(form->bool)->(form)list->bool)
      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
       (s:(form->bool)->bool)))
      (v:num->term))
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool))) [46]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
      (cl:form->bool) IN (s:(form->bool)->bool) /\
      (!(x:num).
           (i:num->term) (x:num) IN
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))) /\
      (LENGTH:(num)list->num) (ns:(num)list) =
      (LENGTH:(form)list->num)
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term)
           (p:form))
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool))) [47]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),4,3,46;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,3,47;
    !(cl:form->bool) (i:num->term) (ns:(num)list).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (LENGTH:(num)list->num) (ns:(num)list) =
        (LENGTH:(form)list->num)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form))
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [48] by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "cl:form->bool";
  parse_term "i:num->term";
  parse_term "ns:num list"]),4,3,5;
    !(cl:form->bool) (i:num->term) (ns:(num)list).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
        (\(n:num) (p:form).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form))
        (ns:(num)list)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL2_TRIV]),4,3,48;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC gbackchain_INDUCT),4,3,49;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let GBACKCHAIN_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\
   atom(p) /\ (FV p = {}) /\ (!v. holds (minmodel (IMAGE interp s)) v p)
   ==> ?n. gbackchain s n p`,
  ("@binding:Logic/prolog.ml:465:4:GBACKCHAIN_COMPLETE:0", {miz|parameter s be (form->bool)->bool;
parameter p be form;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
(atom:form->bool) (p:form) /\
(FV:form->num->bool) (p:form) = {} /\
(!(v:num->term).
     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
     ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
      (interp:(form->bool)->form)
     (s:(form->bool)->bool)))
     (v:num->term)
     (p:form))
==> (?(n:num).
         (gbackchain:((form->bool)->bool)->num->form->bool)
         (s:(form->bool)->bool)
         (n:num)
         (p:form)) [1]
proof
  (!(cl:form->bool).
       (cl:form->bool) IN (s:(form->bool)->bool)
       ==> (definite:(form->bool)->bool) (cl:form->bool))
  ==> (atom:form->bool) (p:form) /\
      (FV:form->num->bool) (p:form) = {} /\
      (!(v:num->term).
           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term)
           (p:form))
  ==> (?(n:num).
           (gbackchain:((form->bool)->bool)->num->form->bool)
           (s:(form->bool)->bool)
           (n:num)
           (p:form)) [2]
  proof
    assume !(cl:form->bool).
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (definite:(form->bool)->bool) (cl:form->bool) [3];
    (atom:form->bool) (p:form)
    ==> (FV:form->num->bool) (p:form) = {} /\
        (!(v:num->term).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form))
    ==> (?(n:num).
             (gbackchain:((form->bool)->bool)->num->form->bool)
             (s:(form->bool)->bool)
             (n:num)
             (p:form)) [4]
    proof
      assume (atom:form->bool) (p:form) [5];
      (FV:form->num->bool) (p:form) = {}
      ==> (!(v:num->term) (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
               (s:(form->bool)->bool)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   (p:form))
      ==> (?(n:num).
               (gbackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [6]
      proof
        assume (FV:form->num->bool) (p:form) = {} [7];
        !(v:num->term).
            (!(H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (herbase:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))) /\
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) /\
                 (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                 (s:(form->bool)->bool)
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form))
            ==> (?(n:num).
                     (gbackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     (p:form)) [8]
        proof
          let v be num->term;
          !(P:num).
              (?(l:(term)list).
                   (p:form) =
                   (Atom:num->(term)list->form) (P:num) (l:(term)list))
              ==> ((herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))) satisfies
                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                   (s:(form->bool)->bool)
                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool))),
                        (Fn:num->(term)list->term),
                        (\(p:num) (tms:(term)list).
                             ?(n:num).
                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (p:num)
                                 (tms:(term)list))))
                       (v:num->term)
                       (p:form))
              ==> (?(n:num).
                       (gbackchain:((form->bool)->bool)->num->form->bool)
                       (s:(form->bool)->bool)
                       (n:num)
                       (p:form)) [9]
          proof
            let P be num;
            !(tms:(term)list).
                (FV:form->num->bool)
                ((Atom:num->(term)list->form) (P:num) (tms:(term)list)) =
                {}
                ==> (atom:form->bool)
                    ((Atom:num->(term)list->form) (P:num)
                    (tms:(term)list))
                ==> ((herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))) satisfies
                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                     (s:(form->bool)->bool)
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))),
                          (Fn:num->(term)list->term),
                          (\(p:num) (tms:(term)list).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (p:num)
                                   (tms:(term)list))))
                         (v:num->term)
                         ((Atom:num->(term)list->form) (P:num)
                         (tms:(term)list)))
                ==> (?(n:num).
                         (gbackchain:((form->bool)->bool)->num->form->bool)
                         (s:(form->bool)->bool)
                         (n:num)
                         ((Atom:num->(term)list->form) (P:num)
                         (tms:(term)list))) [10]
            proof
              let tms be (term)list;
              assume (FV:form->num->bool)
                     ((Atom:num->(term)list->form) (P:num)
                     (tms:(term)list)) =
                     {} [11];
              assume (atom:form->bool)
                     ((Atom:num->(term)list->form) (P:num)
                     (tms:(term)list)) [12];
              !(n:num).
                  (gbackchain:((form->bool)->bool)->num->form->bool)
                  (s:(form->bool)->bool)
                  (n:num)
                  ((Atom:num->(term)list->form) (P:num)
                  ((MAP:(term->term)->(term)list->(term)list)
                   ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                   (v:num->term))
                  (tms:(term)list))) =
                  (gbackchain:((form->bool)->bool)->num->form->bool)
                  (s:(form->bool)->bool)
                  (n:num)
                  ((Atom:num->(term)list->form) (P:num)
                  (tms:(term)list)) [13]
              proof
                let n be num;
                (!(x:num) (x':term).
                     ~((x:num) IN (FVT:term->num->bool) (x':term) /\
                       (MEM:term->(term)list->bool) (x':term)
                       (tms:(term)list)))
                ==> (!(x:term).
                         (MEM:term->(term)list->bool) (x:term)
                         (tms:(term)list)
                         ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                             ((herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                              (s:(form->bool)->bool))),
                              (Fn:num->(term)list->term),
                              (\(p:num) (tms:(term)list).
                                   ?(n:num).
                                       (gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((Atom:num->(term)list->form)
                                        (p:num)
                                       (tms:(term)list))))
                             (v:num->term)
                             (x:term) =
                             (x:term)) [14]
                proof
                  assume !(x:num) (x':term).
                             ~((x:num) IN
                               (FVT:term->num->bool) (x':term) /\
                               (MEM:term->(term)list->bool) (x':term)
                               (tms:(term)list)) [15];
                  !(t:term).
                      (MEM:term->(term)list->bool) (t:term)
                      (tms:(term)list)
                      ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          (t:term) =
                          (t:term) [16]
                  proof
                    let t be term;
                    (MEM:term->(term)list->bool) (t:term)
                    (tms:(term)list)
                    ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                        ((herbase:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (gbackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        (t:term) =
                        (t:term) [17]
                    proof
                      assume (MEM:term->(term)list->bool) (t:term)
                             (tms:(term)list) [18];
                      !(x:num).
                          (x:num) IN (FVT:term->num->bool) (t:term)
                          ==> (v:num->term) (x:num) =
                              (V:num->term) (x:num) [19]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,12,15,18;
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      (t:term) =
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (V:num->term)
                      (t:term) [20]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_VALUATION),3,12,15,18,19;
                      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list)))) =
                      (Fn:num->(term)list->term) [21]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,12,15,18;
                      !(t:term).
                          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (V:num->term)
                          (t:term) =
                          (t:term) [22]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),3,12,15,18,21;
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (V:num->term)
                      (t:term) =
                      (t:term) [23]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,12,15,18,22;
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      (t:term) =
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (V:num->term)
                      (t:term) /\
                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (V:num->term)
                      (t:term) =
                      (t:term) [24]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),3,12,15,18,20,23;
                      ?(y:term).
                          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          (t:term) =
                          (y:term) /\
                          (y:term) = (t:term) [25]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "termval(herbase (functions (IMAGE interp s)),\n                        Fn,(\\p tms. ?n. gbackchain s n (Atom p tms))) V t")),3,12,15,18,24;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),3,12,15,18,25;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,12,15,17;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,12,15,16;
                (!(x:num).
                     ~(?(x':term).
                           ((\(s:num->bool). (x:num) IN (s:num->bool)) o
                            (FVT:term->num->bool))
                           (x':term) /\
                           (MEM:term->(term)list->bool) (x':term)
                           (tms:(term)list)))
                ==> (!(x:term).
                         (MEM:term->(term)list->bool) (x:term)
                         (tms:(term)list)
                         ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                             ((herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                              (s:(form->bool)->bool))),
                              (Fn:num->(term)list->term),
                              (\(p:num) (tms:(term)list).
                                   ?(n:num).
                                       (gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((Atom:num->(term)list->form)
                                        (p:num)
                                       (tms:(term)list))))
                             (v:num->term)
                             (x:term) =
                             (x:term)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [o_THM; NOT_EXISTS_THM]),3,12,14;
                (!(x:num).
                     ~(EX:(term->bool)->(term)list->bool)
                      ((\(s:num->bool). (x:num) IN (s:num->bool)) o
                       (FVT:term->num->bool))
                      (tms:(term)list))
                ==> (ALL:(term->bool)->(term)list->bool)
                    (\(x:term).
                         (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                         ((herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))),
                          (Fn:num->(term)list->term),
                          (\(p:num) (tms:(term)list).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (p:num)
                                   (tms:(term)list))))
                         (v:num->term)
                         (x:term) =
                         (x:term))
                    (tms:(term)list) [27]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; GSYM EX_MEM]),3,12,26;
                (!(x:num).
                     ~(EX:((num->bool)->bool)->(num->bool)list->bool)
                      (\(s:num->bool). (x:num) IN (s:num->bool))
                      ((MAP:(term->num->bool)->(term)list->(num->bool)list)
                       (FVT:term->num->bool)
                      (tms:(term)list)))
                ==> (ALL:(term->bool)->(term)list->bool)
                    (\(x:term).
                         (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                         ((herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))),
                          (Fn:num->(term)list->term),
                          (\(p:num) (tms:(term)list).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (p:num)
                                   (tms:(term)list))))
                         (v:num->term)
                         (x:term) =
                         (x:term))
                    (tms:(term)list) [28]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EX_MAP]),3,12,27;
                (FV:form->num->bool)
                ((Atom:num->(term)list->form) (P:num) (tms:(term)list)) =
                {}
                ==> (ALL:(term->bool)->(term)list->bool)
                    (\(x:term).
                         (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                         ((herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))),
                          (Fn:num->(term)list->term),
                          (\(p:num) (tms:(term)list).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (p:num)
                                   (tms:(term)list))))
                         (v:num->term)
                         (x:term) =
                         (x:term))
                    (tms:(term)list) [29]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; FV; IN_LIST_UNION]),3,12,28;
                (ALL:(term->bool)->(term)list->bool)
                (\(x:term).
                     (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                     (v:num->term)
                     (x:term) =
                     (x:term))
                (tms:(term)list) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "FV(Atom P tms) = {}")),3,12,11,29;
                (MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((herbase:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (tms:(term)list).
                       ?(n:num).
                           (gbackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((Atom:num->(term)list->form) (p:num)
                           (tms:(term)list))))
                (v:num->term))
                (tms:(term)list) =
                (tms:(term)list) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),3,12,11,30;
                (Atom:num->(term)list->form) (P:num)
                ((MAP:(term->term)->(term)list->(term)list)
                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                 (v:num->term))
                (tms:(term)list)) =
                (Atom:num->(term)list->form) (P:num) (tms:(term)list) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,31;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,32;
              (\(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                    (v:num->term))
                   (tms:(term)list)))) =
              (\(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   (tms:(term)list))) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),3,12,11,13;
              (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                    (v:num->term))
                   (tms:(term)list)))) =
              (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   (tms:(term)list))) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),3,12,11,33;
              !(v:num->term) (p':form).
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (v:num->term) /\
                  (p':form) IN
                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                  (s:(form->bool)->bool)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      (p':form) [35]
              proof
                let v be num->term;
                let p' be form;
                (!(x:num).
                     (v:num->term) (x:num) IN
                     (herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))))
                ==> (p':form) IN
                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                    (s:(form->bool)->bool)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    (p':form) [36]
                proof
                  assume !(x:num).
                             (v:num->term) (x:num) IN
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) [37];
                  !(cl:form->bool).
                      (cl:form->bool) IN (s:(form->bool)->bool)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          ((interp:(form->bool)->form) (cl:form->bool)) [38]
                  proof
                    let cl be form->bool;
                    assume (cl:form->bool) IN (s:(form->bool)->bool) [39];
                    (horn:(form->bool)->bool) (cl:form->bool) [40]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),3,12,11,37,39;
                    (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                         (v:num->term).
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool)) =
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((ITLIST:(form->form->form)->(form)list->form->form)
                          ((-->):form->form->form)
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                         ((conclusion:(form->bool)->form)
                         (cl:form->bool))))
                    ==> (if (definite:(form->bool)->bool)
                            (cl:form->bool)
                         then (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool))
                         else (conclusion:(form->bool)->form)
                              (cl:form->bool) =
                              (False:form))
                    ==> (ALL:(form->bool)->(form)list->bool)
                        (atom:form->bool)
                        ((hypotheses:(form->bool)->(form)list)
                        (cl:form->bool))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((herbase:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (gbackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        ((interp:(form->bool)->form) (cl:form->bool)) [41]
                    proof
                      assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                                 (v:num->term).
                                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 ((interp:(form->bool)->form)
                                 (cl:form->bool)) =
                                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 ((ITLIST:(form->form->form)->(form)list->form->form)
                                  ((-->):form->form->form)
                                  ((hypotheses:(form->bool)->(form)list)
                                  (cl:form->bool))
                                 ((conclusion:(form->bool)->form)
                                 (cl:form->bool))) [42];
                      assume if (definite:(form->bool)->bool)
                                (cl:form->bool)
                              then (atom:form->bool)
                                  ((conclusion:(form->bool)->form)
                                  (cl:form->bool))
                              else (conclusion:(form->bool)->form)
                                  (cl:form->bool) =
                                  (False:form) [43];
                      assume (ALL:(form->bool)->(form)list->bool)
                             (atom:form->bool)
                             ((hypotheses:(form->bool)->(form)list)
                             (cl:form->bool)) [44];
                      !(gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (herbase:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))),
                          (Fn:num->(term)list->term),
                          (\(p:num) (tms:(term)list).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (p:num)
                                   (tms:(term)list))) =
                          (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ==> (ALL:(form->bool)->(form)list->bool)
                              ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term))
                              ((hypotheses:(form->bool)->(form)list)
                              (cl:form->bool))
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool)) [45]
                      proof
                        let gbmod be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                        assume (herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list))) =
                               (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [46];
                        !(p':form) (q:num) (l:(term)list).
                            (p':form) =
                            (Atom:num->(term)list->form) (q:num)
                            (l:(term)list)
                            ==> (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     ((MAP:(term->term)->(term)list->(term)list)
                                      ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                       ((herbase:(num#num->bool)->term->bool)
                                        ((functions:(form->bool)->num#num->bool)
                                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                         (interp:(form->bool)->form)
                                        (s:(form->bool)->bool))),
                                        (Fn:num->(term)list->term),
                                        (\(p:num) (tms:(term)list).
                                             ?(n:num).
                                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                                 (s:(form->bool)->bool)
                                                 (n:num)
                                                 ((Atom:num->(term)list->form)
                                                  (p:num)
                                                 (tms:(term)list))))
                                      (v:num->term))
                                     (l:(term)list)))) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     ((MAP:(term->term)->(term)list->(term)list)
                                      ((termsubst:(num->term)->term->term)
                                      (v:num->term))
                                     (l:(term)list)))) [47]
                        proof
                          let p' be form;
                          let q be num;
                          let l be (term)list;
                          (p':form) =
                          (Atom:num->(term)list->form) (q:num)
                          (l:(term)list)
                          ==> (?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (q:num)
                                   ((MAP:(term->term)->(term)list->(term)list)
                                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                     ((herbase:(num#num->bool)->term->bool)
                                      ((functions:(form->bool)->num#num->bool)
                                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                       (interp:(form->bool)->form)
                                      (s:(form->bool)->bool))),
                                      (Fn:num->(term)list->term),
                                      (\(p:num) (tms:(term)list).
                                           ?(n:num).
                                               (gbackchain:((form->bool)->bool)->num->form->bool)
                                               (s:(form->bool)->bool)
                                               (n:num)
                                               ((Atom:num->(term)list->form)
                                                (p:num)
                                               (tms:(term)list))))
                                    (v:num->term))
                                   (l:(term)list)))) =
                              (?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((Atom:num->(term)list->form)
                                    (q:num)
                                   ((MAP:(term->term)->(term)list->(term)list)
                                    ((termsubst:(num->term)->term->term)
                                    (v:num->term))
                                   (l:(term)list)))) [48]
                          proof
                            assume (p':form) =
                                   (Atom:num->(term)list->form) (q:num)
                                   (l:(term)list) [49];
                            !(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (q:num)
                                ((MAP:(term->term)->(term)list->(term)list)
                                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((herbase:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                 (v:num->term))
                                (l:(term)list))) =
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (q:num)
                                ((MAP:(term->term)->(term)list->(term)list)
                                 ((termsubst:(num->term)->term->term)
                                 (v:num->term))
                                (l:(term)list))) [50]
                            proof
                              let n be num;
                              !(t:term).
                                  (MEM:term->(term)list->bool) (t:term)
                                  (l:(term)list)
                                  ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                      ((herbase:(num#num->bool)->term->bool)
                                       ((functions:(form->bool)->num#num->bool)
                                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                       (s:(form->bool)->bool))),
                                       (Fn:num->(term)list->term),
                                       (\(p:num) (tms:(term)list).
                                            ?(n:num).
                                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                                (s:(form->bool)->bool)
                                                (n:num)
                                                ((Atom:num->(term)list->form)
                                                 (p:num)
                                                (tms:(term)list))))
                                      (v:num->term)
                                      (t:term) =
                                      (termsubst:(num->term)->term->term)
                                      (v:num->term)
                                      (t:term) [51]
                              proof
                                let t be term;
                                (MEM:term->(term)list->bool) (t:term)
                                (l:(term)list)
                                ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                    ((herbase:(num#num->bool)->term->bool)
                                     ((functions:(form->bool)->num#num->bool)
                                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                     (s:(form->bool)->bool))),
                                     (Fn:num->(term)list->term),
                                     (\(p:num) (tms:(term)list).
                                          ?(n:num).
                                              (gbackchain:((form->bool)->bool)->num->form->bool)
                                              (s:(form->bool)->bool)
                                              (n:num)
                                              ((Atom:num->(term)list->form)
                                               (p:num)
                                              (tms:(term)list))))
                                    (v:num->term)
                                    (t:term) =
                                    (termsubst:(num->term)->term->term)
                                    (v:num->term)
                                    (t:term) [52]
                                proof
                                  assume (MEM:term->(term)list->bool)
                                         (t:term)
                                         (l:(term)list) [53];
                                  (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                  ((herbase:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list)))) =
                                  (Fn:num->(term)list->term) [54]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,12,11,37,39,44,43,42,46,49,53;
                                  !(v:num->term) (t:term).
                                      (termsubst:(num->term)->term->term)
                                      (v:num->term)
                                      (t:term) =
                                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                      ((herbase:(num#num->bool)->term->bool)
                                       ((functions:(form->bool)->num#num->bool)
                                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                       (s:(form->bool)->bool))),
                                       (Fn:num->(term)list->term),
                                       (\(p:num) (tms:(term)list).
                                            ?(n:num).
                                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                                (s:(form->bool)->bool)
                                                (n:num)
                                                ((Atom:num->(term)list->form)
                                                 (p:num)
                                                (tms:(term)list))))
                                      (v:num->term)
                                      (t:term) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TERMVAL),3,12,11,37,39,44,43,42,46,49,53,54;
                                  !(t:term).
                                      (termsubst:(num->term)->term->term)
                                      (v:num->term)
                                      (t:term) =
                                      (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                      ((herbase:(num#num->bool)->term->bool)
                                       ((functions:(form->bool)->num#num->bool)
                                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                       (s:(form->bool)->bool))),
                                       (Fn:num->(term)list->term),
                                       (\(p:num) (tms:(term)list).
                                            ?(n:num).
                                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                                (s:(form->bool)->bool)
                                                (n:num)
                                                ((Atom:num->(term)list->form)
                                                 (p:num)
                                                (tms:(term)list))))
                                      (v:num->term)
                                      (t:term) [56]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),3,12,11,37,39,44,43,42,46,49,53,55;
                                  (termsubst:(num->term)->term->term)
                                  (v:num->term)
                                  (t:term) =
                                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((herbase:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                  (v:num->term)
                                  (t:term) [57]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,12,11,37,39,44,43,42,46,49,53,56;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),3,12,11,37,39,44,43,42,46,49,53,57;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,12,11,37,39,44,43,42,46,49,52;
                              !(x:term).
                                  (MEM:term->(term)list->bool) (x:term)
                                  (l:(term)list)
                                  ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                      ((herbase:(num#num->bool)->term->bool)
                                       ((functions:(form->bool)->num#num->bool)
                                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                        (interp:(form->bool)->form)
                                       (s:(form->bool)->bool))),
                                       (Fn:num->(term)list->term),
                                       (\(p:num) (tms:(term)list).
                                            ?(n:num).
                                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                                (s:(form->bool)->bool)
                                                (n:num)
                                                ((Atom:num->(term)list->form)
                                                 (p:num)
                                                (tms:(term)list))))
                                      (v:num->term)
                                      (x:term) =
                                      (termsubst:(num->term)->term->term)
                                      (v:num->term)
                                      (x:term) [58]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,12,11,37,39,44,43,42,46,49,51;
                              (ALL:(term->bool)->(term)list->bool)
                              (\(x:term).
                                   (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                   ((herbase:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                    (s:(form->bool)->bool))),
                                    (Fn:num->(term)list->term),
                                    (\(p:num) (tms:(term)list).
                                         ?(n:num).
                                             (gbackchain:((form->bool)->bool)->num->form->bool)
                                             (s:(form->bool)->bool)
                                             (n:num)
                                             ((Atom:num->(term)list->form)
                                              (p:num)
                                             (tms:(term)list))))
                                   (v:num->term)
                                   (x:term) =
                                   (termsubst:(num->term)->term->term)
                                   (v:num->term)
                                   (x:term))
                              (l:(term)list) [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,12,11,37,39,44,43,42,46,49,58;
                              (MAP:(term->term)->(term)list->(term)list)
                              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                               ((herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (s:(form->bool)->bool))),
                                (Fn:num->(term)list->term),
                                (\(p:num) (tms:(term)list).
                                     ?(n:num).
                                         (gbackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool)
                                         (n:num)
                                         ((Atom:num->(term)list->form)
                                          (p:num)
                                         (tms:(term)list))))
                              (v:num->term))
                              (l:(term)list) =
                              (MAP:(term->term)->(term)list->(term)list)
                              ((termsubst:(num->term)->term->term)
                              (v:num->term))
                              (l:(term)list) [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),3,12,11,37,39,44,43,42,46,49,59;
                              (Atom:num->(term)list->form) (q:num)
                              ((MAP:(term->term)->(term)list->(term)list)
                               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                ((herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))),
                                 (Fn:num->(term)list->term),
                                 (\(p:num) (tms:(term)list).
                                      ?(n:num).
                                          (gbackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((Atom:num->(term)list->form)
                                           (p:num)
                                          (tms:(term)list))))
                               (v:num->term))
                              (l:(term)list)) =
                              (Atom:num->(term)list->form) (q:num)
                              ((MAP:(term->term)->(term)list->(term)list)
                               ((termsubst:(num->term)->term->term)
                               (v:num->term))
                              (l:(term)list)) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,60;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,61;
                            (\(n:num).
                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                   ((herbase:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                    (s:(form->bool)->bool))),
                                    (Fn:num->(term)list->term),
                                    (\(p:num) (tms:(term)list).
                                         ?(n:num).
                                             (gbackchain:((form->bool)->bool)->num->form->bool)
                                             (s:(form->bool)->bool)
                                             (n:num)
                                             ((Atom:num->(term)list->form)
                                              (p:num)
                                             (tms:(term)list))))
                                  (v:num->term))
                                 (l:(term)list)))) =
                            (\(n:num).
                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termsubst:(num->term)->term->term)
                                  (v:num->term))
                                 (l:(term)list)))) [62]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),3,12,11,37,39,44,43,42,46,49,50;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,12,11,37,39,44,43,42,46,49,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,12,11,37,39,44,43,42,46,48;
                        !(p:form) (q:num) (l:(term)list).
                            (p:form) =
                            (Atom:num->(term)list->form) (q:num)
                            (l:(term)list)
                            ==> (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     ((MAP:(term->term)->(term)list->(term)list)
                                      ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                       ((herbase:(num#num->bool)->term->bool)
                                        ((functions:(form->bool)->num#num->bool)
                                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                         (interp:(form->bool)->form)
                                        (s:(form->bool)->bool))),
                                        (Fn:num->(term)list->term),
                                        (\(p:num) (tms:(term)list).
                                             ?(n:num).
                                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                                 (s:(form->bool)->bool)
                                                 (n:num)
                                                 ((Atom:num->(term)list->form)
                                                  (p:num)
                                                 (tms:(term)list))))
                                      (v:num->term))
                                     (l:(term)list)))) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     ((MAP:(term->term)->(term)list->(term)list)
                                      ((termsubst:(num->term)->term->term)
                                      (v:num->term))
                                     (l:(term)list)))) [63]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,12,11,37,39,44,43,42,46,47;
                        !(p:form) (q:num) (l:(term)list).
                            (p:form) =
                            (Atom:num->(term)list->form) (q:num)
                            (l:(term)list)
                            ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                ((herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))),
                                 (Fn:num->(term)list->term),
                                 (\(p:num) (tms:(term)list).
                                      ?(n:num).
                                          (gbackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((Atom:num->(term)list->form)
                                           (p:num)
                                          (tms:(term)list))))
                                (q:num)
                                ((MAP:(term->term)->(term)list->(term)list)
                                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((herbase:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                 (v:num->term))
                                (l:(term)list)) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     (l:(term)list)))) [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF; formsubst]),3,12,11,37,39,44,43,42,46,63;
                        !(p:form) (q:num) (l:(term)list).
                            (p:form) =
                            (Atom:num->(term)list->form) (q:num)
                            (l:(term)list)
                            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                ((herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))),
                                 (Fn:num->(term)list->term),
                                 (\(p:num) (tms:(term)list).
                                      ?(n:num).
                                          (gbackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((Atom:num->(term)list->form)
                                           (p:num)
                                          (tms:(term)list))))
                                (v:num->term)
                                ((Atom:num->(term)list->form) (q:num)
                                (l:(term)list)) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     (l:(term)list)))) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),3,12,11,37,39,44,43,42,46,64;
                        !(p:form) (q:num) (l:(term)list).
                            (p:form) =
                            (Atom:num->(term)list->form) (q:num)
                            (l:(term)list)
                            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                ((Atom:num->(term)list->form) (q:num)
                                (l:(term)list)) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     ((Atom:num->(term)list->form)
                                      (q:num)
                                     (l:(term)list)))) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,12,11,37,39,44,43,42,46,65;
                        !(p:form).
                            (atom:form->bool) (p:form)
                            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                (p:form) =
                                (?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     (p:form))) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM]),3,12,11,37,39,44,43,42,46,66;
                        (!(p:form).
                             (atom:form->bool) (p:form)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (p:form) =
                                 (?(n:num).
                                      (gbackchain:((form->bool)->bool)->num->form->bool)
                                      (s:(form->bool)->bool)
                                      (n:num)
                                      ((formsubst:(num->term)->form->form)
                                       (v:num->term)
                                      (p:form))))
                        ==> (ALL:(form->bool)->(form)list->bool)
                            ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term))
                            ((hypotheses:(form->bool)->(form)list)
                            (cl:form->bool))
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            ((conclusion:(form->bool)->form)
                            (cl:form->bool)) [68]
                        proof
                          assume !(p:form).
                                     (atom:form->bool) (p:form)
                                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                         (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         (v:num->term)
                                         (p:form) =
                                         (?(n:num).
                                              (gbackchain:((form->bool)->bool)->num->form->bool)
                                              (s:(form->bool)->bool)
                                              (n:num)
                                              ((formsubst:(num->term)->form->form)
                                               (v:num->term)
                                              (p:form))) [69];
                          (definite:(form->bool)->bool) (cl:form->bool)
                          ==> (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool))
                          ==> (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool)) [70]
                          proof
                            assume (definite:(form->bool)->bool)
                                   (cl:form->bool) [71];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,12,11,37,39,44,42,46,69,71;
                          ~(definite:(form->bool)->bool)
                           (cl:form->bool)
                          ==> (conclusion:(form->bool)->form)
                              (cl:form->bool) =
                              (False:form)
                          ==> (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool)) [72]
                          proof
                            assume ~(definite:(form->bool)->bool)
                                    (cl:form->bool) [73];
                            (conclusion:(form->bool)->form)
                            (cl:form->bool) =
                            (False:form)
                            ==> (atom:form->bool)
                                ((conclusion:(form->bool)->form)
                                (cl:form->bool)) [74]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,12,11,37,39,44,42,46,69,73;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),3,12,11,37,39,44,42,46,69,73,74;
                          (if (definite:(form->bool)->bool)
                              (cl:form->bool)
                           then (atom:form->bool)
                                ((conclusion:(form->bool)->form)
                                (cl:form->bool))
                           else (conclusion:(form->bool)->form)
                                (cl:form->bool) =
                                (False:form))
                          ==> (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool)) [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,12,11,37,39,44,42,46,69,70,72;
                          (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [76]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_cond concl)))),3,12,11,37,39,44,43,42,46,69,75;
                          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) =
                          (?(n:num).
                               (gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool)))) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,12,11,37,39,44,43,42,46,69,76;
                          (!(x:form).
                               (MEM:form->(form)list->bool) (x:form)
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))
                               ==> (atom:form->bool) (x:form))
                          ==> (!(x:form).
                                   (MEM:form->(form)list->bool)
                                   (x:form)
                                   ((hypotheses:(form->bool)->(form)list)
                                   (cl:form->bool))
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term)
                                       (x:form)) =
                              (!(x:form).
                                   (MEM:form->(form)list->bool)
                                   (x:form)
                                   ((hypotheses:(form->bool)->(form)list)
                                   (cl:form->bool))
                                   ==> (?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((formsubst:(num->term)->form->form)
                                             (v:num->term)
                                            (x:form)))) [78]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,12,11,37,39,43,42,46,69;
                          (ALL:(form->bool)->(form)list->bool)
                          (atom:form->bool)
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                          ==> (ALL:(form->bool)->(form)list->bool)
                              ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term))
                              ((hypotheses:(form->bool)->(form)list)
                              (cl:form->bool)) =
                              (ALL:(form->bool)->(form)list->bool)
                              (\(p:form).
                                   ?(n:num).
                                       (gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((formsubst:(num->term)->form->form)
                                        (v:num->term)
                                       (p:form)))
                              ((hypotheses:(form->bool)->(form)list)
                              (cl:form->bool)) [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,12,11,37,39,43,42,46,69,78;
                          (ALL:(form->bool)->(form)list->bool)
                          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool)) =
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool)) [80]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL atom (hypotheses cl)")),3,12,11,37,39,44,43,42,46,69,79;
                          (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                          ((gbackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool))
                          []
                          [] [81] from REWRITE_TAC [ALL2];
                          ?(ns:(num)list).
                              (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                              ((gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool))
                              (ns:(num)list)
                              [] [82]
                            by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:num list")),81;
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          []
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   [])) [83]
                            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; MAP]),82;
                          !(h:form) (t:(form)list).
                              ((ALL:(form->bool)->(form)list->bool)
                               (\(p:form).
                                    ?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (p:form)))
                               (t:(form)list)
                               ==> (?(ns:(num)list).
                                        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                        ((gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool))
                                        (ns:(num)list)
                                        ((MAP:(form->form)->(form)list->(form)list)
                                         ((formsubst:(num->term)->form->form)
                                         (v:num->term))
                                        (t:(form)list))))
                              ==> (ALL:(form->bool)->(form)list->bool)
                                  (\(p:form).
                                       ?(n:num).
                                           (gbackchain:((form->bool)->bool)->num->form->bool)
                                           (s:(form->bool)->bool)
                                           (n:num)
                                           ((formsubst:(num->term)->form->form)
                                            (v:num->term)
                                           (p:form)))
                                  ((CONS:form->(form)list->(form)list)
                                   (h:form)
                                  (t:(form)list))
                              ==> (?(ns:(num)list).
                                       (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       ((CONS:form->(form)list->(form)list)
                                        (h:form)
                                       (t:(form)list)))) [84]
                          proof
                            let h be form;
                            let t be (form)list;
                            assume (ALL:(form->bool)->(form)list->bool)
                                   (\(p:form).
                                        ?(n:num).
                                            (gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((formsubst:(num->term)->form->form)
                                             (v:num->term)
                                            (p:form)))
                                   (t:(form)list)
                                   ==> (?(ns:(num)list).
                                            (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                            ((gbackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool))
                                            (ns:(num)list)
                                            ((MAP:(form->form)->(form)list->(form)list)
                                             ((formsubst:(num->term)->form->form)
                                             (v:num->term))
                                            (t:(form)list))) [85];
                            !(n:num).
                                (ALL:(form->bool)->(form)list->bool)
                                (\(p:form).
                                     ?(n:num).
                                         (gbackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool)
                                         (n:num)
                                         ((formsubst:(num->term)->form->form)
                                          (v:num->term)
                                         (p:form)))
                                (t:(form)list)
                                ==> (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (h:form))
                                ==> (?(ns:(num)list).
                                         (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                         ((gbackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool))
                                         (ns:(num)list)
                                         ((CONS:form->(form)list->(form)list)
                                          ((formsubst:(num->term)->form->form)
                                           (v:num->term)
                                          (h:form))
                                         ((MAP:(form->form)->(form)list->(form)list)
                                          ((formsubst:(num->term)->form->form)
                                          (v:num->term))
                                         (t:(form)list)))) [86]
                            proof
                              let n be num;
                              assume (ALL:(form->bool)->(form)list->bool)
                                     (\(p:form).
                                          ?(n:num).
                                              (gbackchain:((form->bool)->bool)->num->form->bool)
                                              (s:(form->bool)->bool)
                                              (n:num)
                                              ((formsubst:(num->term)->form->form)
                                               (v:num->term)
                                              (p:form)))
                                     (t:(form)list) [87];
                              assume (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     (h:form)) [88];
                              !(ns:(num)list).
                                  (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                  ((gbackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool))
                                  (ns:(num)list)
                                  ((MAP:(form->form)->(form)list->(form)list)
                                   ((formsubst:(num->term)->form->form)
                                   (v:num->term))
                                  (t:(form)list))
                                  ==> (?(ns:(num)list).
                                           (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                           ((gbackchain:((form->bool)->bool)->num->form->bool)
                                           (s:(form->bool)->bool))
                                           (ns:(num)list)
                                           ((CONS:form->(form)list->(form)list)
                                            ((formsubst:(num->term)->form->form)
                                             (v:num->term)
                                            (h:form))
                                           ((MAP:(form->form)->(form)list->(form)list)
                                            ((formsubst:(num->term)->form->form)
                                            (v:num->term))
                                           (t:(form)list)))) [89]
                              proof
                                let ns be (num)list;
                                assume (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       (t:(form)list)) [90];
                                (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                ((gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool))
                                ((CONS:num->(num)list->(num)list)
                                 (n:num)
                                (ns:(num)list))
                                ((CONS:form->(form)list->(form)list)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 (h:form))
                                ((MAP:(form->form)->(form)list->(form)list)
                                 ((formsubst:(num->term)->form->form)
                                 (v:num->term))
                                (t:(form)list))) [91]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2]),88,87,90;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (n:num) ns")),88,87,90,91;
                              (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   (t:(form)list)))
                              ==> (?(ns:(num)list).
                                       (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((CONS:form->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (h:form))
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       (t:(form)list)))) [92]
                                by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),88,87,89;
                              ((ALL:(form->bool)->(form)list->bool)
                               (\(p:form).
                                    ?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (p:form)))
                               (t:(form)list)
                               ==> (?(ns:(num)list).
                                        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                        ((gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool))
                                        (ns:(num)list)
                                        ((MAP:(form->form)->(form)list->(form)list)
                                         ((formsubst:(num->term)->form->form)
                                         (v:num->term))
                                        (t:(form)list))))
                              ==> (?(ns:(num)list).
                                       (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((CONS:form->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (h:form))
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       (t:(form)list)))) [93]
                                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),88,87,92;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),85,88,87,93;
                            (?(n:num).
                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 (h:form))) /\
                            (ALL:(form->bool)->(form)list->bool)
                            (\(p:form).
                                 ?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     (p:form)))
                            (t:(form)list)
                            ==> (?(ns:(num)list).
                                     (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                     ((gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool))
                                     (ns:(num)list)
                                     ((CONS:form->(form)list->(form)list)
                                      ((formsubst:(num->term)->form->form)
                                       (v:num->term)
                                      (h:form))
                                     ((MAP:(form->form)->(form)list->(form)list)
                                      ((formsubst:(num->term)->form->form)
                                      (v:num->term))
                                     (t:(form)list)))) [94]
                              by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "n:num")) ASSUME_TAC)),85,86;
                          qed
                            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP]),85,94;
                          !(l:(form)list).
                              (ALL:(form->bool)->(form)list->bool)
                              (\(p:form).
                                   ?(n:num).
                                       (gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((formsubst:(num->term)->form->form)
                                        (v:num->term)
                                       (p:form)))
                              (l:(form)list)
                              ==> (?(ns:(num)list).
                                       (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       (l:(form)list))) [95]
                            by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),83,84;
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   ((hypotheses:(form->bool)->(form)list)
                                   (cl:form->bool)))) [96]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "hypotheses cl"), (parse_term "l:form list"))),3,12,11,37,39,44,43,42,46,69,95;
                          !(ns:(num)list).
                              (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                              ((gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool))
                              (ns:(num)list)
                              ((MAP:(form->form)->(form)list->(form)list)
                               ((formsubst:(num->term)->form->form)
                               (v:num->term))
                              ((hypotheses:(form->bool)->(form)list)
                              (cl:form->bool)))
                              ==> (?(n:num).
                                       (gbackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((formsubst:(num->term)->form->form)
                                        (v:num->term)
                                       ((conclusion:(form->bool)->form)
                                       (cl:form->bool)))) [97]
                          proof
                            let ns be (num)list;
                            assume (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   ((hypotheses:(form->bool)->(form)list)
                                   (cl:form->bool))) [98];
                            (cl:form->bool) IN (s:(form->bool)->bool) /\
                            (!(x:num).
                                 (v:num->term) (x:num) IN
                                 (herbase:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool)))) /\
                            (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                            ((gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool))
                            (ns:(num)list)
                            ((MAP:(form->form)->(form)list->(form)list)
                             ((formsubst:(num->term)->form->form)
                             (v:num->term))
                            ((hypotheses:(form->bool)->(form)list)
                            (cl:form->bool))) [99]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,12,11,37,39,44,43,42,46,69,98;
                            (gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            ((ITLIST:(num->num->num)->(num)list->num->num)
                             ((+):num->num->num)
                             (ns:(num)list)
                            1)
                            ((formsubst:(num->term)->form->form)
                             (v:num->term)
                            ((conclusion:(form->bool)->form)
                            (cl:form->bool))) [100]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC gbackchain_RULES),3,12,11,37,39,44,43,42,46,69,98,99;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ITLIST (+) ns 1")),3,12,11,37,39,44,43,42,46,69,98,100;
                          (?(ns:(num)list).
                               (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                               ((gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool))
                               (ns:(num)list)
                               ((MAP:(form->form)->(form)list->(form)list)
                                ((formsubst:(num->term)->form->form)
                                (v:num->term))
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))))
                          ==> (?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   ((conclusion:(form->bool)->form)
                                   (cl:form->bool)))) [101]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),3,12,11,37,39,44,43,42,46,69,97;
                          ((ALL:(form->bool)->(form)list->bool)
                           (\(p:form).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (p:form)))
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool))
                           ==> (?(ns:(num)list).
                                    (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                    ((gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool))
                                    (ns:(num)list)
                                    ((MAP:(form->form)->(form)list->(form)list)
                                     ((formsubst:(num->term)->form->form)
                                     (v:num->term))
                                    ((hypotheses:(form->bool)->(form)list)
                                    (cl:form->bool))))) /\
                          ((?(ns:(num)list).
                                (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                ((gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool))
                                (ns:(num)list)
                                ((MAP:(form->form)->(form)list->(form)list)
                                 ((formsubst:(num->term)->form->form)
                                 (v:num->term))
                                ((hypotheses:(form->bool)->(form)list)
                                (cl:form->bool))))
                           ==> (?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    ((conclusion:(form->bool)->form)
                                    (cl:form->bool))))) [102]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,12,11,37,39,44,43,42,46,69,96,101;
                          ?(b:bool).
                              ((ALL:(form->bool)->(form)list->bool)
                               (\(p:form).
                                    ?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (p:form)))
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))
                               ==> (b:bool)) /\
                              ((b:bool)
                               ==> (?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        ((conclusion:(form->bool)->form)
                                        (cl:form->bool))))) [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "?ns. ALL2 (gbackchain s) ns (MAP (formsubst v) (hypotheses cl))")),3,12,11,37,39,44,43,42,46,69,102;
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                          ==> (?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   ((conclusion:(form->bool)->form)
                                   (cl:form->bool)))) [104]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!b. (a ==> b) /\\ (b ==> c) ==> a ==> c"))),3,12,11,37,39,44,43,42,46,69,103;
                          (ALL:(form->bool)->(form)list->bool)
                          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                          ==> (?(n:num).
                                   (gbackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   ((conclusion:(form->bool)->form)
                                   (cl:form->bool)))) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (holds gbmod v) (hypotheses cl) <=>\n    ALL (\\p. ?n. gbackchain s n (formsubst v p)) (hypotheses cl)")
  SUBST1_TAC),3,12,11,37,39,44,43,42,46,69,80,104;
                          (ALL:(form->bool)->(form)list->bool)
                          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool)) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds gbmod v (conclusion cl) <=>\n    ?n. gbackchain s n (formsubst v (conclusion cl))")
  SUBST1_TAC),3,12,11,37,39,44,43,42,46,69,77,105;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,12,11,37,39,44,43,42,46,69,106;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. atom p ==> (holds gbmod v p <=>\n                    ?n. gbackchain s n (formsubst v p))")
  ASSUME_TAC),3,12,11,37,39,44,43,42,46,67,68;
                      (ALL:(form->bool)->(form)list->bool)
                      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((herbase:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool))),
                        (Fn:num->(term)list->term),
                        (\(p:num) (tms:(term)list).
                             ?(n:num).
                                 (gbackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (p:num)
                                 (tms:(term)list))))
                      (v:num->term))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "gbmod = herbase (functions (IMAGE interp s)),\n                      Fn,\n                      (\\p tms. ?n. gbackchain s n (Atom p tms))")),3,12,11,37,39,44,43,42,45;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(p:form).
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((herbase:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))),
                            (Fn:num->(term)list->term),
                            (\(p:num) (tms:(term)list).
                                 ?(n:num).
                                     (gbackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (p:num)
                                     (tms:(term)list))))
                           (v:num->term)
                           (p:form))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,12,11,37,39,44,43,42,107;
                      (!(p:form).
                           (MEM:form->(form)list->bool) (p:form)
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool))
                           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               ((herbase:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (s:(form->bool)->bool))),
                                (Fn:num->(term)list->term),
                                (\(p:num) (tms:(term)list).
                                     ?(n:num).
                                         (gbackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool)
                                         (n:num)
                                         ((Atom:num->(term)list->form)
                                          (p:num)
                                         (tms:(term)list))))
                               (v:num->term)
                               (p:form))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [109]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),3,12,11,37,39,44,43,42,108;
                      (!(p:form).
                           ~((MEM:form->(form)list->bool) (p:form)
                             ((hypotheses:(form->bool)->(form)list)
                             (cl:form->bool)) /\
                             ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              ((herbase:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (gbackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list))))
                              (v:num->term)
                              (p:form)))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [110]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),3,12,11,37,39,44,43,42,109;
                      (?(p:form).
                           (MEM:form->(form)list->bool) (p:form)
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool)) /\
                           ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            ((herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))),
                             (Fn:num->(term)list->term),
                             (\(p:num) (tms:(term)list).
                                  ?(n:num).
                                      (gbackchain:((form->bool)->bool)->num->form->bool)
                                      (s:(form->bool)->bool)
                                      (n:num)
                                      ((Atom:num->(term)list->form)
                                       (p:num)
                                      (tms:(term)list))))
                            (v:num->term)
                            (p:form)) \/
                      (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b"); NOT_EXISTS_THM]),3,12,11,37,39,44,43,42,110;
                      (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((-->):form->form->form)
                       ((hypotheses:(form->bool)->(form)list)
                       (cl:form->bool))
                      ((conclusion:(form->bool)->form) (cl:form->bool))) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),3,12,11,37,39,44,43,42,111;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,12,11,37,39,44,43,42,112;
                    (ALL:(form->bool)->(form)list->bool)
                    (atom:form->bool)
                    ((hypotheses:(form->bool)->(form)list)
                    (cl:form->bool)) /\
                    (if (definite:(form->bool)->bool) (cl:form->bool)
                     then (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool))
                     else (conclusion:(form->bool)->form)
                          (cl:form->bool) =
                          (False:form)) /\
                    (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                         (v:num->term).
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool)) =
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((ITLIST:(form->form->form)->(form)list->form->form)
                          ((-->):form->form->form)
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                         ((conclusion:(form->bool)->form)
                         (cl:form->bool))))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((herbase:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (gbackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        ((interp:(form->bool)->form) (cl:form->bool)) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,12,11,37,39,41;
                    (horn:(form->bool)->bool) (cl:form->bool)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((herbase:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (gbackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        ((interp:(form->bool)->form) (cl:form->bool)) [114] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),3,12,11,37,39,113;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),3,12,11,37,39,40,114;
                  (?(x:form->bool).
                       (p':form) =
                       (interp:(form->bool)->form) (x:form->bool) /\
                       (x:form->bool) IN (s:(form->bool)->bool))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      (p':form) [115] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),3,12,11,37,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,12,11,37,115;
                (!(x:num).
                     (v:num->term) (x:num) IN
                     (herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))) /\
                (p':form) IN
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (s:(form->bool)->bool)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((herbase:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (gbackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    (p':form) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,12,11,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),3,12,11,116;
              !(v:num->term) (p:form).
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((herbase:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (gbackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (v:num->term) /\
                  (p:form) IN
                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                  (s:(form->bool)->bool)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (gbackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      (p:form) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT GEN_TAC),3,12,11,35;
              (herbase:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (tms:(term)list).
                   ?(n:num).
                       (gbackchain:((form->bool)->bool)->num->form->bool)
                       (s:(form->bool)->bool)
                       (n:num)
                       ((Atom:num->(term)list->form) (p:num)
                       (tms:(term)list))) satisfies
              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
              (s:(form->bool)->bool) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies]),3,12,11,117;
              (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((herbase:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (gbackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                    (v:num->term))
                   (tms:(term)list)))) =
              (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   (tms:(term)list))) /\
              (herbase:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (tms:(term)list).
                   ?(n:num).
                       (gbackchain:((form->bool)->bool)->num->form->bool)
                       (s:(form->bool)->bool)
                       (n:num)
                       ((Atom:num->(term)list->form) (p:num)
                       (tms:(term)list))) satisfies
              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
              (s:(form->bool)->bool) [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,12,11,34,118;
              ((herbase:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))),
               (Fn:num->(term)list->term),
               (\(p:num) (tms:(term)list).
                    ?(n:num).
                        (gbackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool)
                        (n:num)
                        ((Atom:num->(term)list->form) (p:num)
                        (tms:(term)list))) satisfies
               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
               (s:(form->bool)->bool)
               ==> (?(n:num).
                        (gbackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool)
                        (n:num)
                        ((Atom:num->(term)list->form) (P:num)
                        ((MAP:(term->term)->(term)list->(term)list)
                         ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                          ((herbase:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (gbackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                         (v:num->term))
                        (tms:(term)list)))))
              ==> (?(n:num).
                       (gbackchain:((form->bool)->bool)->num->form->bool)
                       (s:(form->bool)->bool)
                       (n:num)
                       ((Atom:num->(term)list->form) (P:num)
                       (tms:(term)list))) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> c) /\\ a ==> (a ==> b) ==> c"))),3,12,11,119;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [holds; Pred_DEF]),3,12,11,120;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "tms:term list") SUBST_ALL_TAC)),3,5,7,10;
          ((herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))),
           (Fn:num->(term)list->term),
           (\(p:num) (tms:(term)list).
                ?(n:num).
                    (gbackchain:((form->bool)->bool)->num->form->bool)
                    (s:(form->bool)->bool)
                    (n:num)
                    ((Atom:num->(term)list->form) (p:num)
                    (tms:(term)list))) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           (s:(form->bool)->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((herbase:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))),
                (Fn:num->(term)list->term),
                (\(p:num) (tms:(term)list).
                     ?(n:num).
                         (gbackchain:((form->bool)->bool)->num->form->bool)
                         (s:(form->bool)->bool)
                         (n:num)
                         ((Atom:num->(term)list->form) (p:num)
                         (tms:(term)list))))
               (v:num->term)
               (p:form))
          ==> (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   (p:form)) [121] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)
     (GEN_REWRITE_RULE I [ATOM]))),3,5,7,9;
          ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           ((herbase:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))),
            (Fn:num->(term)list->term),
            (\(p:num) (tms:(term)list).
                 ?(n:num).
                     (gbackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     ((Atom:num->(term)list->form) (p:num)
                     (tms:(term)list)))) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           ((herbase:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))),
            (Fn:num->(term)list->term),
            (\(p:num) (tms:(term)list).
                 ?(n:num).
                     (gbackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     ((Atom:num->(term)list->form) (p:num)
                     (tms:(term)list)))) =
           (Fn:num->(term)list->term) /\
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))),
           (Fn:num->(term)list->term),
           (\(p:num) (tms:(term)list).
                ?(n:num).
                    (gbackchain:((form->bool)->bool)->num->form->bool)
                    (s:(form->bool)->bool)
                    (n:num)
                    ((Atom:num->(term)list->form) (p:num)
                    (tms:(term)list))) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           (s:(form->bool)->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((herbase:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))),
                (Fn:num->(term)list->term),
                (\(p:num) (tms:(term)list).
                     ?(n:num).
                         (gbackchain:((form->bool)->bool)->num->form->bool)
                         (s:(form->bool)->bool)
                         (n:num)
                         ((Atom:num->(term)list->form) (p:num)
                         (tms:(term)list))))
               (v:num->term)
               (p:form))
          ==> (?(n:num).
                   (gbackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   (p:form)) [122]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF]),3,5,7,121;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "herbase(functions(IMAGE interp s)),Fn,\n    (\\p tms. ?n. gbackchain s n (Atom p tms))")))),3,5,7,122;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:num->term")))),3,5,7,8;
      (FV:form->num->bool) (p:form) = {} /\
      (!(v:num->term) (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (herbase:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
           (s:(form->bool)->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (H:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               (p:form))
      ==> (?(n:num).
               (gbackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [123]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP MINMODEL_MINIMAL th])),3,5,123;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Combine these results.                                                    *)
(* ------------------------------------------------------------------------- *)

let GBACKCHAIN_MINIMAL = Miz3_inline.prove
 (`!s p. (!cl. cl IN s ==> definite cl) /\ atom p /\ (FV p = {})
         ==> !v. holds (minmodel (IMAGE interp s)) v p <=> ?n. gbackchain s n p`,
  ("@binding:Logic/prolog.ml:558:4:GBACKCHAIN_MINIMAL:0", {miz|!(s:(form->bool)->bool) (p:form).
    (!(cl:form->bool).
         (cl:form->bool) IN (s:(form->bool)->bool)
         ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
    (atom:form->bool) (p:form) /\
    (FV:form->num->bool) (p:form) = {}
    ==> (!(v:num->term).
             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form) =
             (?(n:num).
                  (gbackchain:((form->bool)->bool)->num->form->bool)
                  (s:(form->bool)->bool)
                  (n:num)
                  (p:form))) [1]
proof
  !(v:num->term) (s:(form->bool)->bool) (p:form).
      (FV:form->num->bool) (p:form) = {}
      ==> (atom:form->bool) (p:form)
      ==> (!(cl:form->bool).
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (definite:(form->bool)->bool) (cl:form->bool))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          (p:form) =
          (?(n:num).
               (gbackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [2]
  proof
    let v be num->term;
    let s be (form->bool)->bool;
    let p be form;
    assume (FV:form->num->bool) (p:form) = {} [3];
    assume (atom:form->bool) (p:form) [4];
    assume !(cl:form->bool).
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (definite:(form->bool)->bool) (cl:form->bool) [5];
    (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
    ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
     (interp:(form->bool)->form)
    (s:(form->bool)->bool)))
    (v:num->term)
    (p:form)
    ==> (?(n:num).
             (gbackchain:((form->bool)->bool)->num->form->bool)
             (s:(form->bool)->bool)
             (n:num)
             (p:form)) [6]
    proof
      assume (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form) [7];
      !(v':num->term).
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v':num->term)
          (p:form) [8]
      proof
        let v' be num->term;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),5,4,3,7;
      !(v:num->term).
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          (p:form) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),5,4,3,7,8;
      (!(cl:form->bool).
           (cl:form->bool) IN (s:(form->bool)->bool)
           ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
      (atom:form->bool) (p:form) /\
      (FV:form->num->bool) (p:form) = {} /\
      (!(v:num->term).
           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))
           (v:num->term)
           (p:form)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC GBACKCHAIN_COMPLETE),5,4,3,7,10;
    (?(n:num).
         (gbackchain:((form->bool)->bool)->num->form->bool)
         (s:(form->bool)->bool)
         (n:num)
         (p:form))
    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        (v:num->term)
        (p:form) [11]
    proof
      assume ?(n:num).
                 (gbackchain:((form->bool)->bool)->num->form->bool)
                 (s:(form->bool)->bool)
                 (n:num)
                 (p:form) [12];
      !(summat:form->bool).
          (herbase:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))) =
          (herbase:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)),
           (predicates:(form->bool)->num#num->bool) (summat:form->bool))) [13]
      proof
        let summat be form->bool;
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [FST]),5,4,3,12;
      ?(L:(num#num->bool)#(num#num->bool)).
          (herbase:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))) =
          (herbase:(num#num->bool)->term->bool)
          ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
          (L:(num#num->bool)#(num#num->bool))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions(IMAGE interp s),predicates summat")),5,4,3,12,13;
      ?(L:(num#num->bool)#(num#num->bool)).
          (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
          (L:(num#num->bool)#(num#num->bool))
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [herbrand; minmodel; Dom_DEF; Fun_DEF]),5,4,3,12,14;
      ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool))) =
        {}) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HERBRAND_NONEMPTY),5,4,3,12,15;
      ?(w:num->term).
          (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (w:num->term) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC VALUATION_EXISTS),5,4,3,12,16;
      !(w:num->term).
          (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
          ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (w:num->term)
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              (p:form) [18]
      proof
        let w be num->term;
        assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (w:num->term) [19];
        (!(cl:form->bool).
             (cl:form->bool) IN (s:(form->bool)->bool)
             ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        (w:num->term) [20]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,19;
        !(n:num) (p:form).
            (gbackchain:((form->bool)->bool)->num->form->bool)
            (s:(form->bool)->bool)
            (n:num)
            (p:form)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (w:num->term)
                (p:form) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC GBACKCHAIN_SOUND),5,4,3,19,20;
        !(p:form) (n:num).
            (gbackchain:((form->bool)->bool)->num->form->bool)
            (s:(form->bool)->bool)
            (n:num)
            (p:form)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (w:num->term)
                (p:form) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),5,4,3,19,21;
        !(n:num).
            (gbackchain:((form->bool)->bool)->num->form->bool)
            (s:(form->bool)->bool)
            (n:num)
            (p:form)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (w:num->term)
                (p:form) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),5,4,3,19,22;
        (?(n:num).
             (gbackchain:((form->bool)->bool)->num->form->bool)
             (s:(form->bool)->bool)
             (n:num)
             (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (w:num->term)
            (p:form) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,19,23;
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        (w:num->term)
        (p:form) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "?n. gbackchain s n p")),5,4,3,12,19,24;
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        (w:num->term)
        (p:form)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            (p:form) [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [HOLDS_VALUATION; NOT_IN_EMPTY]),5,4,3,12,19;
        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((minmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool)))
        (v:num->term)
        (p:form) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds (minmodel (IMAGE interp s)) w p") MP_TAC),5,4,3,12,19,25,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,12,19,27;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?w. valuation (minmodel (IMAGE interp s)) w")
  (X_CHOOSE_TAC (parse_term "w:num->term"))),5,4,3,12,17,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),5,4,3,6,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A free-variable version, also considering valuation restriction.          *)
(* (This doesn't really matter for the ground case, above.)                  *)
(* ------------------------------------------------------------------------- *)

let iminmodel = new_definition
  `iminmodel s =
     terms(functions s),
     Fn,
     (\p zs. !C. (Dom(C) = terms(functions s)) /\
                 (Fun(C) = Fn) /\
                 (!v p. p IN s /\ valuation C v ==> holds C v p)
                 ==> Pred(C) p zs)`;;

let IMINMODEL_MINIMAL = Miz3_inline.prove
 (`!p v s.
      atom p
      ==> (holds (iminmodel s) v p <=>
           !C. (Dom(C) = terms(functions s)) /\
               (Fun(C) = Fn) /\
               (!v q. q IN s /\ valuation C v ==> holds C v q)
               ==> holds C v p)`,
  ("@binding:Logic/prolog.ml:597:4:IMINMODEL_MINIMAL:0", {miz|!(p:form) (v:num->term) (s:form->bool).
    (atom:form->bool) (p:form)
    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (s:form->bool))
        (v:num->term)
        (p:form) =
        (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             (Fn:num->(term)list->term) /\
             (!(v:num->term) (q:form).
                  (q:form) IN (s:form->bool) /\
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (v:num->term)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term)
                      (q:form))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 (p:form)) [1]
proof
  !(s:form->bool) (v:num->term) (p:form).
      (atom:form->bool) (p:form)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          (s:form->bool))
          (v:num->term)
          (p:form) =
          (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (!(v:num->term) (q:form).
                    (q:form) IN (s:form->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (q:form))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (v:num->term)
                   (p:form)) [2]
  proof
    let s be form->bool;
    let v be num->term;
    let p be form;
    !(p':num) (args:(term)list).
        (p:form) =
        (Atom:num->(term)list->form) (p':num) (args:(term)list)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (s:form->bool))
            (v:num->term)
            (p:form) =
            (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) /\
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) /\
                 (!(v:num->term) (q:form).
                      (q:form) IN (s:form->bool) /\
                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          (q:form))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form)) [3]
    proof
      let p be num;
      let args be (term)list;
      !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
          (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (!(v:num->term) (p:form).
                    (p:form) IN (s:form->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (p:form))
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      (s:form->bool)),
                      (Fn:num->(term)list->term),
                      (\(p:num) (zs:(term)list).
                           !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               (s:form->bool)) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (!(v:num->term) (p:form).
                                    (p:form) IN (s:form->bool) /\
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        (v:num->term)
                                        (p:form))
                               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (p:num)
                                   (zs:(term)list)))
                    (v:num->term))
                   (args:(term)list)))
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (!(v:num->term) (q:form).
                    (q:form) IN (s:form->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (q:form))
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term))
                   (args:(term)list)))
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [4]
      proof
        let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
        (!(v:num->term) (p:form).
             (p:form) IN (s:form->bool) /\
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 (p:form))
        ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
            (Fn:num->(term)list->term)
        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool))
        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (!(v:num->term) (p:form).
                             (p:form) IN (s:form->bool) /\
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (p:form))
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
             (v:num->term))
            (args:(term)list)) =
            (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term))
            (args:(term)list)) [5]
        proof
          assume !(v:num->term) (p:form).
                     (p:form) IN (s:form->bool) /\
                     (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         (p:form) [6];
          assume (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) [7];
          assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) [8];
          !(w:num->term).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (!(v:num->term) (p:form).
                             (p:form) IN (s:form->bool) /\
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (p:form))
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
              (w:num->term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (w:num->term) [9]
          proof
            let w be num->term;
            !(t:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)),
                 (Fn:num->(term)list->term),
                 (\(p:num) (zs:(term)list).
                      !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (terms:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          (s:form->bool)) /\
                          (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (Fn:num->(term)list->term) /\
                          (!(v:num->term) (p:form).
                               (p:form) IN (s:form->bool) /\
                               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (p:form))
                          ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (p:num)
                              (zs:(term)list)))
                (w:num->term)
                (t:term) =
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (w:num->term)
                (t:term) [10]
            proof
              let t be term;
              !(f:num) (zs:(term)list).
                  (f:num),(LENGTH:(term)list->num) (zs:(term)list) IN
                  (functions_term:term->num#num->bool) (t:term)
                  ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       (s:form->bool)),
                       (Fn:num->(term)list->term),
                       (\(p:num) (zs:(term)list).
                            !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (terms:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                (s:form->bool)) /\
                                (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                (Fn:num->(term)list->term) /\
                                (!(v:num->term) (p:form).
                                     (p:form) IN (s:form->bool) /\
                                     (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                         (v:num->term)
                                         (p:form))
                                ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (p:num)
                                    (zs:(term)list)))
                      (f:num)
                      (zs:(term)list) =
                      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (f:num)
                      (zs:(term)list) [11]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [Fun_DEF]),8,7,6;
              !(w:num->term).
                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   (s:form->bool)),
                   (Fn:num->(term)list->term),
                   (\(p:num) (zs:(term)list).
                        !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            (s:form->bool)) /\
                            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (Fn:num->(term)list->term) /\
                            (!(v:num->term) (p:form).
                                 (p:form) IN (s:form->bool) /\
                                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (p:form))
                            ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (p:num)
                                (zs:(term)list)))
                  (w:num->term)
                  (t:term) =
                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (w:num->term)
                  (t:term) [12]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_FUNCTIONS),8,7,6,11;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "w:num->term"), (parse_term "w:num->term"))),8,7,6,12;
            !(x:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)),
                 (Fn:num->(term)list->term),
                 (\(p:num) (zs:(term)list).
                      !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                          (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (terms:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          (s:form->bool)) /\
                          (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (Fn:num->(term)list->term) /\
                          (!(v:num->term) (p:form).
                               (p:form) IN (s:form->bool) /\
                               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (p:form))
                          ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (p:num)
                              (zs:(term)list)))
                (w:num->term)
                (x:term) =
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (w:num->term)
                (x:term) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),8,7,6,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),8,7,6,13;
          !(x:num->term).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (!(v:num->term) (p:form).
                             (p:form) IN (s:form->bool) /\
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (p:form))
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
              (x:num->term) =
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (x:num->term) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "w:num->term")),8,7,6,9;
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)),
           (Fn:num->(term)list->term),
           (\(p:num) (zs:(term)list).
                !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                    (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    (s:form->bool)) /\
                    (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (Fn:num->(term)list->term) /\
                    (!(v:num->term) (p:form).
                         (p:form) IN (s:form->bool) /\
                         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             (p:form))
                    ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (p:num)
                        (zs:(term)list))) =
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),8,7,6,14;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "termval\n    (terms (functions s),\n     Fn,\n     (\\p zs.\n          !C. (Dom C = terms (functions s)) /\\ (Fun C = Fn) /\\\n              (!v p. p IN s /\\ valuation C v ==> holds C v p)\n              ==> Pred C p zs)) =\n    termval C")
  (fun th -> REWRITE_TAC [th])),8,7,6,15;
        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        (terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        (Fn:num->(term)list->term) /\
        (!(v:num->term) (p:form).
             (p:form) IN (s:form->bool) /\
             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term)
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 (p:form))
        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)),
               (Fn:num->(term)list->term),
               (\(p:num) (zs:(term)list).
                    !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        (s:form->bool)) /\
                        (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                        (Fn:num->(term)list->term) /\
                        (!(v:num->term) (p:form).
                             (p:form) IN (s:form->bool) /\
                             (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (p:form))
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (p:num)
                            (zs:(term)list)))
             (v:num->term))
            (args:(term)list)) =
            (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (p:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (v:num->term))
            (args:(term)list)) [16]
          by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (Fn:num->(term)list->term) /\
         (!(v:num->term) (p:form).
              (p:form) IN (s:form->bool) /\
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (v:num->term)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (v:num->term)
                  (p:form))
         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (p:num)
             ((MAP:(term->term)->(term)list->(term)list)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               ((terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                (s:form->bool)),
                (Fn:num->(term)list->term),
                (\(p:num) (zs:(term)list).
                     !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                         (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                         (terms:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         (s:form->bool)) /\
                         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                         (Fn:num->(term)list->term) /\
                         (!(v:num->term) (p:form).
                              (p:form) IN (s:form->bool) /\
                              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  (p:form))
                         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (p:num)
                             (zs:(term)list)))
              (v:num->term))
             (args:(term)list))) =
        ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
         (Fn:num->(term)list->term) /\
         (!(v:num->term) (q:form).
              (q:form) IN (s:form->bool) /\
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (v:num->term)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  (v:num->term)
                  (q:form))
         ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (p:num)
             ((MAP:(term->term)->(term)list->(term)list)
              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (v:num->term))
             (args:(term)list))) [17]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),16;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),17;
      !(x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
          (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (!(v:num->term) (p:form).
                    (p:form) IN (s:form->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (p:form))
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      (s:form->bool)),
                      (Fn:num->(term)list->term),
                      (\(p:num) (zs:(term)list).
                           !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               (s:form->bool)) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (!(v:num->term) (p:form).
                                    (p:form) IN (s:form->bool) /\
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        (v:num->term)
                                        (p:form))
                               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (p:num)
                                   (zs:(term)list)))
                    (v:num->term))
                   (args:(term)list)))
          (x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               (Fn:num->(term)list->term) /\
               (!(v:num->term) (q:form).
                    (q:form) IN (s:form->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (q:form))
               ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (p:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term))
                   (args:(term)list)))
          (x:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC
  (parse_term
     "C:(term->bool)#((num->((term)list->term))#(num->((term)list->bool)))"))),4;
      (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (p:form).
                (p:form) IN (s:form->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (p:form))
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (s:form->bool)),
                  (Fn:num->(term)list->term),
                  (\(p:num) (zs:(term)list).
                       !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           (s:form->bool)) /\
                           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (Fn:num->(term)list->term) /\
                           (!(v:num->term) (p:form).
                                (p:form) IN (s:form->bool) /\
                                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    (p:form))
                           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (p:num)
                               (zs:(term)list)))
                (v:num->term))
               (args:(term)list))) =
      (\(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (q:form).
                (q:form) IN (s:form->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (q:form))
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term))
               (args:(term)list))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),18;
      (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (p:form).
                (p:form) IN (s:form->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (p:form))
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (s:form->bool)),
                  (Fn:num->(term)list->term),
                  (\(p:num) (zs:(term)list).
                       !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           (s:form->bool)) /\
                           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (Fn:num->(term)list->term) /\
                           (!(v:num->term) (p:form).
                                (p:form) IN (s:form->bool) /\
                                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    (p:form))
                           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (p:num)
                               (zs:(term)list)))
                (v:num->term))
               (args:(term)list))) =
      (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (q:form).
                (q:form) IN (s:form->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (q:form))
           ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (p:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term))
               (args:(term)list))) [20]
        by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),19;
      (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      (s:form->bool))
      (v:num->term)
      ((Atom:num->(term)list->form) (p:num) (args:(term)list)) =
      (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (q:form).
                (q:form) IN (s:form->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (q:form))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((Atom:num->(term)list->form) (p:num) (args:(term)list))) [21]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds; iminmodel; Pred_DEF; Fun_DEF]),20;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST_ALL_TAC),21;
    !(q:num) (l:(term)list).
        (p:form) = (Atom:num->(term)list->form) (q:num) (l:(term)list)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (s:form->bool))
            (v:num->term)
            (p:form) =
            (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) /\
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                 (Fn:num->(term)list->term) /\
                 (!(v:num->term) (q:form).
                      (q:form) IN (s:form->bool) /\
                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          (q:form))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     (p:form)) [22]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "args:term list"]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ATOM; LEFT_IMP_EXISTS_THM]),22;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let IMINMODEL_MODEL = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> !v p. p IN s /\ (!x. v(x) IN terms(functions(IMAGE interp s)))
             ==> holds (iminmodel(IMAGE interp s)) v (interp p)`,
  ("@binding:Logic/prolog.ml:631:4:IMINMODEL_MODEL:0", {miz|parameter s be (form->bool)->bool;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool))
==> (!(v:num->term) (p:form->bool).
         (p:form->bool) IN (s:(form->bool)->bool) /\
         (!(x:num).
              (v:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             ((interp:(form->bool)->form) (p:form->bool))) [1]
proof
  assume !(cl:form->bool).
             (cl:form->bool) IN (s:(form->bool)->bool)
             ==> (definite:(form->bool)->bool) (cl:form->bool) [2];
  !(cl:form->bool).
      (cl:form->bool) IN (s:(form->bool)->bool)
      ==> (!(v:num->term).
               (!(x:num).
                    (v:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((interp:(form->bool)->form) (cl:form->bool))) [3]
  proof
    let cl be form->bool;
    (cl:form->bool) IN (s:(form->bool)->bool)
    ==> (!(v:num->term).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 ((interp:(form->bool)->form) (cl:form->bool))) [4]
    proof
      assume (cl:form->bool) IN (s:(form->bool)->bool) [5];
      (definite:(form->bool)->bool) (cl:form->bool) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,5;
      (definite:(form->bool)->bool) (cl:form->bool)
      ==> (!(v:num->term).
               (!(x:num).
                    (v:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((interp:(form->bool)->form) (cl:form->bool))) [7]
      proof
        assume (definite:(form->bool)->bool) (cl:form->bool) [8];
        (horn:(form->bool)->bool) (cl:form->bool) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),2,5,8;
        (horn:(form->bool)->bool) (cl:form->bool)
        ==> (!(v:num->term).
                 (!(x:num).
                      (v:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     ((interp:(form->bool)->form) (cl:form->bool))) [10]
        proof
          assume (horn:(form->bool)->bool) (cl:form->bool) [11];
          !(asm:(form)list) (c:form).
              (conclusion:(form->bool)->form) (cl:form->bool) =
              (c:form)
              ==> (hypotheses:(form->bool)->(form)list) (cl:form->bool) =
                  (asm:(form)list)
              ==> (ALL:(form->bool)->(form)list->bool)
                  (atom:form->bool)
                  (asm:(form)list) /\
                  (if (definite:(form->bool)->bool) (cl:form->bool)
                   then (atom:form->bool) (c:form)
                   else (c:form) = (False:form)) /\
                  (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                       (v:num->term).
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       (v:num->term)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       (v:num->term)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        (asm:(form)list)
                       (c:form)))
              ==> (!(v:num->term).
                       (!(x:num).
                            (v:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))))
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           ((interp:(form->bool)->form)
                           (cl:form->bool))) [12]
          proof
            let asm be (form)list;
            let c be form;
            assume (conclusion:(form->bool)->form) (cl:form->bool) =
                   (c:form) [13];
            assume (hypotheses:(form->bool)->(form)list) (cl:form->bool) =
                   (asm:(form)list) [14];
            (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                 (v:num->term).
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  (asm:(form)list)
                 (c:form)))
            ==> (atom:form->bool) (c:form)
            ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                (asm:(form)list)
            ==> (!(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))))
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool))) [15]
            proof
              assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                         (v:num->term).
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool)) =
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ((ITLIST:(form->form->form)->(form)list->form->form)
                          ((-->):form->form->form)
                          (asm:(form)list)
                         (c:form)) [16];
              assume (atom:form->bool) (c:form) [17];
              assume (ALL:(form->bool)->(form)list->bool)
                     (atom:form->bool)
                     (asm:(form)list) [18];
              !(v:num->term).
                  (!(x:num).
                       (v:num->term) (x:num) IN
                       (terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      ((ITLIST:(form->form->form)->(form)list->form->form)
                       ((-->):form->form->form)
                       (asm:(form)list)
                      (c:form)) [19]
              proof
                let v be num->term;
                (!(x:num).
                     (v:num->term) (x:num) IN
                     (terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))))
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term)
                    ((ITLIST:(form->form->form)->(form)list->form->form)
                     ((-->):form->form->form)
                     (asm:(form)list)
                    (c:form)) [20]
                proof
                  assume !(x:num).
                             (v:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) [21];
                  (ALL:(form->bool)->(form)list->bool)
                  ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                  (v:num->term))
                  (asm:(form)list)
                  ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))) /\
                           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                           (Fn:num->(term)list->term) /\
                           (!(v:num->term) (q:form).
                                (q:form) IN
                                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                                (s:(form->bool)->bool) /\
                                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                (v:num->term)
                                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    (q:form))
                           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               (c:form)) [22]
                  proof
                    assume (ALL:(form->bool)->(form)list->bool)
                           ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term))
                           (asm:(form)list) [23];
                    !(p:form).
                        (MEM:form->(form)list->bool) (p:form)
                        (asm:(form)list) /\
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (p:form)
                        ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (terms:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))) /\
                                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (Fn:num->(term)list->term) /\
                                 (!(v:num->term) (p:form).
                                      (p:form) IN
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (s:(form->bool)->bool) /\
                                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                          (v:num->term)
                                          (p:form))
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (p:form)) [24]
                    proof
                      let p be form;
                      (MEM:form->(form)list->bool) (p:form)
                      (asm:(form)list)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool)))
                          (v:num->term)
                          (p:form)
                      ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (!(v:num->term) (p:form).
                                    (p:form) IN
                                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                    (s:(form->bool)->bool) /\
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        (v:num->term)
                                        (p:form))
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (p:form)) [25]
                      proof
                        assume (MEM:form->(form)list->bool) (p:form)
                               (asm:(form)list) [26];
                        (atom:form->bool) (p:form) [27]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ALL_MEM]),2,5,8,11,14,13,18,17,16,21,23,26;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "atom p")
  (fun th -> REWRITE_TAC [MATCH_MP IMINMODEL_MINIMAL th])),2,5,8,11,14,13,18,17,16,21,23,26,27;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2,5,8,11,14,13,18,17,16,21,23,25;
                    !(x:form).
                        (MEM:form->(form)list->bool) (x:form)
                        (asm:(form)list) /\
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (x:form)
                        ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                 (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (terms:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))) /\
                                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                 (Fn:num->(term)list->term) /\
                                 (!(v:num->term) (p:form).
                                      (p:form) IN
                                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                      (interp:(form->bool)->form)
                                      (s:(form->bool)->bool) /\
                                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                          (v:num->term)
                                          (p:form))
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (x:form)) [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:form")),2,5,8,11,14,13,18,17,16,21,23,24;
                    (!(x:form).
                         (MEM:form->(form)list->bool) (x:form)
                         (asm:(form)list) /\
                         (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         (x:form)
                         ==> (\(c:form).
                                  !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                      (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                      (terms:(num#num->bool)->term->bool)
                                      ((functions:(form->bool)->num#num->bool)
                                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                       (interp:(form->bool)->form)
                                      (s:(form->bool)->bool))) /\
                                      (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                      (Fn:num->(term)list->term) /\
                                      (!(v:num->term) (p:form).
                                           (p:form) IN
                                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                           (interp:(form->bool)->form)
                                           (s:(form->bool)->bool) /\
                                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                           (v:num->term)
                                           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                               (v:num->term)
                                               (p:form))
                                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                          (v:num->term)
                                          (c:form))
                             (x:form)) /\
                    (ALL:(form->bool)->(form)list->bool)
                    ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                    (v:num->term))
                    (asm:(form)list) [29]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),2,5,8,11,14,13,18,17,16,21,23,28;
                    ?(P:form->bool).
                        (!(x:form).
                             (MEM:form->(form)list->bool) (x:form)
                             (asm:(form)list) /\
                             (P:form->bool) (x:form)
                             ==> (\(c:form).
                                      !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                                          (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                          (terms:(num#num->bool)->term->bool)
                                          ((functions:(form->bool)->num#num->bool)
                                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                           (interp:(form->bool)->form)
                                          (s:(form->bool)->bool))) /\
                                          (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                                          (Fn:num->(term)list->term) /\
                                          (!(v:num->term) (p:form).
                                               (p:form) IN
                                               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                               (interp:(form->bool)->form)
                                               (s:(form->bool)->bool) /\
                                               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                               (v:num->term)
                                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                                   (v:num->term)
                                                   (p:form))
                                          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                              (v:num->term)
                                              (c:form))
                                 (x:form)) /\
                        (ALL:(form->bool)->(form)list->bool)
                        (P:form->bool)
                        (asm:(form)list) [30]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "holds (iminmodel (IMAGE interp s)) v"))),2,5,8,11,14,13,18,17,16,21,23,29;
                    (ALL:(form->bool)->(form)list->bool)
                    (\(c:form).
                         !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (!(v:num->term) (p:form).
                                  (p:form) IN
                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                  (s:(form->bool)->bool) /\
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      (p:form))
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form))
                    (asm:(form)list) [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),2,5,8,11,14,13,18,17,16,21,23,30;
                    !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                        (ALL:(form->bool)->(form)list->bool)
                        (\(c:form).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (!(v:num->term) (p:form).
                                  (p:form) IN
                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                  (s:(form->bool)->bool) /\
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      (p:form))
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form))
                        (asm:(form)list)
                        ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))) /\
                            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                            (Fn:num->(term)list->term) /\
                            (!(v:num->term) (q:form).
                                 (q:form) IN
                                 (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                 (s:(form->bool)->bool) /\
                                 (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (q:form))
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [32]
                    proof
                      let C be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                      (!(v:num->term) (q:form).
                           (q:form) IN
                           (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                           (s:(form->bool)->bool) /\
                           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           (v:num->term)
                           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               (q:form))
                      ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (Fn:num->(term)list->term)
                      ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                          (terms:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool)))
                      ==> (ALL:(form->bool)->(form)list->bool)
                          (\(c:form).
                               (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) /\
                               (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) /\
                               (!(v:num->term) (p:form).
                                    (p:form) IN
                                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                    (s:(form->bool)->bool) /\
                                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                    (v:num->term)
                                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                        (v:num->term)
                                        (p:form))
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (c:form))
                          (asm:(form)list)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          (c:form) [33]
                      proof
                        assume !(v:num->term) (q:form).
                                   (q:form) IN
                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                   (s:(form->bool)->bool) /\
                                   (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term)
                                       (q:form) [34];
                        assume (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (Fn:num->(term)list->term) [35];
                        assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                               (terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))) [36];
                        (interp:(form->bool)->form) (cl:form->bool) IN
                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                        (s:(form->bool)->bool) [37]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_IMAGE]),2,5,8,11,14,13,18,17,16,21,23,36,35,34;
                        (interp:(form->bool)->form) (cl:form->bool) IN
                        (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                        (s:(form->bool)->bool) /\
                        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term) [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation; Dom_DEF]),2,5,8,11,14,13,18,17,16,21,23,36,35,34,37;
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        ((interp:(form->bool)->form) (cl:form->bool)) [39]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,5,8,11,14,13,18,17,16,21,23,36,35,34,38;
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        ((ITLIST:(form->form->form)->(form)list->form->form)
                         ((-->):form->form->form)
                         (asm:(form)list)
                        (c:form)) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th])),2,5,8,11,14,13,18,17,16,21,23,36,35,34,39;
                        (?(p:form).
                             (MEM:form->(form)list->bool) (p:form)
                             (asm:(form)list) /\
                             ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (p:form)) \/
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (c:form)
                        ==> (!(x:form).
                                 (MEM:form->(form)list->bool) (x:form)
                                 (asm:(form)list)
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (x:form))
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [41]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,5,8,11,14,13,18,17,16,21,23,36,35,34;
                        (?(p:form).
                             (MEM:form->(form)list->bool) (p:form)
                             (asm:(form)list) /\
                             ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                              (v:num->term)
                              (p:form)) \/
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (c:form)
                        ==> (ALL:(form->bool)->(form)list->bool)
                            (\(c:form).
                                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form))
                            (asm:(form)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [42]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,5,8,11,14,13,18,17,16,21,23,36,35,34,41;
                        (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        ((ITLIST:(form->form->form)->(form)list->form->form)
                         ((-->):form->form->form)
                         (asm:(form)list)
                        (c:form))
                        ==> (ALL:(form->bool)->(form)list->bool)
                            (\(c:form).
                                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form))
                            (asm:(form)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,5,8,11,14,13,18,17,16,21,23,36,35,34,42;
                        (ALL:(form->bool)->(form)list->bool)
                        (\(c:form).
                             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             (c:form))
                        (asm:(form)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (c:form) [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds C (v:num->term) (ITLIST (-->) asm c)") MP_TAC),2,5,8,11,14,13,18,17,16,21,23,36,35,34,40,43;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,5,8,11,14,13,18,17,16,21,23,36,35,34,44;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),2,5,8,11,14,13,18,17,16,21,23,33;
                    (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                         (ALL:(form->bool)->(form)list->bool)
                         (\(c:form).
                              (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                              (terms:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                               (interp:(form->bool)->form)
                              (s:(form->bool)->bool))) /\
                              (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                              (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                              (Fn:num->(term)list->term) /\
                              (!(v:num->term) (p:form).
                                   (p:form) IN
                                   (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                   (s:(form->bool)->bool) /\
                                   (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                   (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                       (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                       (v:num->term)
                                       (p:form))
                              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  (c:form))
                         (asm:(form)list))
                    ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (!(v:num->term) (q:form).
                                  (q:form) IN
                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                  (s:(form->bool)->bool) /\
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      (q:form))
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form)) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),2,5,8,11,14,13,18,17,16,21,23,32;
                    (ALL:(form->bool)->(form)list->bool)
                    (\(c:form).
                         !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (!(v:num->term) (p:form).
                                  (p:form) IN
                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                  (s:(form->bool)->bool) /\
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      (p:form))
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form))
                    (asm:(form)list)
                    ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                             (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))) /\
                             (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                             (Fn:num->(term)list->term) /\
                             (!(v:num->term) (q:form).
                                  (q:form) IN
                                  (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                  (s:(form->bool)->bool) /\
                                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                  (v:num->term)
                                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                      (v:num->term)
                                      (q:form))
                             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                 (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                 (v:num->term)
                                 (c:form)) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORALL_ALL]),2,5,8,11,14,13,18,17,16,21,23,45;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (\\c. !C. (Dom C = terms (functions (IMAGE interp s))) /\\\n                 (Fun C = Fn) /\\\n                 (!v p. p IN (IMAGE interp s) /\\ valuation C v ==> holds C v p)\n                 ==> holds C v c) asm")
  MP_TAC),2,5,8,11,14,13,18,17,16,21,23,31,46;
                  (ALL:(form->bool)->(form)list->bool)
                  ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                  (v:num->term))
                  (asm:(form)list)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      (c:form) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IMINMODEL_MINIMAL]),2,5,8,11,14,13,18,17,16,21,22;
                  (ALL:(form->bool)->(form)list->bool)
                  (\(p:form).
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       (p:form))
                  (asm:(form)list)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      (c:form) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2,5,8,11,14,13,18,17,16,21,47;
                  (!(p:form).
                       (MEM:form->(form)list->bool) (p:form)
                       (asm:(form)list)
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           (p:form))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      (c:form) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),2,5,8,11,14,13,18,17,16,21,48;
                  (!(p:form).
                       ~((MEM:form->(form)list->bool) (p:form)
                         (asm:(form)list) /\
                         ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool)))
                          (v:num->term)
                          (p:form)))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      (c:form) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),2,5,8,11,14,13,18,17,16,21,49;
                  ~(?(p:form).
                        (MEM:form->(form)list->bool) (p:form)
                        (asm:(form)list) /\
                        ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         (p:form))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool)))
                      (v:num->term)
                      (c:form) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2,5,8,11,14,13,18,17,16,21,50;
                  (?(p:form).
                       (MEM:form->(form)list->bool) (p:form)
                       (asm:(form)list) /\
                       ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (p:form)) \/
                  (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  (c:form) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b")]),2,5,8,11,14,13,18,17,16,21,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,5,8,11,14,13,18,17,16,21,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,5,8,11,14,13,18,17,16,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,5,8,11,14,13,18,17,16,19;
            (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
            (asm:(form)list) /\
            (atom:form->bool) (c:form) /\
            (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                 (v:num->term).
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((interp:(form->bool)->form) (cl:form->bool)) =
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (v:num->term)
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  (asm:(form)list)
                 (c:form)))
            ==> (!(v:num->term).
                     (!(x:num).
                          (v:num->term) (x:num) IN
                          (terms:(num#num->bool)->term->bool)
                          ((functions:(form->bool)->num#num->bool)
                          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                           (interp:(form->bool)->form)
                          (s:(form->bool)->bool))))
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool)))
                         (v:num->term)
                         ((interp:(form->bool)->form) (cl:form->bool))) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,5,8,11,14,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,5,8,11,14,13,53;
          (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
          (if (definite:(form->bool)->bool) (cl:form->bool)
           then (atom:form->bool)
                ((conclusion:(form->bool)->form) (cl:form->bool))
           else (conclusion:(form->bool)->form) (cl:form->bool) =
                (False:form)) /\
          (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
               (v:num->term).
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((interp:(form->bool)->form) (cl:form->bool)) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
               ((conclusion:(form->bool)->form) (cl:form->bool))))
          ==> (!(v:num->term).
                   (!(x:num).
                        (v:num->term) (x:num) IN
                        (terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool))))
                   ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((interp:(form->bool)->form) (cl:form->bool))) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC
  [parse_term "asm = hypotheses cl"; parse_term "c = conclusion cl"]),2,5,8,11,12;
          !(v:num->term).
              (!(x:num).
                   (v:num->term) (x:num) IN
                   (terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))))
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  ((interp:(form->bool)->form) (cl:form->bool)) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),2,5,8,11,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),2,5,8,11,55;
        !(v:num->term).
            (!(x:num).
                 (v:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))))
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ((interp:(form->bool)->form) (cl:form->bool)) [56]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") ASSUME_TAC),2,5,8,9,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),2,5,8,56;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "definite cl") ASSUME_TAC),2,5,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),2,4;
  !(p:form->bool).
      (p:form->bool) IN (s:(form->bool)->bool)
      ==> (!(v:num->term).
               (!(x:num).
                    (v:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((interp:(form->bool)->form) (p:form->bool))) [57]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "cl:form->bool")),2,3;
  !(p:form->bool) (v:num->term).
      (p:form->bool) IN (s:(form->bool)->bool) /\
      (!(x:num).
           (v:num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((interp:(form->bool)->form) (p:form->bool)) [58]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2,57;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2,58;
|miz}));;

let IMINMODEL_INTERPRETATION = Miz3_inline.prove
 (`!s. interpretation(language s) (iminmodel s)`,
  ("@binding:Logic/prolog.ml:679:4:IMINMODEL_INTERPRETATION:0", {miz|!(s:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (s:form->bool)) [1]
proof
  let s be form->bool;
  !(f:num) (l:(term)list).
      (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
      (functions:(form->bool)->num#num->bool) (s:form->bool) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           (x:term) IN
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)))
      (l:(term)list)
      ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
          ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)),
           (Fn:num->(term)list->term),
           (\(p:num) (zs:(term)list).
                !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                    (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    (s:form->bool)) /\
                    (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (Fn:num->(term)list->term) /\
                    (!(v:num->term) (p:form).
                         (p:form) IN (s:form->bool) /\
                         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             (p:form))
                    ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (p:num)
                        (zs:(term)list)))
          (f:num)
          (l:(term)list) IN
          (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool)) [2]
  proof
    let f be num;
    let l be (term)list;
    (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
    (functions:(form->bool)->num#num->bool) (s:form->bool)
    ==> (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (x:term) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)))
        (l:(term)list)
    ==> (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
        ((terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)),
         (Fn:num->(term)list->term),
         (\(p:num) (zs:(term)list).
              !(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                  (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (s:form->bool)) /\
                  (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                  (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                  (Fn:num->(term)list->term) /\
                  (!(v:num->term) (p:form).
                       (p:form) IN (s:form->bool) /\
                       (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                       (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       (v:num->term)
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           (v:num->term)
                           (p:form))
                  ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                      (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (p:num)
                      (zs:(term)list)))
        (f:num)
        (l:(term)list) IN
        (terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool)) [3]
    proof
      assume (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) [4];
      (ALL:(term->bool)->(term)list->bool)
      ((terms:(num#num->bool)->term->bool)
      ((functions:(form->bool)->num#num->bool) (s:form->bool)))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [terms_RULES]),4;
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (x:term))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [Fun_DEF; IN]),4,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpretation; iminmodel; language; Dom_DEF]),2;
|miz}));;

let ibackchain_RULES,ibackchain_INDUCT,ibackchain_CASES =
   new_inductive_definition
    `!cl i ns. cl IN s /\ (!x. i(x) IN terms(functions(IMAGE interp s))) /\
               ALL2 (ibackchain s) ns (MAP (formsubst i) (hypotheses cl))
               ==> ibackchain s (ITLIST (+) ns 1)
                                (formsubst i (conclusion cl))`;;

let IBACKCHAIN_SOUND = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl))
   ==> !v n p. ibackchain s n p /\
               (!x. v(x) IN terms(functions(IMAGE interp s)))
               ==> holds (iminmodel(IMAGE interp s)) v p`,
  ("@binding:Logic/prolog.ml:693:4:IBACKCHAIN_SOUND:0", {miz|parameter s be (form->bool)->bool;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool))
==> (!(v:num->term) (n:num) (p:form).
         (ibackchain:((form->bool)->bool)->num->form->bool)
         (s:(form->bool)->bool)
         (n:num)
         (p:form) /\
         (!(x:num).
              (v:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))))
         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))
             (v:num->term)
             (p:form)) [1]
proof
  assume !(cl:form->bool).
             (cl:form->bool) IN (s:(form->bool)->bool)
             ==> (definite:(form->bool)->bool) (cl:form->bool) [2];
  !(v:num->term) (n:num) (p:form).
      (ibackchain:((form->bool)->bool)->num->form->bool)
      (s:(form->bool)->bool)
      (n:num)
      (p:form) /\
      (!(x:num).
           (v:num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          (p:form) [3]
  proof
    let v be num->term;
    !(ns:(num)list) (i:num->term) (cl:form->bool).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (LENGTH:(num)list->num) (ns:(num)list) =
        (LENGTH:(form)list->num)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (!(x:num).
                 (v:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [4]
    proof
      let ns be (num)list;
      let i be num->term;
      let cl be form->bool;
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (!(x:num).
                (v:num->term) (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               (p:form))
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (LENGTH:(num)list->num) (ns:(num)list) =
          (LENGTH:(form)list->num)
          ((MAP:(form->form)->(form)list->(form)list)
           ((formsubst:(num->term)->form->form) (i:num->term))
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (!(x:num).
               (i:num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))))
      ==> (cl:form->bool) IN (s:(form->bool)->bool)
      ==> (!(x:num).
               (v:num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool))) [5]
      proof
        assume (ALL:(form->bool)->(form)list->bool)
               (\(p:form).
                    (!(x:num).
                         (v:num->term) (x:num) IN
                         (terms:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term)
                        (p:form))
               ((MAP:(form->form)->(form)list->(form)list)
                ((formsubst:(num->term)->form->form) (i:num->term))
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) [6];
        assume (LENGTH:(num)list->num) (ns:(num)list) =
               (LENGTH:(form)list->num)
               ((MAP:(form->form)->(form)list->(form)list)
                ((formsubst:(num->term)->form->form) (i:num->term))
               ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) [7];
        assume !(x:num).
                   (i:num->term) (x:num) IN
                   (terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))) [8];
        assume (cl:form->bool) IN (s:(form->bool)->bool) [9];
        (!(x:num).
             (v:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [10]
        proof
          assume !(x:num).
                     (v:num->term) (x:num) IN
                     (terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))) [11];
          (horn:(form->bool)->bool) (cl:form->bool) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),2,9,8,7,6,11;
          (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
               (v:num->term).
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((interp:(form->bool)->form) (cl:form->bool)) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
               ((conclusion:(form->bool)->form) (cl:form->bool))))
          ==> (if (definite:(form->bool)->bool) (cl:form->bool)
               then (atom:form->bool)
                    ((conclusion:(form->bool)->form) (cl:form->bool))
               else (conclusion:(form->bool)->form) (cl:form->bool) =
                    (False:form))
          ==> (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
              ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
          ==> ((!(x:num).
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term) o
                     (i:num->term))
                    (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term) o
                    (i:num->term))
                   ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [13]
          proof
            assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                       (v:num->term).
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       (v:num->term)
                       ((interp:(form->bool)->form) (cl:form->bool)) =
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       (v:num->term)
                       ((ITLIST:(form->form->form)->(form)list->form->form)
                        ((-->):form->form->form)
                        ((hypotheses:(form->bool)->(form)list)
                        (cl:form->bool))
                       ((conclusion:(form->bool)->form)
                       (cl:form->bool))) [14];
            assume if (definite:(form->bool)->bool) (cl:form->bool)
                    then (atom:form->bool)
                        ((conclusion:(form->bool)->form)
                        (cl:form->bool))
                    else (conclusion:(form->bool)->form) (cl:form->bool) =
                        (False:form) [15];
            assume (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool)) [16];
            !(x:num).
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term) o
                 (i:num->term))
                (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) [17]
            proof
              let x be num;
              (i:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [language; FST]),2,9,8,7,6,11,16,15,14;
              (functions_term:term->num#num->bool)
              ((i:num->term) (x:num)) SUBSET
              (FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ==> (functions_term:term->num#num->bool)
                  ((i:num->term) (x:num)) SUBSET
                  (functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [language; FST]),2,9,8,7,6,11,16,15,14;
              (i:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))))
              ==> (functions_term:term->num#num->bool)
                  ((i:num->term) (x:num)) SUBSET
                  (functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP STUPID_CANONDOM_LEMMA))),2,9,8,7,6,11,16,15,14,19;
              (functions_term:term->num#num->bool)
              ((i:num->term) (x:num)) SUBSET
              (functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)) [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i(x:num) IN terms(FST(language(IMAGE interp s)))")
  MP_TAC),2,9,8,7,6,11,16,15,14,18,20;
              (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)),
               (predicates:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                  ((functions_term:term->num#num->bool)
                   ((i:num->term) (x:num)),
                   {})
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),2,9,8,7,6,11,16,15,14,21;
              (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                  ((functions_term:term->num#num->bool)
                   ((i:num->term) (x:num)),
                   {})
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),2,9,8,7,6,11,16,15,14,22;
              (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((functions_term:term->num#num->bool)
               ((i:num->term) (x:num)),
               {})
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "IMAGE interp s") IMINMODEL_INTERPRETATION)),2,9,8,7,6,11,16,15,14,23;
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term) [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valuation; iminmodel; Dom_DEF]),2,9,8,7,6,11,16,15,14;
              (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
              ((functions_term:term->num#num->bool)
               ((i:num->term) (x:num)),
               {})
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))) /\
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,8,7,6,11,16,15,14,24,25;
              ?(any:num#num->bool).
                  (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                  ((functions_term:term->num#num->bool)
                   ((i:num->term) (x:num)),
                   (any:num#num->bool))
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) /\
                  (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{}:(num#num)->bool")),2,9,8,7,6,11,16,15,14,26;
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((i:num->term) (x:num)) IN
              (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),2,9,8,7,6,11,16,15,14,27;
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((i:num->term) (x:num)) IN
              (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  ((i:num->term) (x:num)) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [iminmodel; Dom_DEF]),2,9,8,7,6,11,16,15,14;
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((i:num->term) (x:num)) IN
              (terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval(iminmodel (IMAGE interp s)) v (i(x:num)) IN\n                  Dom(iminmodel (IMAGE interp s))")
  MP_TAC),2,9,8,7,6,11,16,15,14,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),2,9,8,7,6,11,16,15,14,30;
            (!(x:form).
                 (MEM:form->(form)list->bool) (x:form)
                 ((hypotheses:(form->bool)->(form)list)
                 (cl:form->bool))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     ((formsubst:(num->term)->form->form) (i:num->term)
                     (x:form)))
            ==> ~(?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,9,8,7,11,16,15,14;
            (!(x:form).
                 (MEM:form->(form)list->bool) (x:form)
                 ((hypotheses:(form->bool)->(form)list)
                 (cl:form->bool))
                 ==> ((\(p:form).
                           (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool)))
                           (v:num->term)
                           (p:form)) o
                      (formsubst:(num->term)->form->form) (i:num->term))
                     (x:form))
            ==> ~(?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),2,9,8,7,11,16,15,14,31;
            (ALL:(form->bool)->(form)list->bool)
            ((\(p:form).
                  (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term)
                  (p:form)) o
             (formsubst:(num->term)->form->form) (i:num->term))
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
            ==> ~(?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,9,8,7,11,16,15,14,32;
            (ALL:(form->bool)->(form)list->bool)
            (\(p:form).
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
            ((MAP:(form->form)->(form)list->(form)list)
             ((formsubst:(num->term)->form->form) (i:num->term))
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
            ==> ~(?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),2,9,8,7,11,16,15,14,33;
            (ALL:(form->bool)->(form)list->bool)
            (\(p:form).
                 (!(x:num).
                      (v:num->term) (x:num) IN
                      (terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term)
                     (p:form))
            ((MAP:(form->form)->(form)list->(form)list)
             ((formsubst:(num->term)->form->form) (i:num->term))
            ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
            ==> ~(?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,9,8,7,11,16,15,14,34;
            ~(?(p:form).
                  (MEM:form->(form)list->bool) (p:form)
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool)) /\
                  ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "ALL\n       (\\p. (!x. v x IN terms (functions (IMAGE interp s)))\n            ==> holds (iminmodel (IMAGE interp s)) v p)\n       (MAP (formsubst i) (hypotheses cl))")),2,9,8,7,6,11,16,15,14,35;
            (!(x:num).
                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) o
                  (i:num->term))
                 (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))) /\
            ~(?(p:form).
                  (MEM:form->(form)list->bool) (p:form)
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool)) /\
                  ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((formsubst:(num->term)->form->form) (i:num->term)
                   (p:form))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,9,8,7,6,11,16,15,14,17,36;
            ((!(x:num).
                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term) o
                   (i:num->term))
                  (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       (v:num->term)
                       ((formsubst:(num->term)->form->form)
                        (i:num->term)
                       (p:form))) \/
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 ((formsubst:(num->term)->form->form) (i:num->term)
                 ((conclusion:(form->bool)->form) (cl:form->bool))))
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((conclusion:(form->bool)->form) (cl:form->bool))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ ~b ==> ((a ==> b \\/ c) ==> c)"))),2,9,8,7,6,11,16,15,14,37;
            ((!(x:num).
                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term) o
                   (i:num->term))
                  (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (?(p:form).
                      (MEM:form->(form)list->bool) (p:form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) /\
                      ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool)))
                       ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                        ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool)))
                        (v:num->term) o
                        (i:num->term))
                       (p:form)) \/
                 (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) o
                  (i:num->term))
                 ((conclusion:(form->bool)->form) (cl:form->bool)))
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((conclusion:(form->bool)->form) (cl:form->bool))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM HOLDS_FORMSUBST]),2,9,8,7,6,11,16,15,14,38;
            ((!(x:num).
                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term) o
                   (i:num->term))
                  (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool)))
                  (v:num->term) o
                  (i:num->term))
                 ((ITLIST:(form->form->form)->(form)list->form->form)
                  ((-->):form->form->form)
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool))
                 ((conclusion:(form->bool)->form) (cl:form->bool))))
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term)
                ((formsubst:(num->term)->form->form) (i:num->term)
                ((conclusion:(form->bool)->form) (cl:form->bool))) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),2,9,8,7,6,11,16,15,14,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,9,8,7,6,11,16,15,14,40;
          (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
          ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
          (if (definite:(form->bool)->bool) (cl:form->bool)
           then (atom:form->bool)
                ((conclusion:(form->bool)->form) (cl:form->bool))
           else (conclusion:(form->bool)->form) (cl:form->bool) =
                (False:form)) /\
          (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
               (v:num->term).
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((interp:(form->bool)->form) (cl:form->bool)) =
               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term)
               ((ITLIST:(form->form->form)->(form)list->form->form)
                ((-->):form->form->form)
                ((hypotheses:(form->bool)->(form)list) (cl:form->bool))
               ((conclusion:(form->bool)->form) (cl:form->bool))))
          ==> ((!(x:num).
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term) o
                     (i:num->term))
                    (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term) o
                    (i:num->term))
                   ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,9,8,7,6,11,13;
          (horn:(form->bool)->bool) (cl:form->bool)
          ==> ((!(x:num).
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term) o
                     (i:num->term))
                    (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term) o
                    (i:num->term))
                   ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),2,9,8,7,6,11,41;
          ((!(x:num).
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term) o
                 (i:num->term))
                (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term) o
                (i:num->term))
               ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),2,9,8,7,6,11,12,42;
          ((cl:form->bool) IN (s:(form->bool)->bool) /\
           (!(x:num).
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term) o
                 (i:num->term))
                (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool)))
                (v:num->term) o
                (i:num->term))
               ((interp:(form->bool)->form) (cl:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,9,8,7,6,11,43;
          (!(p:form->bool).
               (p:form->bool) IN (s:(form->bool)->bool) /\
               (!(x:num).
                    ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                     ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool)))
                     (v:num->term) o
                     (i:num->term))
                    (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool)))
                    (v:num->term) o
                    (i:num->term))
                   ((interp:(form->bool)->form) (p:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "cl:form->bool")))),2,9,8,7,6,11,44;
          (!(v:num->term) (p:form->bool).
               (p:form->bool) IN (s:(form->bool)->bool) /\
               (!(x:num).
                    (v:num->term) (x:num) IN
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool)))
                   (v:num->term)
                   ((interp:(form->bool)->form) (p:form->bool)))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool)))
              (v:num->term)
              ((formsubst:(num->term)->form->form) (i:num->term)
              ((conclusion:(form->bool)->form) (cl:form->bool))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "termval (iminmodel (IMAGE interp s)) (v:num->term) o (i:num->term)")))),2,9,8,7,6,11,45;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP IMINMODEL_MODEL))),2,9,8,7,6,11,46;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),2,9,8,7,6,10;
      (cl:form->bool) IN (s:(form->bool)->bool) /\
      (!(x:num).
           (i:num->term) (x:num) IN
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool)))) /\
      (LENGTH:(num)list->num) (ns:(num)list) =
      (LENGTH:(form)list->num)
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
      (ALL:(form->bool)->(form)list->bool)
      (\(p:form).
           (!(x:num).
                (v:num->term) (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               (p:form))
      ((MAP:(form->form)->(form)list->(form)list)
       ((formsubst:(num->term)->form->form) (i:num->term))
      ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
      ==> (!(x:num).
               (v:num->term) (x:num) IN
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool)))
          (v:num->term)
          ((formsubst:(num->term)->form->form) (i:num->term)
          ((conclusion:(form->bool)->form) (cl:form->bool))) [47]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),2,47;
    !(cl:form->bool) (i:num->term) (ns:(num)list).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (LENGTH:(num)list->num) (ns:(num)list) =
        (LENGTH:(form)list->num)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool))) /\
        (ALL:(form->bool)->(form)list->bool)
        (\(p:form).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (!(x:num).
                 (v:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [48] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "cl:form->bool";
  parse_term "i:num->term";
  parse_term "ns:num list"]),2,4;
    !(cl:form->bool) (i:num->term) (ns:(num)list).
        (cl:form->bool) IN (s:(form->bool)->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool)))) /\
        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
        (\(n:num) (p:form).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
        (ns:(num)list)
        ((MAP:(form->form)->(form)list->(form)list)
         ((formsubst:(num->term)->form->form) (i:num->term))
        ((hypotheses:(form->bool)->(form)list) (cl:form->bool)))
        ==> (!(x:num).
                 (v:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            ((formsubst:(num->term)->form->form) (i:num->term)
            ((conclusion:(form->bool)->form) (cl:form->bool))) [49]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL2_TRIV]),2,48;
    !(n:num) (p:form).
        (ibackchain:((form->bool)->bool)->num->form->bool)
        (s:(form->bool)->bool)
        (n:num)
        (p:form)
        ==> (!(x:num).
                 (v:num->term) (x:num) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool)))
            (v:num->term)
            (p:form) [50]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC ibackchain_INDUCT),2,49;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),2,50;
qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),2,3;
|miz}));;

let IBACKCHAIN_COMPLETE = Miz3_inline.prove
 (`(!cl. cl IN s ==> definite(cl)) /\
   atom(p) /\
   (!v. (!x. v(x) IN terms(functions(IMAGE interp s)))
        ==> holds (iminmodel (IMAGE interp s)) v p)
   ==> ?n. ibackchain s n p`,
  ("@binding:Logic/prolog.ml:738:4:IBACKCHAIN_COMPLETE:0", {miz|parameter s be (form->bool)->bool;
parameter p be form;
(!(cl:form->bool).
     (cl:form->bool) IN (s:(form->bool)->bool)
     ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
(atom:form->bool) (p:form) /\
(!(v:num->term).
     (!(x:num).
          (v:num->term) (x:num) IN
          (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))))
     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
         ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
          (interp:(form->bool)->form)
         (s:(form->bool)->bool)))
         (v:num->term)
         (p:form))
==> (?(n:num).
         (ibackchain:((form->bool)->bool)->num->form->bool)
         (s:(form->bool)->bool)
         (n:num)
         (p:form)) [1]
proof
  (!(cl:form->bool).
       (cl:form->bool) IN (s:(form->bool)->bool)
       ==> (definite:(form->bool)->bool) (cl:form->bool))
  ==> (atom:form->bool) (p:form) /\
      (!(v:num->term).
           (!(x:num).
                (v:num->term) (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool)))
               (v:num->term)
               (p:form))
  ==> (?(n:num).
           (ibackchain:((form->bool)->bool)->num->form->bool)
           (s:(form->bool)->bool)
           (n:num)
           (p:form)) [2]
  proof
    assume !(cl:form->bool).
               (cl:form->bool) IN (s:(form->bool)->bool)
               ==> (definite:(form->bool)->bool) (cl:form->bool) [3];
    (atom:form->bool) (p:form)
    ==> (!(v:num->term).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form))
    ==> (?(n:num).
             (ibackchain:((form->bool)->bool)->num->form->bool)
             (s:(form->bool)->bool)
             (n:num)
             (p:form)) [4]
    proof
      assume (atom:form->bool) (p:form) [5];
      !(x:num).
          (V:num->term) (x:num) IN
          (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool)
          ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
           (interp:(form->bool)->form)
          (s:(form->bool)->bool))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [terms_RULES; IN]),3,5;
      !(P:num).
          (?(l:(term)list).
               (p:form) =
               (Atom:num->(term)list->form) (P:num) (l:(term)list))
          ==> ((!(v:num->term) (q:form).
                    (q:form) IN
                    (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                    (s:(form->bool)->bool) /\
                    (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((terms:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (ibackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        (q:form))
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))),
                    (Fn:num->(term)list->term),
                    (\(p:num) (tms:(term)list).
                         ?(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((Atom:num->(term)list->form) (p:num)
                             (tms:(term)list))))
                   (V:num->term)
                   (p:form))
          ==> (?(n:num).
                   (ibackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   (p:form)) [7]
      proof
        let P be num;
        !(tms:(term)list).
            (atom:form->bool)
            ((Atom:num->(term)list->form) (P:num) (tms:(term)list))
            ==> ((!(v:num->term) (q:form).
                      (q:form) IN
                      (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                      (s:(form->bool)->bool) /\
                      (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          (q:form))
                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     ((terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                     (V:num->term)
                     ((Atom:num->(term)list->form) (P:num)
                     (tms:(term)list)))
            ==> (?(n:num).
                     (ibackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     ((Atom:num->(term)list->form) (P:num)
                     (tms:(term)list))) [8]
        proof
          let tms be (term)list;
          assume (atom:form->bool)
                 ((Atom:num->(term)list->form) (P:num)
                 (tms:(term)list)) [9];
          !(n:num).
              (ibackchain:((form->bool)->bool)->num->form->bool)
              (s:(form->bool)->bool)
              (n:num)
              ((Atom:num->(term)list->form) (P:num)
              ((MAP:(term->term)->(term)list->(term)list)
               ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
               (V:num->term))
              (tms:(term)list))) =
              (ibackchain:((form->bool)->bool)->num->form->bool)
              (s:(form->bool)->bool)
              (n:num)
              ((Atom:num->(term)list->form) (P:num) (tms:(term)list)) [10]
          proof
            let n be num;
            !(t:term).
                (MEM:term->(term)list->bool) (t:term) (tms:(term)list)
                ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (V:num->term)
                    (t:term) =
                    (t:term) [11]
            proof
              let t be term;
              (MEM:term->(term)list->bool) (t:term) (tms:(term)list)
              ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                  ((terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (V:num->term)
                  (t:term) =
                  (t:term) [12]
              proof
                assume (MEM:term->(term)list->bool) (t:term)
                       (tms:(term)list) [13];
                (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list)))) =
                (Fn:num->(term)list->term) [14]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,9,13;
                !(t:term).
                    (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (V:num->term)
                    (t:term) =
                    (t:term) [15]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),3,9,13,14;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,9,13,15;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,9,12;
            !(x:term).
                (MEM:term->(term)list->bool) (x:term) (tms:(term)list)
                ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (V:num->term)
                    (x:term) =
                    (x:term) [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,9,11;
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term).
                 (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (tms:(term)list).
                       ?(n:num).
                           (ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((Atom:num->(term)list->form) (p:num)
                           (tms:(term)list))))
                 (V:num->term)
                 (x:term) =
                 (x:term))
            (tms:(term)list) [17]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM; GSYM EX_MEM]),3,9,16;
            (MAP:(term->term)->(term)list->(term)list)
            ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
             ((terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool)
              ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
              (s:(form->bool)->bool))),
              (Fn:num->(term)list->term),
              (\(p:num) (tms:(term)list).
                   ?(n:num).
                       (ibackchain:((form->bool)->bool)->num->form->bool)
                       (s:(form->bool)->bool)
                       (n:num)
                       ((Atom:num->(term)list->form) (p:num)
                       (tms:(term)list))))
            (V:num->term))
            (tms:(term)list) =
            (tms:(term)list) [18]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MAP_EQ_DEGEN),3,9,17;
            (Atom:num->(term)list->form) (P:num)
            ((MAP:(term->term)->(term)list->(term)list)
             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))),
               (Fn:num->(term)list->term),
               (\(p:num) (tms:(term)list).
                    ?(n:num).
                        (ibackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool)
                        (n:num)
                        ((Atom:num->(term)list->form) (p:num)
                        (tms:(term)list))))
             (V:num->term))
            (tms:(term)list)) =
            (Atom:num->(term)list->form) (P:num) (tms:(term)list) [19]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,18;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,19;
          (\(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (tms:(term)list).
                       ?(n:num).
                           (ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((Atom:num->(term)list->form) (p:num)
                           (tms:(term)list))))
                (V:num->term))
               (tms:(term)list)))) =
          (\(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num) (tms:(term)list))) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ABS_TAC),3,9,10;
          (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (tms:(term)list).
                       ?(n:num).
                           (ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((Atom:num->(term)list->form) (p:num)
                           (tms:(term)list))))
                (V:num->term))
               (tms:(term)list)))) =
          (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num) (tms:(term)list))) [21]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),3,9,20;
          !(v:num->term) (q:form).
              (q:form) IN
              (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
              (s:(form->bool)->bool) /\
              (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
              ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool)
               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
               (s:(form->bool)->bool))),
               (Fn:num->(term)list->term),
               (\(p:num) (tms:(term)list).
                    ?(n:num).
                        (ibackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool)
                        (n:num)
                        ((Atom:num->(term)list->form) (p:num)
                        (tms:(term)list))))
              (v:num->term)
              ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (v:num->term)
                  (q:form) [22]
          proof
            let v be num->term;
            let q be form;
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))),
             (Fn:num->(term)list->term),
             (\(p:num) (tms:(term)list).
                  ?(n:num).
                      (ibackchain:((form->bool)->bool)->num->form->bool)
                      (s:(form->bool)->bool)
                      (n:num)
                      ((Atom:num->(term)list->form) (p:num)
                      (tms:(term)list))))
            (v:num->term)
            ==> (?(x:form->bool).
                     (q:form) =
                     (interp:(form->bool)->form) (x:form->bool) /\
                     (x:form->bool) IN (s:(form->bool)->bool))
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
                (v:num->term)
                (q:form) [23]
            proof
              assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                     ((terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))))
                     (v:num->term) [24];
              !(cl:form->bool).
                  (cl:form->bool) IN (s:(form->bool)->bool)
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((interp:(form->bool)->form) (cl:form->bool)) [25]
              proof
                let cl be form->bool;
                assume (cl:form->bool) IN (s:(form->bool)->bool) [26];
                (horn:(form->bool)->bool) (cl:form->bool) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [DEFINITE_IMP_HORN]),3,9,24,26;
                (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                     (v:num->term).
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((interp:(form->bool)->form) (cl:form->bool)) =
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((-->):form->form->form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                     ((conclusion:(form->bool)->form) (cl:form->bool))))
                ==> (if (definite:(form->bool)->bool) (cl:form->bool)
                     then (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool))
                     else (conclusion:(form->bool)->form)
                          (cl:form->bool) =
                          (False:form))
                ==> (ALL:(form->bool)->(form)list->bool)
                    (atom:form->bool)
                    ((hypotheses:(form->bool)->(form)list)
                    (cl:form->bool))
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    ((interp:(form->bool)->form) (cl:form->bool)) [28]
                proof
                  assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                             (v:num->term).
                             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ((interp:(form->bool)->form)
                             (cl:form->bool)) =
                             (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             ((ITLIST:(form->form->form)->(form)list->form->form)
                              ((-->):form->form->form)
                              ((hypotheses:(form->bool)->(form)list)
                              (cl:form->bool))
                             ((conclusion:(form->bool)->form)
                             (cl:form->bool))) [29];
                  assume if (definite:(form->bool)->bool)
                            (cl:form->bool)
                          then (atom:form->bool)
                              ((conclusion:(form->bool)->form)
                              (cl:form->bool))
                          else (conclusion:(form->bool)->form)
                              (cl:form->bool) =
                              (False:form) [30];
                  assume (ALL:(form->bool)->(form)list->bool)
                         (atom:form->bool)
                         ((hypotheses:(form->bool)->(form)list)
                         (cl:form->bool)) [31];
                  !(gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                      (terms:(num#num->bool)->term->bool)
                      ((functions:(form->bool)->num#num->bool)
                      ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                       (interp:(form->bool)->form)
                      (s:(form->bool)->bool))),
                      (Fn:num->(term)list->term),
                      (\(p:num) (tms:(term)list).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (p:num)
                               (tms:(term)list))) =
                      (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      ==> (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                               (v:num->term).
                               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ((interp:(form->bool)->form)
                               (cl:form->bool)) =
                               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ((ITLIST:(form->form->form)->(form)list->form->form)
                                ((-->):form->form->form)
                                ((hypotheses:(form->bool)->(form)list)
                                (cl:form->bool))
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool))))
                      ==> (if (definite:(form->bool)->bool)
                              (cl:form->bool)
                           then (atom:form->bool)
                                ((conclusion:(form->bool)->form)
                                (cl:form->bool))
                           else (conclusion:(form->bool)->form)
                                (cl:form->bool) =
                                (False:form))
                      ==> (ALL:(form->bool)->(form)list->bool)
                          (atom:form->bool)
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                      ==> (cl:form->bool) IN (s:(form->bool)->bool)
                      ==> (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                          (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                      ==> (ALL:(form->bool)->(form)list->bool)
                          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [32]
                  proof
                    let gbmod be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
                    assume (terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))) =
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [33];
                    assume !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                               (v:num->term).
                               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ((interp:(form->bool)->form)
                               (cl:form->bool)) =
                               (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                               (v:num->term)
                               ((ITLIST:(form->form->form)->(form)list->form->form)
                                ((-->):form->form->form)
                                ((hypotheses:(form->bool)->(form)list)
                                (cl:form->bool))
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool))) [34];
                    assume if (definite:(form->bool)->bool)
                              (cl:form->bool)
                            then (atom:form->bool)
                                ((conclusion:(form->bool)->form)
                                (cl:form->bool))
                            else (conclusion:(form->bool)->form)
                                (cl:form->bool) =
                                (False:form) [35];
                    assume (ALL:(form->bool)->(form)list->bool)
                           (atom:form->bool)
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool)) [36];
                    assume (cl:form->bool) IN (s:(form->bool)->bool) [37];
                    assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                           (v:num->term) [38];
                    !(p':form) (q:num) (l:(term)list).
                        (p':form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                   ((terms:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                    (s:(form->bool)->bool))),
                                    (Fn:num->(term)list->term),
                                    (\(p:num) (tms:(term)list).
                                         ?(n:num).
                                             (ibackchain:((form->bool)->bool)->num->form->bool)
                                             (s:(form->bool)->bool)
                                             (n:num)
                                             ((Atom:num->(term)list->form)
                                              (p:num)
                                             (tms:(term)list))))
                                  (v:num->term))
                                 (l:(term)list)))) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termsubst:(num->term)->term->term)
                                  (v:num->term))
                                 (l:(term)list)))) [39]
                    proof
                      let p' be form;
                      let q be num;
                      let l be (term)list;
                      (p':form) =
                      (Atom:num->(term)list->form) (q:num)
                      (l:(term)list)
                      ==> (?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (q:num)
                               ((MAP:(term->term)->(term)list->(term)list)
                                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                 ((terms:(num#num->bool)->term->bool)
                                  ((functions:(form->bool)->num#num->bool)
                                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                   (interp:(form->bool)->form)
                                  (s:(form->bool)->bool))),
                                  (Fn:num->(term)list->term),
                                  (\(p:num) (tms:(term)list).
                                       ?(n:num).
                                           (ibackchain:((form->bool)->bool)->num->form->bool)
                                           (s:(form->bool)->bool)
                                           (n:num)
                                           ((Atom:num->(term)list->form)
                                            (p:num)
                                           (tms:(term)list))))
                                (v:num->term))
                               (l:(term)list)))) =
                          (?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((Atom:num->(term)list->form) (q:num)
                               ((MAP:(term->term)->(term)list->(term)list)
                                ((termsubst:(num->term)->term->term)
                                (v:num->term))
                               (l:(term)list)))) [40]
                      proof
                        assume (p':form) =
                               (Atom:num->(term)list->form) (q:num)
                               (l:(term)list) [41];
                        !(n:num).
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (q:num)
                            ((MAP:(term->term)->(term)list->(term)list)
                             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                              ((terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list))))
                             (v:num->term))
                            (l:(term)list))) =
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (q:num)
                            ((MAP:(term->term)->(term)list->(term)list)
                             ((termsubst:(num->term)->term->term)
                             (v:num->term))
                            (l:(term)list))) [42]
                        proof
                          let n be num;
                          !(t:term).
                              (MEM:term->(term)list->bool) (t:term)
                              (l:(term)list)
                              ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((terms:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (ibackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                  (v:num->term)
                                  (t:term) =
                                  (termsubst:(num->term)->term->term)
                                  (v:num->term)
                                  (t:term) [43]
                          proof
                            let t be term;
                            (MEM:term->(term)list->bool) (t:term)
                            (l:(term)list)
                            ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                ((terms:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool))),
                                 (Fn:num->(term)list->term),
                                 (\(p:num) (tms:(term)list).
                                      ?(n:num).
                                          (ibackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((Atom:num->(term)list->form)
                                           (p:num)
                                          (tms:(term)list))))
                                (v:num->term)
                                (t:term) =
                                (termsubst:(num->term)->term->term)
                                (v:num->term)
                                (t:term) [44]
                            proof
                              assume (MEM:term->(term)list->bool) (t:term)
                                     (l:(term)list) [45];
                              (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                              ((terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list)))) =
                              (Fn:num->(term)list->term) [46]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Fun_DEF]),3,9,38,37,36,35,34,33,41,45;
                              !(v:num->term) (t:term).
                                  (termsubst:(num->term)->term->term)
                                  (v:num->term)
                                  (t:term) =
                                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((terms:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (ibackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                  (v:num->term)
                                  (t:term) [47]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TERMSUBST_TERMVAL),3,9,38,37,36,35,34,33,41,45,46;
                              !(t:term).
                                  (termsubst:(num->term)->term->term)
                                  (v:num->term)
                                  (t:term) =
                                  (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((terms:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (ibackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                  (v:num->term)
                                  (t:term) [48]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->term"), (parse_term "v:num->term"))),3,9,38,37,36,35,34,33,41,45,47;
                              (termsubst:(num->term)->term->term)
                              (v:num->term)
                              (t:term) =
                              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                              ((terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list))))
                              (v:num->term)
                              (t:term) [49]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "t:term"), (parse_term "t:term"))),3,9,38,37,36,35,34,33,41,45,48;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),3,9,38,37,36,35,34,33,41,45,49;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,9,38,37,36,35,34,33,41,44;
                          !(x:term).
                              (MEM:term->(term)list->bool) (x:term)
                              (l:(term)list)
                              ==> (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                  ((terms:(num#num->bool)->term->bool)
                                   ((functions:(form->bool)->num#num->bool)
                                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                    (interp:(form->bool)->form)
                                   (s:(form->bool)->bool))),
                                   (Fn:num->(term)list->term),
                                   (\(p:num) (tms:(term)list).
                                        ?(n:num).
                                            (ibackchain:((form->bool)->bool)->num->form->bool)
                                            (s:(form->bool)->bool)
                                            (n:num)
                                            ((Atom:num->(term)list->form)
                                             (p:num)
                                            (tms:(term)list))))
                                  (v:num->term)
                                  (x:term) =
                                  (termsubst:(num->term)->term->term)
                                  (v:num->term)
                                  (x:term) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),3,9,38,37,36,35,34,33,41,43;
                          (ALL:(term->bool)->(term)list->bool)
                          (\(x:term).
                               (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                               ((terms:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (s:(form->bool)->bool))),
                                (Fn:num->(term)list->term),
                                (\(p:num) (tms:(term)list).
                                     ?(n:num).
                                         (ibackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool)
                                         (n:num)
                                         ((Atom:num->(term)list->form)
                                          (p:num)
                                         (tms:(term)list))))
                               (v:num->term)
                               (x:term) =
                               (termsubst:(num->term)->term->term)
                               (v:num->term)
                               (x:term))
                          (l:(term)list) [51]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,9,38,37,36,35,34,33,41,50;
                          (MAP:(term->term)->(term)list->(term)list)
                          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                           ((terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))),
                            (Fn:num->(term)list->term),
                            (\(p:num) (tms:(term)list).
                                 ?(n:num).
                                     (ibackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (p:num)
                                     (tms:(term)list))))
                          (v:num->term))
                          (l:(term)list) =
                          (MAP:(term->term)->(term)list->(term)list)
                          ((termsubst:(num->term)->term->term)
                          (v:num->term))
                          (l:(term)list) [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MAP_EQ),3,9,38,37,36,35,34,33,41,51;
                          (Atom:num->(term)list->form) (q:num)
                          ((MAP:(term->term)->(term)list->(term)list)
                           ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                            ((terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))),
                             (Fn:num->(term)list->term),
                             (\(p:num) (tms:(term)list).
                                  ?(n:num).
                                      (ibackchain:((form->bool)->bool)->num->form->bool)
                                      (s:(form->bool)->bool)
                                      (n:num)
                                      ((Atom:num->(term)list->form)
                                       (p:num)
                                      (tms:(term)list))))
                           (v:num->term))
                          (l:(term)list)) =
                          (Atom:num->(term)list->form) (q:num)
                          ((MAP:(term->term)->(term)list->(term)list)
                           ((termsubst:(num->term)->term->term)
                           (v:num->term))
                          (l:(term)list)) [53]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,52;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,53;
                        (\(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((Atom:num->(term)list->form) (q:num)
                             ((MAP:(term->term)->(term)list->(term)list)
                              ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                               ((terms:(num#num->bool)->term->bool)
                                ((functions:(form->bool)->num#num->bool)
                                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                 (interp:(form->bool)->form)
                                (s:(form->bool)->bool))),
                                (Fn:num->(term)list->term),
                                (\(p:num) (tms:(term)list).
                                     ?(n:num).
                                         (ibackchain:((form->bool)->bool)->num->form->bool)
                                         (s:(form->bool)->bool)
                                         (n:num)
                                         ((Atom:num->(term)list->form)
                                          (p:num)
                                         (tms:(term)list))))
                              (v:num->term))
                             (l:(term)list)))) =
                        (\(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((Atom:num->(term)list->form) (q:num)
                             ((MAP:(term->term)->(term)list->(term)list)
                              ((termsubst:(num->term)->term->term)
                              (v:num->term))
                             (l:(term)list)))) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),3,9,38,37,36,35,34,33,41,42;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),3,9,38,37,36,35,34,33,41,54;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,9,38,37,36,35,34,33,40;
                    !(p:form) (q:num) (l:(term)list).
                        (p:form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                                   ((terms:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                     (interp:(form->bool)->form)
                                    (s:(form->bool)->bool))),
                                    (Fn:num->(term)list->term),
                                    (\(p:num) (tms:(term)list).
                                         ?(n:num).
                                             (ibackchain:((form->bool)->bool)->num->form->bool)
                                             (s:(form->bool)->bool)
                                             (n:num)
                                             ((Atom:num->(term)list->form)
                                              (p:num)
                                             (tms:(term)list))))
                                  (v:num->term))
                                 (l:(term)list)))) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (q:num)
                                 ((MAP:(term->term)->(term)list->(term)list)
                                  ((termsubst:(num->term)->term->term)
                                  (v:num->term))
                                 (l:(term)list)))) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,9,38,37,36,35,34,33,39;
                    !(p:form) (q:num) (l:(term)list).
                        (p:form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (Pred:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->bool)
                            ((terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))),
                             (Fn:num->(term)list->term),
                             (\(p:num) (tms:(term)list).
                                  ?(n:num).
                                      (ibackchain:((form->bool)->bool)->num->form->bool)
                                      (s:(form->bool)->bool)
                                      (n:num)
                                      ((Atom:num->(term)list->form)
                                       (p:num)
                                      (tms:(term)list))))
                            (q:num)
                            ((MAP:(term->term)->(term)list->(term)list)
                             ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                              ((terms:(num#num->bool)->term->bool)
                               ((functions:(form->bool)->num#num->bool)
                               ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                (interp:(form->bool)->form)
                               (s:(form->bool)->bool))),
                               (Fn:num->(term)list->term),
                               (\(p:num) (tms:(term)list).
                                    ?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((Atom:num->(term)list->form)
                                         (p:num)
                                        (tms:(term)list))))
                             (v:num->term))
                            (l:(term)list)) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 ((Atom:num->(term)list->form) (q:num)
                                 (l:(term)list)))) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF; formsubst]),3,9,38,37,36,35,34,33,55;
                    !(p:form) (q:num) (l:(term)list).
                        (p:form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            ((terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool))),
                             (Fn:num->(term)list->term),
                             (\(p:num) (tms:(term)list).
                                  ?(n:num).
                                      (ibackchain:((form->bool)->bool)->num->form->bool)
                                      (s:(form->bool)->bool)
                                      (n:num)
                                      ((Atom:num->(term)list->form)
                                       (p:num)
                                      (tms:(term)list))))
                            (v:num->term)
                            ((Atom:num->(term)list->form) (q:num)
                            (l:(term)list)) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 ((Atom:num->(term)list->form) (q:num)
                                 (l:(term)list)))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),3,9,38,37,36,35,34,33,56;
                    !(p:form) (q:num) (l:(term)list).
                        (p:form) =
                        (Atom:num->(term)list->form) (q:num)
                        (l:(term)list)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            ((Atom:num->(term)list->form) (q:num)
                            (l:(term)list)) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 ((Atom:num->(term)list->form) (q:num)
                                 (l:(term)list)))) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,9,38,37,36,35,34,33,57;
                    !(p:form).
                        (atom:form->bool) (p:form)
                        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                            (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                            (v:num->term)
                            (p:form) =
                            (?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 (p:form))) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ATOM; LEFT_IMP_EXISTS_THM]),3,9,38,37,36,35,34,33,58;
                    (!(p:form).
                         (atom:form->bool) (p:form)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             (p:form) =
                             (?(n:num).
                                  (ibackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((formsubst:(num->term)->form->form)
                                   (v:num->term)
                                  (p:form))))
                    ==> (ALL:(form->bool)->(form)list->bool)
                        ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term))
                        ((hypotheses:(form->bool)->(form)list)
                        (cl:form->bool))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        ((conclusion:(form->bool)->form)
                        (cl:form->bool)) [60]
                    proof
                      assume !(p:form).
                                 (atom:form->bool) (p:form)
                                 ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                     (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                     (v:num->term)
                                     (p:form) =
                                     (?(n:num).
                                          (ibackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((formsubst:(num->term)->form->form)
                                           (v:num->term)
                                          (p:form))) [61];
                      (definite:(form->bool)->bool) (cl:form->bool)
                      ==> (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool))
                      ==> (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [62]
                      proof
                        assume (definite:(form->bool)->bool)
                               (cl:form->bool) [63];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,9,38,37,36,34,33,61,63;
                      ~(definite:(form->bool)->bool) (cl:form->bool)
                      ==> (conclusion:(form->bool)->form)
                          (cl:form->bool) =
                          (False:form)
                      ==> (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [64]
                      proof
                        assume ~(definite:(form->bool)->bool)
                                (cl:form->bool) [65];
                        (conclusion:(form->bool)->form) (cl:form->bool) =
                        (False:form)
                        ==> (atom:form->bool)
                            ((conclusion:(form->bool)->form)
                            (cl:form->bool)) [66]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,9,38,37,36,34,33,61,65;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),3,9,38,37,36,34,33,61,65,66;
                      (if (definite:(form->bool)->bool) (cl:form->bool)
                       then (atom:form->bool)
                            ((conclusion:(form->bool)->form)
                            (cl:form->bool))
                       else (conclusion:(form->bool)->form)
                            (cl:form->bool) =
                            (False:form))
                      ==> (atom:form->bool)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,9,38,37,36,34,33,61,62,64;
                      (atom:form->bool)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_cond concl)))),3,9,38,37,36,35,34,33,61,67;
                      (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) =
                      (?(n:num).
                           (ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((formsubst:(num->term)->form->form)
                            (v:num->term)
                           ((conclusion:(form->bool)->form)
                           (cl:form->bool)))) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,9,38,37,36,35,34,33,61,68;
                      (!(x:form).
                           (MEM:form->(form)list->bool) (x:form)
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool))
                           ==> (atom:form->bool) (x:form))
                      ==> (!(x:form).
                               (MEM:form->(form)list->bool) (x:form)
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))
                               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                                   (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                                   (v:num->term)
                                   (x:form)) =
                          (!(x:form).
                               (MEM:form->(form)list->bool) (x:form)
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))
                               ==> (?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (x:form)))) [70]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,9,38,37,35,34,33,61;
                      (ALL:(form->bool)->(form)list->bool)
                      (atom:form->bool)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (ALL:(form->bool)->(form)list->bool)
                          ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool)) =
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM ALL_MEM]),3,9,38,37,35,34,33,61,70;
                      (ALL:(form->bool)->(form)list->bool)
                      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) =
                      (ALL:(form->bool)->(form)list->bool)
                      (\(p:form).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               (p:form)))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool)) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL atom (hypotheses cl)")),3,9,38,37,36,35,34,33,61,71;
                      (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                      ((ibackchain:((form->bool)->bool)->num->form->bool)
                      (s:(form->bool)->bool))
                      []
                      [] [73] from REWRITE_TAC [ALL2];
                      ?(ns:(num)list).
                          (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                          ((ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool))
                          (ns:(num)list)
                          [] [74]
                        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "[]:num list")),73;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(p:form).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               (p:form)))
                      []
                      ==> (?(ns:(num)list).
                               (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                               ((ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool))
                               (ns:(num)list)
                               ((MAP:(form->form)->(form)list->(form)list)
                                ((formsubst:(num->term)->form->form)
                                (v:num->term))
                               [])) [75]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL; MAP]),74;
                      !(h:form) (t:(form)list).
                          ((ALL:(form->bool)->(form)list->bool)
                           (\(p:form).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (p:form)))
                           (t:(form)list)
                           ==> (?(ns:(num)list).
                                    (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                    ((ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool))
                                    (ns:(num)list)
                                    ((MAP:(form->form)->(form)list->(form)list)
                                     ((formsubst:(num->term)->form->form)
                                     (v:num->term))
                                    (t:(form)list))))
                          ==> (ALL:(form->bool)->(form)list->bool)
                              (\(p:form).
                                   ?(n:num).
                                       (ibackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool)
                                       (n:num)
                                       ((formsubst:(num->term)->form->form)
                                        (v:num->term)
                                       (p:form)))
                              ((CONS:form->(form)list->(form)list)
                               (h:form)
                              (t:(form)list))
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   ((CONS:form->(form)list->(form)list)
                                    (h:form)
                                   (t:(form)list)))) [76]
                      proof
                        let h be form;
                        let t be (form)list;
                        assume (ALL:(form->bool)->(form)list->bool)
                               (\(p:form).
                                    ?(n:num).
                                        (ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool)
                                        (n:num)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (p:form)))
                               (t:(form)list)
                               ==> (?(ns:(num)list).
                                        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                        ((ibackchain:((form->bool)->bool)->num->form->bool)
                                        (s:(form->bool)->bool))
                                        (ns:(num)list)
                                        ((MAP:(form->form)->(form)list->(form)list)
                                         ((formsubst:(num->term)->form->form)
                                         (v:num->term))
                                        (t:(form)list))) [77];
                        !(n:num).
                            (ALL:(form->bool)->(form)list->bool)
                            (\(p:form).
                                 ?(n:num).
                                     (ibackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((formsubst:(num->term)->form->form)
                                      (v:num->term)
                                     (p:form)))
                            (t:(form)list)
                            ==> (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((formsubst:(num->term)->form->form)
                                 (v:num->term)
                                (h:form))
                            ==> (?(ns:(num)list).
                                     (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                     ((ibackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool))
                                     (ns:(num)list)
                                     ((CONS:form->(form)list->(form)list)
                                      ((formsubst:(num->term)->form->form)
                                       (v:num->term)
                                      (h:form))
                                     ((MAP:(form->form)->(form)list->(form)list)
                                      ((formsubst:(num->term)->form->form)
                                      (v:num->term))
                                     (t:(form)list)))) [78]
                        proof
                          let n be num;
                          assume (ALL:(form->bool)->(form)list->bool)
                                 (\(p:form).
                                      ?(n:num).
                                          (ibackchain:((form->bool)->bool)->num->form->bool)
                                          (s:(form->bool)->bool)
                                          (n:num)
                                          ((formsubst:(num->term)->form->form)
                                           (v:num->term)
                                          (p:form)))
                                 (t:(form)list) [79];
                          assume (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 (h:form)) [80];
                          !(ns:(num)list).
                              (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                              ((ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool))
                              (ns:(num)list)
                              ((MAP:(form->form)->(form)list->(form)list)
                               ((formsubst:(num->term)->form->form)
                               (v:num->term))
                              (t:(form)list))
                              ==> (?(ns:(num)list).
                                       (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                       ((ibackchain:((form->bool)->bool)->num->form->bool)
                                       (s:(form->bool)->bool))
                                       (ns:(num)list)
                                       ((CONS:form->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                         (v:num->term)
                                        (h:form))
                                       ((MAP:(form->form)->(form)list->(form)list)
                                        ((formsubst:(num->term)->form->form)
                                        (v:num->term))
                                       (t:(form)list)))) [81]
                          proof
                            let ns be (num)list;
                            assume (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   (t:(form)list)) [82];
                            (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                            ((ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool))
                            ((CONS:num->(num)list->(num)list) (n:num)
                            (ns:(num)list))
                            ((CONS:form->(form)list->(form)list)
                             ((formsubst:(num->term)->form->form)
                              (v:num->term)
                             (h:form))
                            ((MAP:(form->form)->(form)list->(form)list)
                             ((formsubst:(num->term)->form->form)
                             (v:num->term))
                            (t:(form)list))) [83]
                              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ALL2]),80,79,82;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "CONS (n:num) ns")),80,79,82,83;
                          (?(ns:(num)list).
                               (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                               ((ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool))
                               (ns:(num)list)
                               ((MAP:(form->form)->(form)list->(form)list)
                                ((formsubst:(num->term)->form->form)
                                (v:num->term))
                               (t:(form)list)))
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((CONS:form->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (h:form))
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   (t:(form)list)))) [84]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),80,79,81;
                          ((ALL:(form->bool)->(form)list->bool)
                           (\(p:form).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (p:form)))
                           (t:(form)list)
                           ==> (?(ns:(num)list).
                                    (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                    ((ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool))
                                    (ns:(num)list)
                                    ((MAP:(form->form)->(form)list->(form)list)
                                     ((formsubst:(num->term)->form->form)
                                     (v:num->term))
                                    (t:(form)list))))
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((CONS:form->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (h:form))
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   (t:(form)list)))) [85]
                            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),80,79,84;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_imp)) concl)),77,80,79,85;
                        (?(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((formsubst:(num->term)->form->form)
                              (v:num->term)
                             (h:form))) /\
                        (ALL:(form->bool)->(form)list->bool)
                        (\(p:form).
                             ?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((formsubst:(num->term)->form->form)
                                  (v:num->term)
                                 (p:form)))
                        (t:(form)list)
                        ==> (?(ns:(num)list).
                                 (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                 ((ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool))
                                 (ns:(num)list)
                                 ((CONS:form->(form)list->(form)list)
                                  ((formsubst:(num->term)->form->form)
                                   (v:num->term)
                                  (h:form))
                                 ((MAP:(form->form)->(form)list->(form)list)
                                  ((formsubst:(num->term)->form->form)
                                  (v:num->term))
                                 (t:(form)list)))) [86]
                          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "n:num")) ASSUME_TAC)),77,78;
                      qed
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; MAP]),77,86;
                      !(l:(form)list).
                          (ALL:(form->bool)->(form)list->bool)
                          (\(p:form).
                               ?(n:num).
                                   (ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   (p:form)))
                          (l:(form)list)
                          ==> (?(ns:(num)list).
                                   (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                   ((ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool))
                                   (ns:(num)list)
                                   ((MAP:(form->form)->(form)list->(form)list)
                                    ((formsubst:(num->term)->form->form)
                                    (v:num->term))
                                   (l:(form)list))) [87]
                        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),75,76;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(p:form).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               (p:form)))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (?(ns:(num)list).
                               (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                               ((ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool))
                               (ns:(num)list)
                               ((MAP:(form->form)->(form)list->(form)list)
                                ((formsubst:(num->term)->form->form)
                                (v:num->term))
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool)))) [88]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "hypotheses cl"), (parse_term "l:form list"))),3,9,38,37,36,35,34,33,61,87;
                      !(ns:(num)list).
                          (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                          ((ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool))
                          (ns:(num)list)
                          ((MAP:(form->form)->(form)list->(form)list)
                           ((formsubst:(num->term)->form->form)
                           (v:num->term))
                          ((hypotheses:(form->bool)->(form)list)
                          (cl:form->bool)))
                          ==> (?(n:num).
                                   (ibackchain:((form->bool)->bool)->num->form->bool)
                                   (s:(form->bool)->bool)
                                   (n:num)
                                   ((formsubst:(num->term)->form->form)
                                    (v:num->term)
                                   ((conclusion:(form->bool)->form)
                                   (cl:form->bool)))) [89]
                      proof
                        let ns be (num)list;
                        assume (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                               ((ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool))
                               (ns:(num)list)
                               ((MAP:(form->form)->(form)list->(form)list)
                                ((formsubst:(num->term)->form->form)
                                (v:num->term))
                               ((hypotheses:(form->bool)->(form)list)
                               (cl:form->bool))) [90];
                        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                        ((terms:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (ibackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        ==> (!(x:num).
                                 (v:num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool)))) [91]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [valuation; Dom_DEF]),3,9,37,36,35,34,33,61,90;
                        (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                        (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        ==> (!(x:num).
                                 (v:num->term) (x:num) IN
                                 (terms:(num#num->bool)->term->bool)
                                 ((functions:(form->bool)->num#num->bool)
                                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                                  (interp:(form->bool)->form)
                                 (s:(form->bool)->bool)))) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "gbmod"),3,9,37,36,35,34,33,61,90,91;
                        !(x:num).
                            (v:num->term) (x:num) IN
                            (terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))) [93]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation gbmod (v:num->term)")),3,9,38,37,36,35,34,33,61,90,92;
                        (cl:form->bool) IN (s:(form->bool)->bool) /\
                        (!(x:num).
                             (v:num->term) (x:num) IN
                             (terms:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                              (interp:(form->bool)->form)
                             (s:(form->bool)->bool)))) /\
                        (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                        ((ibackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool))
                        (ns:(num)list)
                        ((MAP:(form->form)->(form)list->(form)list)
                         ((formsubst:(num->term)->form->form)
                         (v:num->term))
                        ((hypotheses:(form->bool)->(form)list)
                        (cl:form->bool))) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,38,37,36,35,34,33,61,90,93;
                        (ibackchain:((form->bool)->bool)->num->form->bool)
                        (s:(form->bool)->bool)
                        ((ITLIST:(num->num->num)->(num)list->num->num)
                         ((+):num->num->num)
                         (ns:(num)list)
                        1)
                        ((formsubst:(num->term)->form->form)
                         (v:num->term)
                        ((conclusion:(form->bool)->form)
                        (cl:form->bool))) [95]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ibackchain_RULES),3,9,38,37,36,35,34,33,61,90,94;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ITLIST (+) ns 1")),3,9,38,37,36,35,34,33,61,90,95;
                      (?(ns:(num)list).
                           (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                           ((ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool))
                           (ns:(num)list)
                           ((MAP:(form->form)->(form)list->(form)list)
                            ((formsubst:(num->term)->form->form)
                            (v:num->term))
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool))))
                      ==> (?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool)))) [96]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "ns:num list"))),3,9,38,37,36,35,34,33,61,89;
                      ((ALL:(form->bool)->(form)list->bool)
                       (\(p:form).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((formsubst:(num->term)->form->form)
                                 (v:num->term)
                                (p:form)))
                       ((hypotheses:(form->bool)->(form)list)
                       (cl:form->bool))
                       ==> (?(ns:(num)list).
                                (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                                ((ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool))
                                (ns:(num)list)
                                ((MAP:(form->form)->(form)list->(form)list)
                                 ((formsubst:(num->term)->form->form)
                                 (v:num->term))
                                ((hypotheses:(form->bool)->(form)list)
                                (cl:form->bool))))) /\
                      ((?(ns:(num)list).
                            (ALL2:(num->form->bool)->(num)list->(form)list->bool)
                            ((ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool))
                            (ns:(num)list)
                            ((MAP:(form->form)->(form)list->(form)list)
                             ((formsubst:(num->term)->form->form)
                             (v:num->term))
                            ((hypotheses:(form->bool)->(form)list)
                            (cl:form->bool))))
                       ==> (?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((formsubst:(num->term)->form->form)
                                 (v:num->term)
                                ((conclusion:(form->bool)->form)
                                (cl:form->bool))))) [97]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,9,38,37,36,35,34,33,61,88,96;
                      ?(b:bool).
                          ((ALL:(form->bool)->(form)list->bool)
                           (\(p:form).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    (p:form)))
                           ((hypotheses:(form->bool)->(form)list)
                           (cl:form->bool))
                           ==> (b:bool)) /\
                          ((b:bool)
                           ==> (?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((formsubst:(num->term)->form->form)
                                     (v:num->term)
                                    ((conclusion:(form->bool)->form)
                                    (cl:form->bool))))) [98]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "?ns. ALL2 (ibackchain s) ns (MAP (formsubst v) (hypotheses cl))")),3,9,38,37,36,35,34,33,61,97;
                      (ALL:(form->bool)->(form)list->bool)
                      (\(p:form).
                           ?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               (p:form)))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool)))) [99]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!b. (a ==> b) /\\ (b ==> c) ==> a ==> c"))),3,9,38,37,36,35,34,33,61,98;
                      (ALL:(form->bool)->(form)list->bool)
                      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (?(n:num).
                               (ibackchain:((form->bool)->bool)->num->form->bool)
                               (s:(form->bool)->bool)
                               (n:num)
                               ((formsubst:(num->term)->form->form)
                                (v:num->term)
                               ((conclusion:(form->bool)->form)
                               (cl:form->bool)))) [100] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "ALL (holds gbmod v) (hypotheses cl) <=>\n    ALL (\\p. ?n. ibackchain s n (formsubst v p)) (hypotheses cl)")
  SUBST1_TAC),3,9,38,37,36,35,34,33,61,72,99;
                      (ALL:(form->bool)->(form)list->bool)
                      ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                      (v:num->term))
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          (gbmod:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                          (v:num->term)
                          ((conclusion:(form->bool)->form)
                          (cl:form->bool)) [101] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds gbmod v (conclusion cl) <=>\n    ?n. ibackchain s n (formsubst v (conclusion cl))")
  SUBST1_TAC),3,9,38,37,36,35,34,33,61,69,100;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,9,38,37,36,35,34,33,61,101;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. atom p ==> (holds gbmod v p <=>\n                    ?n. ibackchain s n (formsubst v p))")
  ASSUME_TAC),3,9,38,37,36,35,34,33,59,60;
                  (ALL:(form->bool)->(form)list->bool)
                  ((holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))),
                    (Fn:num->(term)list->term),
                    (\(p:num) (tms:(term)list).
                         ?(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((Atom:num->(term)list->form) (p:num)
                             (tms:(term)list))))
                  (v:num->term))
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "gbmod = terms (functions (IMAGE interp s)),\n                      Fn,\n                      (\\p tms. ?n. ibackchain s n (Atom p tms))")),3,9,24,26,31,30,29,32;
                  (ALL:(form->bool)->(form)list->bool)
                  (\(p:form).
                       (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                       ((terms:(num#num->bool)->term->bool)
                        ((functions:(form->bool)->num#num->bool)
                        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                        (s:(form->bool)->bool))),
                        (Fn:num->(term)list->term),
                        (\(p:num) (tms:(term)list).
                             ?(n:num).
                                 (ibackchain:((form->bool)->bool)->num->form->bool)
                                 (s:(form->bool)->bool)
                                 (n:num)
                                 ((Atom:num->(term)list->form) (p:num)
                                 (tms:(term)list))))
                       (v:num->term)
                       (p:form))
                  ((hypotheses:(form->bool)->(form)list)
                  (cl:form->bool))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [103]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3,9,24,26,31,30,29,102;
                  (!(p:form).
                       (MEM:form->(form)list->bool) (p:form)
                       ((hypotheses:(form->bool)->(form)list)
                       (cl:form->bool))
                       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                           ((terms:(num#num->bool)->term->bool)
                            ((functions:(form->bool)->num#num->bool)
                            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                             (interp:(form->bool)->form)
                            (s:(form->bool)->bool))),
                            (Fn:num->(term)list->term),
                            (\(p:num) (tms:(term)list).
                                 ?(n:num).
                                     (ibackchain:((form->bool)->bool)->num->form->bool)
                                     (s:(form->bool)->bool)
                                     (n:num)
                                     ((Atom:num->(term)list->form)
                                      (p:num)
                                     (tms:(term)list))))
                           (v:num->term)
                           (p:form))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MEM]),3,9,24,26,31,30,29,103;
                  (!(p:form).
                       ~((MEM:form->(form)list->bool) (p:form)
                         ((hypotheses:(form->bool)->(form)list)
                         (cl:form->bool)) /\
                         ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                          ((terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                            (interp:(form->bool)->form)
                           (s:(form->bool)->bool))),
                           (Fn:num->(term)list->term),
                           (\(p:num) (tms:(term)list).
                                ?(n:num).
                                    (ibackchain:((form->bool)->bool)->num->form->bool)
                                    (s:(form->bool)->bool)
                                    (n:num)
                                    ((Atom:num->(term)list->form)
                                     (p:num)
                                    (tms:(term)list))))
                          (v:num->term)
                          (p:form)))
                  ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                      (v:num->term)
                      ((conclusion:(form->bool)->form) (cl:form->bool)) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ ~b) <=> a ==> b")]),3,9,24,26,31,30,29,104;
                  (?(p:form).
                       (MEM:form->(form)list->bool) (p:form)
                       ((hypotheses:(form->bool)->(form)list)
                       (cl:form->bool)) /\
                       ~(holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        ((terms:(num#num->bool)->term->bool)
                         ((functions:(form->bool)->num#num->bool)
                         ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                          (interp:(form->bool)->form)
                         (s:(form->bool)->bool))),
                         (Fn:num->(term)list->term),
                         (\(p:num) (tms:(term)list).
                              ?(n:num).
                                  (ibackchain:((form->bool)->bool)->num->form->bool)
                                  (s:(form->bool)->bool)
                                  (n:num)
                                  ((Atom:num->(term)list->form) (p:num)
                                  (tms:(term)list))))
                        (v:num->term)
                        (p:form)) \/
                  (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (v:num->term)
                  ((conclusion:(form->bool)->form) (cl:form->bool)) [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a \\/ b <=> ~a ==> b"); NOT_EXISTS_THM]),3,9,24,26,31,30,29,105;
                  (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                    (interp:(form->bool)->form)
                   (s:(form->bool)->bool))),
                   (Fn:num->(term)list->term),
                   (\(p:num) (tms:(term)list).
                        ?(n:num).
                            (ibackchain:((form->bool)->bool)->num->form->bool)
                            (s:(form->bool)->bool)
                            (n:num)
                            ((Atom:num->(term)list->form) (p:num)
                            (tms:(term)list))))
                  (v:num->term)
                  ((ITLIST:(form->form->form)->(form)list->form->form)
                   ((-->):form->form->form)
                   ((hypotheses:(form->bool)->(form)list)
                   (cl:form->bool))
                  ((conclusion:(form->bool)->form) (cl:form->bool))) [107]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ITLIST_IMP]),3,9,24,26,31,30,29,106;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,24,26,31,30,29,107;
                (ALL:(form->bool)->(form)list->bool) (atom:form->bool)
                ((hypotheses:(form->bool)->(form)list) (cl:form->bool)) /\
                (if (definite:(form->bool)->bool) (cl:form->bool)
                 then (atom:form->bool)
                      ((conclusion:(form->bool)->form) (cl:form->bool))
                 else (conclusion:(form->bool)->form) (cl:form->bool) =
                      (False:form)) /\
                (!(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
                     (v:num->term).
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((interp:(form->bool)->form) (cl:form->bool)) =
                     (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                     (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ((ITLIST:(form->form->form)->(form)list->form->form)
                      ((-->):form->form->form)
                      ((hypotheses:(form->bool)->(form)list)
                      (cl:form->bool))
                     ((conclusion:(form->bool)->form) (cl:form->bool))))
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    ((interp:(form->bool)->form) (cl:form->bool)) [108]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,9,24,26,28;
                (horn:(form->bool)->bool) (cl:form->bool)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    ((interp:(form->bool)->form) (cl:form->bool)) [109] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (INST_TYPE [((parse_type "term"), (parse_type "A"))]))
     (MATCH_MP HOLDS_HORN))),3,9,24,26,108;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "horn cl") MP_TAC),3,9,24,26,27,109;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "cl:form->bool")
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))),3,9,24,25;
            (?(x:form->bool).
                 (q:form) = (interp:(form->bool)->form) (x:form->bool) /\
                 (x:form->bool) IN (s:(form->bool)->bool)) /\
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))),
             (Fn:num->(term)list->term),
             (\(p:num) (tms:(term)list).
                  ?(n:num).
                      (ibackchain:((form->bool)->bool)->num->form->bool)
                      (s:(form->bool)->bool)
                      (n:num)
                      ((Atom:num->(term)list->form) (p:num)
                      (tms:(term)list))))
            (v:num->term)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
                (v:num->term)
                (q:form) [110]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),3,9,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE]),3,9,110;
          (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                 ((terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))),
                  (Fn:num->(term)list->term),
                  (\(p:num) (tms:(term)list).
                       ?(n:num).
                           (ibackchain:((form->bool)->bool)->num->form->bool)
                           (s:(form->bool)->bool)
                           (n:num)
                           ((Atom:num->(term)list->form) (p:num)
                           (tms:(term)list))))
                (V:num->term))
               (tms:(term)list)))) =
          (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               ((Atom:num->(term)list->form) (P:num) (tms:(term)list))) /\
          (!(v:num->term) (q:form).
               (q:form) IN
               (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
               (interp:(form->bool)->form)
               (s:(form->bool)->bool) /\
               (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               ((terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))),
                (Fn:num->(term)list->term),
                (\(p:num) (tms:(term)list).
                     ?(n:num).
                         (ibackchain:((form->bool)->bool)->num->form->bool)
                         (s:(form->bool)->bool)
                         (n:num)
                         ((Atom:num->(term)list->form) (p:num)
                         (tms:(term)list))))
               (v:num->term)
               ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                   ((terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))),
                    (Fn:num->(term)list->term),
                    (\(p:num) (tms:(term)list).
                         ?(n:num).
                             (ibackchain:((form->bool)->bool)->num->form->bool)
                             (s:(form->bool)->bool)
                             (n:num)
                             ((Atom:num->(term)list->form) (p:num)
                             (tms:(term)list))))
                   (v:num->term)
                   (q:form)) [111]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),3,9,21,22;
          ((!(v:num->term) (q:form).
                (q:form) IN
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (s:(form->bool)->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    ((terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                      (interp:(form->bool)->form)
                     (s:(form->bool)->bool))),
                     (Fn:num->(term)list->term),
                     (\(p:num) (tms:(term)list).
                          ?(n:num).
                              (ibackchain:((form->bool)->bool)->num->form->bool)
                              (s:(form->bool)->bool)
                              (n:num)
                              ((Atom:num->(term)list->form) (p:num)
                              (tms:(term)list))))
                    (v:num->term)
                    (q:form))
           ==> (?(n:num).
                    (ibackchain:((form->bool)->bool)->num->form->bool)
                    (s:(form->bool)->bool)
                    (n:num)
                    ((Atom:num->(term)list->form) (P:num)
                    ((MAP:(term->term)->(term)list->(term)list)
                     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                      ((terms:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                        (interp:(form->bool)->form)
                       (s:(form->bool)->bool))),
                       (Fn:num->(term)list->term),
                       (\(p:num) (tms:(term)list).
                            ?(n:num).
                                (ibackchain:((form->bool)->bool)->num->form->bool)
                                (s:(form->bool)->bool)
                                (n:num)
                                ((Atom:num->(term)list->form) (p:num)
                                (tms:(term)list))))
                     (V:num->term))
                    (tms:(term)list)))))
          ==> (?(n:num).
                   (ibackchain:((form->bool)->bool)->num->form->bool)
                   (s:(form->bool)->bool)
                   (n:num)
                   ((Atom:num->(term)list->form) (P:num)
                   (tms:(term)list))) [112]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b <=> c) /\\ a ==> (a ==> b) ==> c"))),3,9,111;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [holds; Pred_DEF]),3,9,112;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "tms:term list") SUBST_ALL_TAC)),3,5,8;
      ((!(v:num->term) (q:form).
            (q:form) IN
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (s:(form->bool)->bool) /\
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))),
             (Fn:num->(term)list->term),
             (\(p:num) (tms:(term)list).
                  ?(n:num).
                      (ibackchain:((form->bool)->bool)->num->form->bool)
                      (s:(form->bool)->bool)
                      (n:num)
                      ((Atom:num->(term)list->form) (p:num)
                      (tms:(term)list))))
            (v:num->term)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
                (v:num->term)
                (q:form))
       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))),
            (Fn:num->(term)list->term),
            (\(p:num) (tms:(term)list).
                 ?(n:num).
                     (ibackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     ((Atom:num->(term)list->form) (p:num)
                     (tms:(term)list))))
           (V:num->term)
           (p:form))
      ==> (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [113] by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)
     (GEN_REWRITE_RULE I [ATOM]))),3,5,7;
      ((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
       ((terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool)
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool))),
        (Fn:num->(term)list->term),
        (\(p:num) (tms:(term)list).
             ?(n:num).
                 (ibackchain:((form->bool)->bool)->num->form->bool)
                 (s:(form->bool)->bool)
                 (n:num)
                 ((Atom:num->(term)list->form) (p:num)
                 (tms:(term)list)))) =
       (terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool)
       ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
        (interp:(form->bool)->form)
       (s:(form->bool)->bool))) /\
       (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
       ((terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool)
        ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
         (interp:(form->bool)->form)
        (s:(form->bool)->bool))),
        (Fn:num->(term)list->term),
        (\(p:num) (tms:(term)list).
             ?(n:num).
                 (ibackchain:((form->bool)->bool)->num->form->bool)
                 (s:(form->bool)->bool)
                 (n:num)
                 ((Atom:num->(term)list->form) (p:num)
                 (tms:(term)list)))) =
       (Fn:num->(term)list->term) /\
       (!(v:num->term) (q:form).
            (q:form) IN
            (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
            (s:(form->bool)->bool) /\
            (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool)
             ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
              (interp:(form->bool)->form)
             (s:(form->bool)->bool))),
             (Fn:num->(term)list->term),
             (\(p:num) (tms:(term)list).
                  ?(n:num).
                      (ibackchain:((form->bool)->bool)->num->form->bool)
                      (s:(form->bool)->bool)
                      (n:num)
                      ((Atom:num->(term)list->form) (p:num)
                      (tms:(term)list))))
            (v:num->term)
            ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool))),
                 (Fn:num->(term)list->term),
                 (\(p:num) (tms:(term)list).
                      ?(n:num).
                          (ibackchain:((form->bool)->bool)->num->form->bool)
                          (s:(form->bool)->bool)
                          (n:num)
                          ((Atom:num->(term)list->form) (p:num)
                          (tms:(term)list))))
                (v:num->term)
                (q:form))
       ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))),
            (Fn:num->(term)list->term),
            (\(p:num) (tms:(term)list).
                 ?(n:num).
                     (ibackchain:((form->bool)->bool)->num->form->bool)
                     (s:(form->bool)->bool)
                     (n:num)
                     ((Atom:num->(term)list->form) (p:num)
                     (tms:(term)list))))
           (V:num->term)
           (p:form))
      ==> (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [114]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF]),3,5,113;
      (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool)
           ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
            (interp:(form->bool)->form)
           (s:(form->bool)->bool))) /\
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           (Fn:num->(term)list->term) /\
           (!(v:num->term) (q:form).
                (q:form) IN
                (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                (interp:(form->bool)->form)
                (s:(form->bool)->bool) /\
                (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (v:num->term)
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (v:num->term)
                    (q:form))
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (V:num->term)
               (p:form))
      ==> (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [115]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "terms(functions(IMAGE interp s)),Fn,\n    (\\p tms. ?n. ibackchain s n (Atom p tms))")))),3,5,114;
      ((!(x:num).
            (V:num->term) (x:num) IN
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool)
            ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
             (interp:(form->bool)->form)
            (s:(form->bool)->bool))))
       ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))) /\
                (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                (Fn:num->(term)list->term) /\
                (!(v:num->term) (q:form).
                     (q:form) IN
                     (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                     (s:(form->bool)->bool) /\
                     (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                     (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                     (v:num->term)
                     ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         (q:form))
                ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                    (V:num->term)
                    (p:form)))
      ==> (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [116]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),3,5,6,115;
      (!(v:num->term).
           (!(x:num).
                (v:num->term) (x:num) IN
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                 (interp:(form->bool)->form)
                (s:(form->bool)->bool))))
           ==> (!(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                    (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (terms:(num#num->bool)->term->bool)
                    ((functions:(form->bool)->num#num->bool)
                    ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                     (interp:(form->bool)->form)
                    (s:(form->bool)->bool))) /\
                    (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                    (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                    (Fn:num->(term)list->term) /\
                    (!(v:num->term) (q:form).
                         (q:form) IN
                         (IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                         (interp:(form->bool)->form)
                         (s:(form->bool)->bool) /\
                         (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
                         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                         (v:num->term)
                         ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                             (v:num->term)
                             (q:form))
                    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                        (v:num->term)
                        (p:form)))
      ==> (?(n:num).
               (ibackchain:((form->bool)->bool)->num->form->bool)
               (s:(form->bool)->bool)
               (n:num)
               (p:form)) [117]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "V")))),3,5,116;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP IMINMODEL_MINIMAL th])),3,5,117;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let IBACKCHAIN_MINIMAL = Miz3_inline.prove
 (`!s p. (!cl. cl IN s ==> definite cl) /\ atom p
         ==> ((!v. (!x. v(x) IN terms(functions(IMAGE interp s)))
                   ==> holds (iminmodel(IMAGE interp s)) v p) <=>
              ?n. ibackchain s n p)`,
  ("@binding:Logic/prolog.ml:822:4:IBACKCHAIN_MINIMAL:0", {miz|!(s:(form->bool)->bool) (p:form).
    (!(cl:form->bool).
         (cl:form->bool) IN (s:(form->bool)->bool)
         ==> (definite:(form->bool)->bool) (cl:form->bool)) /\
    (atom:form->bool) (p:form)
    ==> (!(v:num->term).
             (!(x:num).
                  (v:num->term) (x:num) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                   (interp:(form->bool)->form)
                  (s:(form->bool)->bool))))
             ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((iminmodel:(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 ((IMAGE:((form->bool)->form)->((form->bool)->bool)->form->bool)
                  (interp:(form->bool)->form)
                 (s:(form->bool)->bool)))
                 (v:num->term)
                 (p:form)) =
        (?(n:num).
             (ibackchain:((form->bool)->bool)->num->form->bool)
             (s:(form->bool)->bool)
             (n:num)
             (p:form)) [1] by MESON_TAC [IBACKCHAIN_SOUND; IBACKCHAIN_COMPLETE];
|miz}));;

(* ========================================================================= *)
(* First order logic with equality.                                          *)
(* ========================================================================= *)

parse_as_infix("===",(18,"right"));;

(* ------------------------------------------------------------------------- *)
(* Convenient shorthand for equality predicate.                              *)
(* ------------------------------------------------------------------------- *)

let Equal_DEF = new_definition
  `s === t = Atom 0 [s; t]`;;

(* ------------------------------------------------------------------------- *)
(* Universal closure.                                                        *)
(* ------------------------------------------------------------------------- *)

let uclose = new_definition
  `uclose p = ITLIST (!!) (list_of_set(FV p)) p`;;

(* ------------------------------------------------------------------------- *)
(* Definition of normal model.                                               *)
(* ------------------------------------------------------------------------- *)

let normal = new_definition
  `normal fns M <=>
        !s t v. valuation(M) v /\
                s IN terms fns /\
                t IN terms fns
                ==> (holds M v (s === t) <=> (termval M v s = termval M v t))`;;

(* ------------------------------------------------------------------------- *)
(* Equality "axioms" for functions and predicates.                           *)
(* ------------------------------------------------------------------------- *)

let Varpairs_DEF = new_recursive_definition num_RECURSION
  `(Varpairs 0 = []) /\
   (Varpairs (SUC n) = CONS (V(2 * n),V(2 * n + 1)) (Varpairs n))`;;

let Eqaxiom_Func = new_definition
  `Eqaxiom_Func (f,n) =
     uclose (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True
             --> Fn f (MAP FST (Varpairs n)) === Fn f (MAP SND (Varpairs n)))`;;

let Eqaxiom_Pred = new_definition
  `Eqaxiom_Pred (p,n) =
     uclose (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs n)) True
             --> (Atom p (MAP FST (Varpairs n))
                  <-> Atom p (MAP SND (Varpairs n))))`;;

let Eqaxioms_DEF = new_definition
  `Eqaxioms L = { (!! 0 (V 0 === V 0)) } UNION
                { (!!0 (!!1 (!!2
                        (V 0 === V 1 --> (V 2 === V 1 --> V 0 === V 2))))) } UNION
                { Eqaxiom_Func fa | fa IN (FST L) } UNION
                { Eqaxiom_Pred pa | pa IN (SND L) }`;;

let DOWNFROM = new_recursive_definition num_RECURSION
  `(DOWNFROM 0 = []) /\
   (DOWNFROM (SUC n) = CONS n (DOWNFROM n))`;;

(* ------------------------------------------------------------------------- *)
(* Various stupid lemmas.                                                    *)
(* ------------------------------------------------------------------------- *)

let SATISFIES_UNION = Miz3_inline.prove
 (`!M s t. M satisfies (s UNION t) <=> M satisfies s /\ M satisfies t`,
  ("@binding:Logic/fole.ml:66:4:SATISFIES_UNION:0", {miz|!(M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)) 
    (s:form->bool) (t:form->bool).
    ((M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)) satisfies
     (s:form->bool) UNION (t:form->bool)) =
    ((M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)) satisfies
     (s:form->bool) /\
     (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)) satisfies
     (t:form->bool)) [1]
proof
  !(M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)) 
      (s:form->bool) (t:form->bool).
      (!(v:num->?202470) (p:form).
           (valuation:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->bool)
           (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
           (v:num->?202470) /\
           ((p:form) IN (s:form->bool) \/ (p:form) IN (t:form->bool))
           ==> (holds:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->form->bool)
               (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
               (v:num->?202470)
               (p:form)) =
      ((!(v:num->?202470) (p:form).
            (valuation:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->bool)
            (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
            (v:num->?202470) /\
            (p:form) IN (s:form->bool)
            ==> (holds:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->form->bool)
                (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
                (v:num->?202470)
                (p:form)) /\
       (!(v:num->?202470) (p:form).
            (valuation:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->bool)
            (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
            (v:num->?202470) /\
            (p:form) IN (t:form->bool)
            ==> (holds:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool)->(num->?202470)->form->bool)
                (M:(?202470->bool)#(num->(?202470)list->?202470)#(num->(?202470)list->bool))
                (v:num->?202470)
                (p:form))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; IN_UNION]),2;
|miz}));;

let HOLDS_UCLOSE_ALL = Miz3_inline.prove
 (`!M x p. (!v:num->A. valuation(M) v ==> holds M v p)
           ==> !v. valuation(M) v ==> holds M v (uclose p)`,
  ("@binding:Logic/fole.ml:70:4:HOLDS_UCLOSE_ALL:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (x:?202495) (p:form).
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((uclose:form->form) (p:form))) [1]
proof
  !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
      (p:form).
      (!(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form))
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((uclose:form->form) (p:form))) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let p be form;
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  []
                 (p:form))) [3] by REWRITE_TAC [uclose; ITLIST];
    !(h:num) (t:(num)list).
        ((!(v:num->A).
              (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (v:num->A)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (p:form))
         ==> (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((ITLIST:(num->form->form)->(num)list->form->form)
                       (!! :num->form->form)
                       (t:(num)list)
                      (p:form))))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((ITLIST:(num->form->form)->(num)list->form->form)
                      (!! :num->form->form)
                      ((CONS:num->(num)list->(num)list) (h:num)
                      (t:(num)list))
                     (p:form))) [4]
    proof
      let h be num;
      let t be (num)list;
      assume (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      (p:form))
             ==> (!(v:num->A).
                      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (v:num->A)
                          ((ITLIST:(num->form->form)->(num)list->form->form)
                           (!! :num->form->form)
                           (t:(num)list)
                          (p:form))) [5];
      (!(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form))
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (!(a:A).
                        (a:A) IN
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            ((valmod:num#A->(num->A)->num->A)
                             ((h:num),(a:A))
                            (v:num->A))
                            ((ITLIST:(num->form->form)->(num)list->form->form)
                             (!! :num->form->form)
                             (t:(num)list)
                            (p:form)))) [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [VALUATION_VALMOD]),5;
      (!(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form))
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((!! :num->form->form) (h:num)
                   ((ITLIST:(num->form->form)->(num)list->form->form)
                    (!! :num->form->form)
                    (t:(num)list)
                   (p:form)))) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [holds]),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [uclose; ITLIST]),5,7;
    !(l:(num)list).
        (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((ITLIST:(num->form->form)->(num)list->form->form)
                      (!! :num->form->form)
                      (l:(num)list)
                     (p:form))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  ((list_of_set:(num->bool)->(num)list)
                  ((FV:form->num->bool) (p:form)))
                 (p:form))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "list_of_set(FV p)"), (parse_term "l:num list"))),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [uclose]),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HOLDS_UCLOSE_ALL_EQ = Miz3_inline.prove
 (`!M. ~(Dom M :A->bool = {})
       ==> !p. (!v. valuation(M) v ==> holds M v (uclose p)) <=>
               (!v. valuation(M) v ==> holds M v p)`,
  ("@binding:Logic/fole.ml:78:4:HOLDS_UCLOSE_ALL_EQ:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {})
    ==> (!(p:form).
             (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((uclose:form->form) (p:form))) =
             (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      (p:form))) [1]
proof
  !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
      (p:form).
      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
        {})
      ==> (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((uclose:form->form) (p:form))) =
          (!(v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (p:form)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let p be form;
    assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) [3];
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(num->form->form)->(num)list->form->form)
              (!! :num->form->form)
              []
             (p:form))) =
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [uclose; ITLIST]),3;
    !(h:num) (t:(num)list).
        (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  (t:(num)list)
                 (p:form))) =
        (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form))
        ==> (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((ITLIST:(num->form->form)->(num)list->form->form)
                      (!! :num->form->form)
                      ((CONS:num->(num)list->(num)list) (h:num)
                      (t:(num)list))
                     (p:form))) =
            (!(v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (p:form)) [5]
    proof
      let h be num;
      let t be (num)list;
      assume (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      ((ITLIST:(num->form->form)->(num)list->form->form)
                       (!! :num->form->form)
                       (t:(num)list)
                      (p:form))) =
             (!(v:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (v:num->A)
                      (p:form)) [6];
      (!(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               ((!! :num->form->form) (h:num)
               ((ITLIST:(num->form->form)->(num)list->form->form)
                (!! :num->form->form)
                (t:(num)list)
               (p:form)))) =
      (!(v:num->A).
           (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A)
               (p:form)) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [HOLDS_UCLOSE]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [uclose; ITLIST]),3,6,7;
    !(l:(num)list).
        (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  (l:(num)list)
                 (p:form))) =
        (!(v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (p:form)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),3,4,5;
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((ITLIST:(num->form->form)->(num)list->form->form)
              (!! :num->form->form)
              ((list_of_set:(num->bool)->(num)list)
              ((FV:form->num->bool) (p:form)))
             (p:form))) =
    (!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "list_of_set(FV p)"), (parse_term "l:num list"))),3,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [uclose]),3,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let UCLOSE_FV_LEMMA = Miz3_inline.prove
 (`!l p. FV(ITLIST !! l p) = FV(p) DIFF (set_of_list l)`,
  ("@binding:Logic/fole.ml:87:4:UCLOSE_FV_LEMMA:0", {miz|!(l:(num)list) (p:form).
    (FV:form->num->bool)
    ((ITLIST:(num->form->form)->(num)list->form->form)
     (!! :num->form->form)
     (l:(num)list)
    (p:form)) =
    (FV:form->num->bool) (p:form) DIFF
    (set_of_list:(num)list->num->bool) (l:(num)list) [1]
proof
  !(p:form).
      (FV:form->num->bool) (p:form) =
      (FV:form->num->bool) (p:form) DIFF {} [2] by SET_TAC [];
  !(p:form).
      (FV:form->num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       []
      (p:form)) =
      (FV:form->num->bool) (p:form) DIFF
      (set_of_list:(num)list->num->bool) [] [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [ITLIST; FV; set_of_list]),2;
  !(h:num) (t:(num)list).
      (!(p:form).
           (FV:form->num->bool)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (t:(num)list)
           (p:form)) =
           (FV:form->num->bool) (p:form) DIFF
           (set_of_list:(num)list->num->bool) (t:(num)list))
      ==> (!(p:form).
               (FV:form->num->bool)
               ((ITLIST:(num->form->form)->(num)list->form->form)
                (!! :num->form->form)
                ((CONS:num->(num)list->(num)list) (h:num)
                (t:(num)list))
               (p:form)) =
               (FV:form->num->bool) (p:form) DIFF
               (set_of_list:(num)list->num->bool)
               ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))) [4]
  proof
    let h be num;
    let t be (num)list;
    assume !(p:form).
               (FV:form->num->bool)
               ((ITLIST:(num->form->form)->(num)list->form->form)
                (!! :num->form->form)
                (t:(num)list)
               (p:form)) =
               (FV:form->num->bool) (p:form) DIFF
               (set_of_list:(num)list->num->bool) (t:(num)list) [5];
    !(p:form).
        ((FV:form->num->bool) (p:form) DIFF
         (set_of_list:(num)list->num->bool) (t:(num)list)) DELETE
        (h:num) =
        (FV:form->num->bool) (p:form) DIFF
        (h:num) INSERT (set_of_list:(num)list->num->bool) (t:(num)list) [6]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ITLIST; FV; set_of_list]),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),3,4;
|miz}));;

let UCLOSE_CLOSED = Miz3_inline.prove
 (`!p. FV(uclose p) = EMPTY`,
  ("@binding:Logic/fole.ml:92:4:UCLOSE_CLOSED:0", {miz|!(p:form). (FV:form->num->bool) ((uclose:form->form) (p:form)) = {} [1]
proof
  let p be form;
  (FV:form->num->bool) (p:form) DIFF (FV:form->num->bool) (p:form) = {} [2]
    by SET_TAC [];
  (FV:form->num->bool) (p:form) DIFF
  (set_of_list:(num)list->num->bool)
  ((list_of_set:(num->bool)->(num)list)
  ((FV:form->num->bool) (p:form))) =
  {} [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SET_OF_LIST_OF_SET; FV_FINITE]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [uclose; UCLOSE_FV_LEMMA]),3;
|miz}));;

let HOLDS_UCLOSE_ANY = Miz3_inline.prove
 (`!M (v:num->A) p.
       holds M v (uclose p)
       ==> ~(Dom M = EMPTY)
           ==> !w. valuation(M) w ==> holds M w p`,
  ("@binding:Logic/fole.ml:97:4:HOLDS_UCLOSE_ANY:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
    (v:num->A) (p:form).
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((uclose:form->form) (p:form))
    ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {})
    ==> (!(w:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (w:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 (p:form)) [1]
proof
  !(v:num->A) (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 
      (p:form).
      (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      (v:num->A)
      ((uclose:form->form) (p:form))
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> (!(w:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (w:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (w:num->A)
                   (p:form)) [2]
  proof
    let v be num->A;
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    let p be form;
    (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
    (v:num->A)
    ((uclose:form->form) (p:form))
    ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {})
    ==> (!(w:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (w:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 (p:form)) [3]
    proof
      assume (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((uclose:form->form) (p:form)) [4];
      ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
        {})
      ==> (!(w:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (w:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (w:num->A)
                   (p:form)) [5]
      proof
        assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) [6];
        !(w:num->A).
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (w:num->A)
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (w:num->A)
                ((uclose:form->form) (p:form)) [7]
        proof
          let w be num->A;
          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (w:num->A)
          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (w:num->A)
              ((uclose:form->form) (p:form)) [8]
          proof
            assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (w:num->A) [9];
            !(x:num).
                (x:num) IN
                (FV:form->num->bool) ((uclose:form->form) (p:form))
                ==> (v:num->A) (x:num) = (w:num->A) (x:num) [10]
              by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [UCLOSE_CLOSED; NOT_IN_EMPTY]),6,9;
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((uclose:form->form) (p:form)) =
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (w:num->A)
            ((uclose:form->form) (p:form)) [11]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),6,9,10;
            (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((uclose:form->form) (p:form))
            ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (w:num->A)
                ((uclose:form->form) (p:form)) [12]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,9,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds M (v:num->A) (uclose p)")),4,6,9,12;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,6,8;
        (!(w:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (w:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  []
                 (p:form)))
        ==> (!(w:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     (p:form)) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ITLIST]),4,6;
        !(h:num) (t:(num)list).
            ((!(w:num->A).
                  (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (w:num->A)
                  ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (w:num->A)
                      ((ITLIST:(num->form->form)->(num)list->form->form)
                       (!! :num->form->form)
                       (t:(num)list)
                      (p:form)))
             ==> (!(w:num->A).
                      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (w:num->A)
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (w:num->A)
                          (p:form)))
            ==> (!(w:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (w:num->A)
                         ((ITLIST:(num->form->form)->(num)list->form->form)
                          (!! :num->form->form)
                          ((CONS:num->(num)list->(num)list) (h:num)
                          (t:(num)list))
                         (p:form)))
            ==> (!(w:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (w:num->A)
                         (p:form)) [14]
        proof
          let h be num;
          let t be (num)list;
          assume (!(w:num->A).
                      (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      (w:num->A)
                      ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (w:num->A)
                          ((ITLIST:(num->form->form)->(num)list->form->form)
                           (!! :num->form->form)
                           (t:(num)list)
                          (p:form)))
                 ==> (!(w:num->A).
                          (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          (w:num->A)
                          ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                              (w:num->A)
                              (p:form)) [15];
          (!(w:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (w:num->A)
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (w:num->A)
                   ((!! :num->form->form) (h:num)
                   ((ITLIST:(num->form->form)->(num)list->form->form)
                    (!! :num->form->form)
                    (t:(num)list)
                   (p:form))))
          ==> (!(w:num->A).
                   (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (w:num->A)
                   ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (w:num->A)
                       (p:form)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [HOLDS_UCLOSE]),4,6,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ITLIST]),4,6,15,16;
        !(l:(num)list).
            (!(w:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     ((ITLIST:(num->form->form)->(num)list->form->form)
                      (!! :num->form->form)
                      (l:(num)list)
                     (p:form)))
            ==> (!(w:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (w:num->A)
                         (p:form)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),4,6,13,14;
        (!(w:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (w:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ((ITLIST:(num->form->form)->(num)list->form->form)
                  (!! :num->form->form)
                  ((list_of_set:(num->bool)->(num)list)
                  ((FV:form->num->bool) (p:form)))
                 (p:form)))
        ==> (!(w:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     (p:form)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "list_of_set(FV p)"), (parse_term "l:num list"))),4,6,17;
        (!(w:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (w:num->A)
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ((uclose:form->form) (p:form)))
        ==> (!(w:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (w:num->A)
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (w:num->A)
                     (p:form)) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [uclose]),4,6,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "!w:num->A. valuation(M) w ==> holds M w (uclose p)") MP_TAC),4,6,7,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SATISFIES_NOT = Miz3_inline.prove
 (`~(Dom M :A->bool = {})
   ==> (M satisfies E /\ ~(M satisfies {p}) <=>
        M satisfies (Not (uclose p) INSERT E))`,
  ("@binding:Logic/fole.ml:115:4:SATISFIES_NOT:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter p be form;
parameter E be form->bool;
~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
  {})
==> ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
     (E:form->bool) /\
     ~((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {(p:form)})) =
    ((M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
     (Not:form->form) ((uclose:form->form) (p:form)) INSERT
     (E:form->bool)) [1]
proof
  assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
           {}) [2];
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((uclose:form->form) (p:form)))) =
  ((!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
   (!(v:num->A).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ==> ~(holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((uclose:form->form) (p:form)))) [3] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [VALUATION_EXISTS; HOLDS_VALUATION; UCLOSE_CLOSED; NOT_IN_EMPTY]),2;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             ((uclose:form->form) (p:form)))) =
  ((!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
   (!(v:num->A).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((Not:form->form) ((uclose:form->form) (p:form))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HOLDS]),2,3;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))) =
  ((!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
   (!(v:num->A).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((Not:form->form) ((uclose:form->form) (p:form))))) [5] by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV)
       [GSYM (MATCH_MP HOLDS_UCLOSE_ALL_EQ th)])),2,4;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (?(p':form). (p':form) = (p:form))
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))) =
  ((!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
   (!(v:num->A).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (?(p':form).
             (p':form) =
             (Not:form->form) ((uclose:form->form) (p:form)))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            ((Not:form->form) ((uclose:form->form) (p:form))))) [6]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_REFL]),2,5;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A) (p':form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p':form) = (p:form)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p':form))) =
  ((!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
   (!(v:num->A) (p':form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) = (Not:form->form) ((uclose:form->form) (p:form))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM]),2,6;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A) (p':form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p':form) = (p:form)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p':form))) =
  (!(v:num->A) (p':form).
       ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form)) /\
       ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p':form) = (Not:form->form) ((uclose:form->form) (p:form))
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p':form))) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_AND_THM]),2,7;
  ((!(v:num->A) (p:form).
        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (v:num->A) /\
        (p:form) IN (E:form->bool)
        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A)
            (p:form)) /\
   ~(!(v:num->A) (p':form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p':form) = (p:form)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p':form))) =
  (!(v:num->A) (p':form).
       (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
       (v:num->A) /\
       ((p':form) = (Not:form->form) ((uclose:form->form) (p:form)) \/
        (p':form) IN (E:form->bool))
       ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
           (v:num->A)
           (p':form)) [9]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [TAUT
     (parse_term
        "(a /\\ (b \\/ c) ==> d) <=> (a /\\ c ==> d) /\\ (a /\\ b ==> d)")]),2,8;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),2,9;
|miz}));;

let FUNCTIONS_FORM_UCLOSE = Miz3_inline.prove
 (`functions_form(uclose p) = functions_form p`,
  ("@binding:Logic/fole.ml:132:4:FUNCTIONS_FORM_UCLOSE:0", {miz|parameter p be form;
(functions_form:form->num#num->bool) ((uclose:form->form) (p:form)) =
(functions_form:form->num#num->bool) (p:form) [1]
proof
  (functions_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   []
  (p:form)) =
  (functions_form:form->num#num->bool) (p:form) [2]
    by ASM_REWRITE_TAC [ITLIST; functions_form];
  !(h:num) (t:(num)list).
      (functions_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (t:(num)list)
      (p:form)) =
      (functions_form:form->num#num->bool) (p:form)
      ==> (functions_form:form->num#num->bool)
          ((ITLIST:(num->form->form)->(num)list->form->form)
           (!! :num->form->form)
           ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))
          (p:form)) =
          (functions_form:form->num#num->bool) (p:form) [3]
  proof
    let h be num;
    let t be (num)list;
    assume (functions_form:form->num#num->bool)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (t:(num)list)
           (p:form)) =
           (functions_form:form->num#num->bool) (p:form) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITLIST; functions_form]),4;
  !(l:(num)list).
      (functions_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (l:(num)list)
      (p:form)) =
      (functions_form:form->num#num->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (functions_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   ((list_of_set:(num->bool)->(num)list)
   ((FV:form->num->bool) (p:form)))
  (p:form)) =
  (functions_form:form->num#num->bool) (p:form) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "list_of_set (FV p)"), (parse_term "l:num list"))),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [uclose]),6;
|miz}));;

let PREDICATES_FORM_UCLOSE = Miz3_inline.prove
 (`predicates_form(uclose p) = predicates_form p`,
  ("@binding:Logic/fole.ml:138:4:PREDICATES_FORM_UCLOSE:0", {miz|parameter p be form;
(predicates_form:form->num#num->bool) ((uclose:form->form) (p:form)) =
(predicates_form:form->num#num->bool) (p:form) [1]
proof
  (predicates_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   []
  (p:form)) =
  (predicates_form:form->num#num->bool) (p:form) [2]
    by ASM_REWRITE_TAC [ITLIST; predicates_form];
  !(h:num) (t:(num)list).
      (predicates_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (t:(num)list)
      (p:form)) =
      (predicates_form:form->num#num->bool) (p:form)
      ==> (predicates_form:form->num#num->bool)
          ((ITLIST:(num->form->form)->(num)list->form->form)
           (!! :num->form->form)
           ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))
          (p:form)) =
          (predicates_form:form->num#num->bool) (p:form) [3]
  proof
    let h be num;
    let t be (num)list;
    assume (predicates_form:form->num#num->bool)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (t:(num)list)
           (p:form)) =
           (predicates_form:form->num#num->bool) (p:form) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITLIST; predicates_form]),4;
  !(l:(num)list).
      (predicates_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (l:(num)list)
      (p:form)) =
      (predicates_form:form->num#num->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (predicates_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   ((list_of_set:(num->bool)->(num)list)
   ((FV:form->num->bool) (p:form)))
  (p:form)) =
  (predicates_form:form->num#num->bool) (p:form) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "list_of_set (FV p)"), (parse_term "l:num list"))),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [uclose]),6;
|miz}));;

let HOLDS_ANDS = Miz3_inline.prove
 (`!l. holds M v (ITLIST (&&) l True) <=> ALL (holds M v) l`,
  ("@binding:Logic/fole.ml:144:4:HOLDS_ANDS:0", {miz|parameter M be (?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool);
parameter v be num->?202770;
!(l:(form)list).
    (holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
    (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
    (v:num->?202770)
    ((ITLIST:(form->form->form)->(form)list->form->form)
     ((&&):form->form->form)
     (l:(form)list)
    (True:form)) =
    (ALL:(form->bool)->(form)list->bool)
    ((holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
     (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
    (v:num->?202770))
    (l:(form)list) [1]
proof
  (holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
  (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
  (v:num->?202770)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((&&):form->form->form)
   []
  (True:form)) =
  (ALL:(form->bool)->(form)list->bool)
  ((holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
   (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
  (v:num->?202770))
  [] [2] by ASM_REWRITE_TAC [ITLIST; ALL; HOLDS];
  !(h:form) (t:(form)list).
      (holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
      (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
      (v:num->?202770)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       (t:(form)list)
      (True:form)) =
      (ALL:(form->bool)->(form)list->bool)
      ((holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
       (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
      (v:num->?202770))
      (t:(form)list)
      ==> (holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
          (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
          (v:num->?202770)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((&&):form->form->form)
           ((CONS:form->(form)list->(form)list) (h:form)
           (t:(form)list))
          (True:form)) =
          (ALL:(form->bool)->(form)list->bool)
          ((holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
           (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
          (v:num->?202770))
          ((CONS:form->(form)list->(form)list) (h:form) (t:(form)list)) [3]
  proof
    let h be form;
    let t be (form)list;
    assume (holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
           (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
           (v:num->?202770)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((&&):form->form->form)
            (t:(form)list)
           (True:form)) =
           (ALL:(form->bool)->(form)list->bool)
           ((holds:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool)->(num->?202770)->form->bool)
            (M:(?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool))
           (v:num->?202770))
           (t:(form)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITLIST; ALL; HOLDS]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LENGTH_VARPAIRS = Miz3_inline.prove
 (`!n. LENGTH (Varpairs n) = n`,
  ("@binding:Logic/fole.ml:148:4:LENGTH_VARPAIRS:0", {miz|!(n:num).
    (LENGTH:(term#term)list->num)
    ((Varpairs:num->(term#term)list) (n:num)) =
    (n:num) [1]
proof
  (LENGTH:(term#term)list->num) ((Varpairs:num->(term#term)list) 0) = 0 [2]
    by ASM_REWRITE_TAC [Varpairs_DEF; LENGTH];
  !(n:num).
      (LENGTH:(term#term)list->num)
      ((Varpairs:num->(term#term)list) (n:num)) =
      (n:num)
      ==> (LENGTH:(term#term)list->num)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))) =
          (SUC:num->num) (n:num) [3]
  proof
    let n be num;
    assume (LENGTH:(term#term)list->num)
           ((Varpairs:num->(term#term)list) (n:num)) =
           (n:num) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [Varpairs_DEF; LENGTH]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MAP_FST_VARPAIRS = Miz3_inline.prove
 (`!n. MAP FST (Varpairs n) = MAP (\n. V(2 * n)) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:152:4:MAP_FST_VARPAIRS:0", {miz|!(n:num).
    (MAP:(term#term->term)->(term#term)list->(term)list)
    (FST:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)) =
    (MAP:(num->term)->(num)list->(term)list)
    (\(n:num). (V:num->term) (2 * (n:num)))
    ((DOWNFROM:num->(num)list) (n:num)) [1]
proof
  (MAP:(term#term->term)->(term#term)list->(term)list)
  (FST:term#term->term)
  ((Varpairs:num->(term#term)list) 0) =
  (MAP:(num->term)->(num)list->(term)list)
  (\(n:num). (V:num->term) (2 * (n:num)))
  ((DOWNFROM:num->(num)list) 0) [2]
    by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP];
  !(n:num).
      (MAP:(term#term->term)->(term#term)list->(term)list)
      (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)) =
      (MAP:(num->term)->(num)list->(term)list)
      (\(n:num). (V:num->term) (2 * (n:num)))
      ((DOWNFROM:num->(num)list) (n:num))
      ==> (MAP:(term#term->term)->(term#term)list->(term)list)
          (FST:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))) =
          (MAP:(num->term)->(num)list->(term)list)
          (\(n:num). (V:num->term) (2 * (n:num)))
          ((DOWNFROM:num->(num)list) ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (MAP:(term#term->term)->(term#term)list->(term)list)
           (FST:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)) =
           (MAP:(num->term)->(num)list->(term)list)
           (\(n:num). (V:num->term) (2 * (n:num)))
           ((DOWNFROM:num->(num)list) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MAP_SND_VARPAIRS = Miz3_inline.prove
 (`!n. MAP SND (Varpairs n) = MAP (\n. V(2 * n + 1)) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:156:4:MAP_SND_VARPAIRS:0", {miz|!(n:num).
    (MAP:(term#term->term)->(term#term)list->(term)list)
    (SND:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)) =
    (MAP:(num->term)->(num)list->(term)list)
    (\(n:num). (V:num->term) (2 * (n:num) + 1))
    ((DOWNFROM:num->(num)list) (n:num)) [1]
proof
  (MAP:(term#term->term)->(term#term)list->(term)list)
  (SND:term#term->term)
  ((Varpairs:num->(term#term)list) 0) =
  (MAP:(num->term)->(num)list->(term)list)
  (\(n:num). (V:num->term) (2 * (n:num) + 1))
  ((DOWNFROM:num->(num)list) 0) [2]
    by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP];
  !(n:num).
      (MAP:(term#term->term)->(term#term)list->(term)list)
      (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)) =
      (MAP:(num->term)->(num)list->(term)list)
      (\(n:num). (V:num->term) (2 * (n:num) + 1))
      ((DOWNFROM:num->(num)list) (n:num))
      ==> (MAP:(term#term->term)->(term#term)list->(term)list)
          (SND:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))) =
          (MAP:(num->term)->(num)list->(term)list)
          (\(n:num). (V:num->term) (2 * (n:num) + 1))
          ((DOWNFROM:num->(num)list) ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (MAP:(term#term->term)->(term#term)list->(term)list)
           (SND:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)) =
           (MAP:(num->term)->(num)list->(term)list)
           (\(n:num). (V:num->term) (2 * (n:num) + 1))
           ((DOWNFROM:num->(num)list) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MULT_DIV_LEMMA = Miz3_inline.prove
 (`(!n. (2 * n) DIV 2 = n) /\
   (!n. (2 * n + 1) DIV 2 = n)`,
  ("@binding:Logic/fole.ml:160:4:MULT_DIV_LEMMA:0", {miz|(!(n:num). (2 * (n:num)) DIV 2 = (n:num)) /\
(!(n:num). (2 * (n:num) + 1) DIV 2 = (n:num)) [1]
proof
  !(n:num). (2 * (n:num) + 1) DIV 2 = (n:num) [2]
  proof
    let n be num;
    2 * (n:num) + 1 = (n:num) * 2 + 1 /\ 1 < 2 [3]
      by REWRITE_TAC [MULT_AC; ARITH];
    ?(r:num). 2 * (n:num) + 1 = (n:num) * 2 + (r:num) /\ (r:num) < 2 [4]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIV_UNIQ),4;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [DIV_MULT; ARITH_EQ]),2;
|miz}));;

let PAIR_LEMMA = Miz3_inline.prove
 (`!z. (\(x,y). P x y) z = P (FST z) (SND z)`,
  ("@binding:Logic/fole.ml:167:4:PAIR_LEMMA:0", {miz|parameter P be ?202895->?202894->?202884;
!(z:?202895#?202894).
    (\((x:?202895),(y:?202894)).
         (P:?202895->?202894->?202884) (x:?202895) (y:?202894))
    (z:?202895#?202894) =
    (P:?202895->?202894->?202884)
    ((FST:?202895#?202894->?202895) (z:?202895#?202894))
    ((SND:?202895#?202894->?202894) (z:?202895#?202894)) [1] by REWRITE_TAC [FORALL_PAIR_THM];
|miz}));;

let FORALL_VARPAIRS = Miz3_inline.prove
 (`!n. ALL P (Varpairs n) <=>
        ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:171:4:FORALL_VARPAIRS:0", {miz|parameter P be term#term->bool;
!(n:num).
    (ALL:(term#term->bool)->(term#term)list->bool) (P:term#term->bool)
    ((Varpairs:num->(term#term)list) (n:num)) =
    (ALL:(num->bool)->(num)list->bool)
    (\(n:num).
         (P:term#term->bool)
         ((V:num->term) (2 * (n:num)),(V:num->term) (2 * (n:num) + 1)))
    ((DOWNFROM:num->(num)list) (n:num)) [1]
proof
  (ALL:(term#term->bool)->(term#term)list->bool) (P:term#term->bool)
  ((Varpairs:num->(term#term)list) 0) =
  (ALL:(num->bool)->(num)list->bool)
  (\(n:num).
       (P:term#term->bool)
       ((V:num->term) (2 * (n:num)),(V:num->term) (2 * (n:num) + 1)))
  ((DOWNFROM:num->(num)list) 0) [2]
    by ASM_REWRITE_TAC [ALL; Varpairs_DEF; DOWNFROM];
  !(n:num).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (P:term#term->bool)
      ((Varpairs:num->(term#term)list) (n:num)) =
      (ALL:(num->bool)->(num)list->bool)
      (\(n:num).
           (P:term#term->bool)
           ((V:num->term) (2 * (n:num)),
            (V:num->term) (2 * (n:num) + 1)))
      ((DOWNFROM:num->(num)list) (n:num))
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (P:term#term->bool)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))) =
          (ALL:(num->bool)->(num)list->bool)
          (\(n:num).
               (P:term#term->bool)
               ((V:num->term) (2 * (n:num)),
                (V:num->term) (2 * (n:num) + 1)))
          ((DOWNFROM:num->(num)list) ((SUC:num->num) (n:num))) [3]
  proof
    let n be num;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (P:term#term->bool)
           ((Varpairs:num->(term#term)list) (n:num)) =
           (ALL:(num->bool)->(num)list->bool)
           (\(n:num).
                (P:term#term->bool)
                ((V:num->term) (2 * (n:num)),
                 (V:num->term) (2 * (n:num) + 1)))
           ((DOWNFROM:num->(num)list) (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; Varpairs_DEF; DOWNFROM]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FORALL2_VARPAIRS = Miz3_inline.prove
 (`!n. ALL (\p. Pred M a [termval M v (FST p); termval M v (SND p)])
              (Varpairs n) <=>
       ALL2 (\x y. Pred M a [x;y])
               (MAP (termval M v) (MAP FST (Varpairs n)))
               (MAP (termval M v) (MAP SND (Varpairs n)))`,
  ("@binding:Logic/fole.ml:176:4:FORALL2_VARPAIRS:0", {miz|parameter a be num;
parameter M be (?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool);
parameter v be num->?203013;
!(n:num).
    (ALL:(term#term->bool)->(term#term)list->bool)
    (\(p:term#term).
         (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
         (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
         (a:num)
         [(termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
          (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
          (v:num->?203013)
          ((FST:term#term->term) (p:term#term));
          (termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
          (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
          (v:num->?203013)
          ((SND:term#term->term) (p:term#term))])
    ((Varpairs:num->(term#term)list) (n:num)) =
    (ALL2:(?203013->?203013->bool)->(?203013)list->(?203013)list->bool)
    (\(x:?203013) (y:?203013).
         (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
         (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
         (a:num)
         [(x:?203013); (y:?203013)])
    ((MAP:(term->?203013)->(term)list->(?203013)list)
     ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
      (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
     (v:num->?203013))
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (FST:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num))))
    ((MAP:(term->?203013)->(term)list->(?203013)list)
     ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
      (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
     (v:num->?203013))
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (SND:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) [1]
proof
  (ALL:(term#term->bool)->(term#term)list->bool)
  (\(p:term#term).
       (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
       (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
       (a:num)
       [(termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
        (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
        (v:num->?203013)
        ((FST:term#term->term) (p:term#term));
        (termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
        (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
        (v:num->?203013)
        ((SND:term#term->term) (p:term#term))])
  ((Varpairs:num->(term#term)list) 0) =
  (ALL2:(?203013->?203013->bool)->(?203013)list->(?203013)list->bool)
  (\(x:?203013) (y:?203013).
       (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
       (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
       (a:num)
       [(x:?203013); (y:?203013)])
  ((MAP:(term->?203013)->(term)list->(?203013)list)
   ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
    (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
   (v:num->?203013))
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (FST:term#term->term)
  ((Varpairs:num->(term#term)list) 0)))
  ((MAP:(term->?203013)->(term)list->(?203013)list)
   ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
    (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
   (v:num->?203013))
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (SND:term#term->term)
  ((Varpairs:num->(term#term)list) 0))) [2]
    by ASM_REWRITE_TAC [Varpairs_DEF; ALL; ALL2; MAP];
  !(n:num).
      (ALL:(term#term->bool)->(term#term)list->bool)
      (\(p:term#term).
           (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
           (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
           (a:num)
           [(termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
            (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
            (v:num->?203013)
            ((FST:term#term->term) (p:term#term));
            (termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
            (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
            (v:num->?203013)
            ((SND:term#term->term) (p:term#term))])
      ((Varpairs:num->(term#term)list) (n:num)) =
      (ALL2:(?203013->?203013->bool)->(?203013)list->(?203013)list->bool)
      (\(x:?203013) (y:?203013).
           (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
           (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
           (a:num)
           [(x:?203013); (y:?203013)])
      ((MAP:(term->?203013)->(term)list->(?203013)list)
       ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
        (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
       (v:num->?203013))
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num))))
      ((MAP:(term->?203013)->(term)list->(?203013)list)
       ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
        (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
       (v:num->?203013))
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num))))
      ==> (ALL:(term#term->bool)->(term#term)list->bool)
          (\(p:term#term).
               (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
               (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
               (a:num)
               [(termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
                (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                (v:num->?203013)
                ((FST:term#term->term) (p:term#term));
                (termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
                (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                (v:num->?203013)
                ((SND:term#term->term) (p:term#term))])
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))) =
          (ALL2:(?203013->?203013->bool)->(?203013)list->(?203013)list->bool)
          (\(x:?203013) (y:?203013).
               (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
               (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
               (a:num)
               [(x:?203013); (y:?203013)])
          ((MAP:(term->?203013)->(term)list->(?203013)list)
           ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
            (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
           (v:num->?203013))
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (FST:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num)))))
          ((MAP:(term->?203013)->(term)list->(?203013)list)
           ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
            (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
           (v:num->?203013))
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (SND:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))) [3]
  proof
    let n be num;
    assume (ALL:(term#term->bool)->(term#term)list->bool)
           (\(p:term#term).
                (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
                (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                (a:num)
                [(termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
                 (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                 (v:num->?203013)
                 ((FST:term#term->term) (p:term#term));
                 (termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
                 (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                 (v:num->?203013)
                 ((SND:term#term->term) (p:term#term))])
           ((Varpairs:num->(term#term)list) (n:num)) =
           (ALL2:(?203013->?203013->bool)->(?203013)list->(?203013)list->bool)
           (\(x:?203013) (y:?203013).
                (Pred:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->num->(?203013)list->bool)
                (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
                (a:num)
                [(x:?203013); (y:?203013)])
           ((MAP:(term->?203013)->(term)list->(?203013)list)
            ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
             (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
            (v:num->?203013))
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (FST:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num))))
           ((MAP:(term->?203013)->(term)list->(?203013)list)
            ((termval:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool)->(num->?203013)->term->?203013)
             (M:(?203013->bool)#(num->(?203013)list->?203013)#(num->(?203013)list->bool))
            (v:num->?203013))
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (SND:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)))) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [Varpairs_DEF; ALL; ALL2; MAP]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FORALL2_FORALL = Miz3_inline.prove
 (`!l. ALL2 (\x y. P x y) (MAP f l) (MAP g l) <=>
       ALL (\x. P (f x) (g x)) l`,
  ("@binding:Logic/fole.ml:184:4:FORALL2_FORALL:0", {miz|parameter P be ?203053->?203052->bool;
parameter f be ?203055->?203053;
parameter g be ?203055->?203052;
!(l:(?203055)list).
    (ALL2:(?203053->?203052->bool)->(?203053)list->(?203052)list->bool)
    (\(x:?203053) (y:?203052).
         (P:?203053->?203052->bool) (x:?203053) (y:?203052))
    ((MAP:(?203055->?203053)->(?203055)list->(?203053)list)
     (f:?203055->?203053)
    (l:(?203055)list))
    ((MAP:(?203055->?203052)->(?203055)list->(?203052)list)
     (g:?203055->?203052)
    (l:(?203055)list)) =
    (ALL:(?203055->bool)->(?203055)list->bool)
    (\(x:?203055).
         (P:?203053->?203052->bool) ((f:?203055->?203053) (x:?203055))
         ((g:?203055->?203052) (x:?203055)))
    (l:(?203055)list) [1]
proof
  (ALL2:(?203053->?203052->bool)->(?203053)list->(?203052)list->bool)
  (\(x:?203053) (y:?203052).
       (P:?203053->?203052->bool) (x:?203053) (y:?203052))
  ((MAP:(?203055->?203053)->(?203055)list->(?203053)list)
   (f:?203055->?203053)
  [])
  ((MAP:(?203055->?203052)->(?203055)list->(?203052)list)
   (g:?203055->?203052)
  []) =
  (ALL:(?203055->bool)->(?203055)list->bool)
  (\(x:?203055).
       (P:?203053->?203052->bool) ((f:?203055->?203053) (x:?203055))
       ((g:?203055->?203052) (x:?203055)))
  [] [2] by ASM_REWRITE_TAC [ALL; MAP; ALL2];
  !(h:?203055) (t:(?203055)list).
      (ALL2:(?203053->?203052->bool)->(?203053)list->(?203052)list->bool)
      (\(x:?203053) (y:?203052).
           (P:?203053->?203052->bool) (x:?203053) (y:?203052))
      ((MAP:(?203055->?203053)->(?203055)list->(?203053)list)
       (f:?203055->?203053)
      (t:(?203055)list))
      ((MAP:(?203055->?203052)->(?203055)list->(?203052)list)
       (g:?203055->?203052)
      (t:(?203055)list)) =
      (ALL:(?203055->bool)->(?203055)list->bool)
      (\(x:?203055).
           (P:?203053->?203052->bool)
           ((f:?203055->?203053) (x:?203055))
           ((g:?203055->?203052) (x:?203055)))
      (t:(?203055)list)
      ==> (ALL2:(?203053->?203052->bool)->(?203053)list->(?203052)list->bool)
          (\(x:?203053) (y:?203052).
               (P:?203053->?203052->bool) (x:?203053) (y:?203052))
          ((MAP:(?203055->?203053)->(?203055)list->(?203053)list)
           (f:?203055->?203053)
          ((CONS:?203055->(?203055)list->(?203055)list) (h:?203055)
          (t:(?203055)list)))
          ((MAP:(?203055->?203052)->(?203055)list->(?203052)list)
           (g:?203055->?203052)
          ((CONS:?203055->(?203055)list->(?203055)list) (h:?203055)
          (t:(?203055)list))) =
          (ALL:(?203055->bool)->(?203055)list->bool)
          (\(x:?203055).
               (P:?203053->?203052->bool)
               ((f:?203055->?203053) (x:?203055))
               ((g:?203055->?203052) (x:?203055)))
          ((CONS:?203055->(?203055)list->(?203055)list) (h:?203055)
          (t:(?203055)list)) [3]
  proof
    let h be ?203055;
    let t be (?203055)list;
    assume (ALL2:(?203053->?203052->bool)->(?203053)list->(?203052)list->bool)
           (\(x:?203053) (y:?203052).
                (P:?203053->?203052->bool) (x:?203053) (y:?203052))
           ((MAP:(?203055->?203053)->(?203055)list->(?203053)list)
            (f:?203055->?203053)
           (t:(?203055)list))
           ((MAP:(?203055->?203052)->(?203055)list->(?203052)list)
            (g:?203055->?203052)
           (t:(?203055)list)) =
           (ALL:(?203055->bool)->(?203055)list->bool)
           (\(x:?203055).
                (P:?203053->?203052->bool)
                ((f:?203055->?203053) (x:?203055))
                ((g:?203055->?203052) (x:?203055)))
           (t:(?203055)list) [4];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ALL; MAP; ALL2]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FORALL_DOWNFROM = Miz3_inline.prove
 (`!n. ALL P (DOWNFROM n) <=> !k. k < n ==> P k`,
  ("@binding:Logic/fole.ml:189:4:FORALL_DOWNFROM:0", {miz|parameter P be num->bool;
!(n:num).
    (ALL:(num->bool)->(num)list->bool) (P:num->bool)
    ((DOWNFROM:num->(num)list) (n:num)) =
    (!(k:num). (k:num) < (n:num) ==> (P:num->bool) (k:num)) [1]
proof
  (ALL:(num->bool)->(num)list->bool) (P:num->bool)
  ((DOWNFROM:num->(num)list) 0) =
  (!(k:num). (k:num) < 0 ==> (P:num->bool) (k:num)) [2]
    by ASM_REWRITE_TAC [DOWNFROM; ALL; LT];
  !(n:num).
      (ALL:(num->bool)->(num)list->bool) (P:num->bool)
      ((DOWNFROM:num->(num)list) (n:num)) =
      (!(k:num). (k:num) < (n:num) ==> (P:num->bool) (k:num))
      ==> (ALL:(num->bool)->(num)list->bool) (P:num->bool)
          ((DOWNFROM:num->(num)list) ((SUC:num->num) (n:num))) =
          (!(k:num).
               (k:num) < (SUC:num->num) (n:num)
               ==> (P:num->bool) (k:num)) [3]
  proof
    let n be num;
    assume (ALL:(num->bool)->(num)list->bool) (P:num->bool)
           ((DOWNFROM:num->(num)list) (n:num)) =
           (!(k:num). (k:num) < (n:num) ==> (P:num->bool) (k:num)) [4];
    ((P:num->bool) (n:num) /\
     (!(k:num). (k:num) < (n:num) ==> (P:num->bool) (k:num))) =
    (!(k:num).
         (k:num) = (n:num) \/ (k:num) < (n:num)
         ==> (P:num->bool) (k:num)) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DOWNFROM; ALL; LT]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let MAP_INDEXED = Miz3_inline.prove
 (`!l:A list. MAP (\n. EL ((LENGTH l - 1) - n) l) (DOWNFROM (LENGTH l)) = l`,
  ("@binding:Logic/fole.ml:193:4:MAP_INDEXED:0", {miz|!(l:(A)list).
    (MAP:(num->A)->(num)list->(A)list)
    (\(n:num).
         (EL:num->(A)list->A)
         ((LENGTH:(A)list->num) (l:(A)list) - 1 - (n:num))
         (l:(A)list))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (l:(A)list))) =
    (l:(A)list) [1]
proof
  (MAP:(num->A)->(num)list->(A)list)
  (\(n:num).
       (EL:num->(A)list->A) ((LENGTH:(A)list->num) [] - 1 - (n:num)) [])
  ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) [])) =
  [] [2] by REWRITE_TAC [MAP; LENGTH; DOWNFROM; EL];
  !(h:A) (t:(A)list).
      (MAP:(num->A)->(num)list->(A)list)
      (\(n:num).
           (EL:num->(A)list->A)
           ((LENGTH:(A)list->num) (t:(A)list) - 1 - (n:num))
           (t:(A)list))
      ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list))) =
      (t:(A)list)
      ==> (MAP:(num->A)->(num)list->(A)list)
          (\(n:num).
               (EL:num->(A)list->A)
               ((LENGTH:(A)list->num)
                ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) -
                1 -
                (n:num))
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
          ((DOWNFROM:num->(num)list)
          ((LENGTH:(A)list->num)
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))) =
          (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume (MAP:(num->A)->(num)list->(A)list)
           (\(n:num).
                (EL:num->(A)list->A)
                ((LENGTH:(A)list->num) (t:(A)list) - 1 - (n:num))
                (t:(A)list))
           ((DOWNFROM:num->(num)list)
           ((LENGTH:(A)list->num) (t:(A)list))) =
           (t:(A)list) [4];
    !(k:num).
        (k:num) < (LENGTH:(A)list->num) (t:(A)list)
        ==> (EL:num->(A)list->A)
            ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
             1 -
             (k:num))
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
            (EL:num->(A)list->A)
            ((LENGTH:(A)list->num) (t:(A)list) - 1 - (k:num))
            (t:(A)list) [5]
    proof
      let k be num;
      !(n:num).
          (k:num) < (n:num)
          ==> (EL:num->(A)list->A)
              ((SUC:num->num) (n:num) - 1 - (k:num))
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)) =
              (EL:num->(A)list->A) ((n:num) - 1 - (k:num)) (t:(A)list) [6]
        from exec_tactic "let lemma =\n  prove\n    ((parse_term \"!k n. k < n ==> (SUC n - 1 - k = SUC (n - 1 - k))\"),\n      (then_\n         (then_\n            (then_\n               (then_ (REPEAT GEN_TAC)\n                  (REWRITE_TAC [ARITH_RULE (parse_term \"SUC n - 1 = n\")]))\n               (REWRITE_TAC [LT_EXISTS])) STRIP_TAC)\n         (ASM_REWRITE_TAC\n            [ARITH_RULE (parse_term \"(m + SUC n) - 1 = m + n\"); ADD_SUB2]))) in\nMESON_TAC [EL; TL; lemma]";
    qed
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "LENGTH (t:A list)"), (parse_term "n:num"))),6;
    (ALL:(num->bool)->(num)list->bool)
    (\(x:num).
         (\(n:num).
              (EL:num->(A)list->A)
              ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
               1 -
               (n:num))
              ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
         (x:num) =
         (\(n:num).
              (EL:num->(A)list->A)
              ((LENGTH:(A)list->num) (t:(A)list) - 1 - (n:num))
              (t:(A)list))
         (x:num))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list))) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_DOWNFROM])),5;
    (MAP:(num->A)->(num)list->(A)list)
    (\(n:num).
         (EL:num->(A)list->A)
         ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
          1 -
          (n:num))
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list))) =
    (MAP:(num->A)->(num)list->(A)list)
    (\(n:num).
         (EL:num->(A)list->A)
         ((LENGTH:(A)list->num) (t:(A)list) - 1 - (n:num))
         (t:(A)list))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MAP_EQ),7;
    (MAP:(num->A)->(num)list->(A)list)
    (\(n:num).
         (EL:num->(A)list->A)
         ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
          1 -
          (n:num))
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list))) =
    (t:(A)list) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])),4,8;
    (CONS:A->(A)list->(A)list) (h:A)
    ((MAP:(num->A)->(num)list->(A)list)
     (\(n:num).
          (EL:num->(A)list->A)
          ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
           1 -
           (n:num))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list)))) =
    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,9;
    (CONS:A->(A)list->(A)list)
    ((EL:num->(A)list->A)
     ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
      1 -
      (LENGTH:(A)list->num) (t:(A)list))
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((MAP:(num->A)->(num)list->(A)list)
     (\(n:num).
          (EL:num->(A)list->A)
          ((SUC:num->num) ((LENGTH:(A)list->num) (t:(A)list)) -
           1 -
           (n:num))
          ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
    ((DOWNFROM:num->(num)list) ((LENGTH:(A)list->num) (t:(A)list)))) =
    (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(SUC n - 1) - n = 0"); EL; HD]),4,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LENGTH; DOWNFROM; EL]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let RECONSTRUCT_TERMVAL = Miz3_inline.prove
 (`!M a f1 f2.
        (MAP (termval M (\n. if 2 * LENGTH l <= n then a
                             else if EVEN(n)
                             then f1 (EL ((LENGTH l - 1) - (n DIV 2)) l)
                             else f2 (EL ((LENGTH l - 1) - (n DIV 2)) l)))
             (MAP FST (Varpairs (LENGTH l))) = MAP f1 l) /\
        (MAP (termval M (\n. if 2 * LENGTH l <= n then a
                             else if EVEN(n)
                             then f1 (EL ((LENGTH l - 1) - (n DIV 2)) l)
                             else f2 (EL ((LENGTH l - 1) - (n DIV 2)) l)))
             (MAP SND (Varpairs (LENGTH l))) = MAP f2 l)`,
  ("@binding:Logic/fole.ml:210:4:RECONSTRUCT_TERMVAL:0", {miz|parameter l be (?203376)list;
!(M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)) 
    (a:?203402) (f1:?203376->?203402) (f2:?203376->?203402).
    (MAP:(term->?203402)->(term)list->(?203402)list)
    ((termval:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)->(num->?203402)->term->?203402)
     (M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool))
    (\(n:num).
         if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
            (n:num)
         then (a:?203402)
         else if (EVEN:num->bool) (n:num)
              then (f1:?203376->?203402)
                   ((EL:num->(?203376)list->?203376)
                    ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                     1 -
                     (n:num) DIV 2)
                   (l:(?203376)list))
              else (f2:?203376->?203402)
                   ((EL:num->(?203376)list->?203376)
                    ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                     1 -
                     (n:num) DIV 2)
                   (l:(?203376)list))))
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (FST:term#term->term)
    ((Varpairs:num->(term#term)list)
    ((LENGTH:(?203376)list->num) (l:(?203376)list)))) =
    (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
    (f1:?203376->?203402)
    (l:(?203376)list) /\
    (MAP:(term->?203402)->(term)list->(?203402)list)
    ((termval:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)->(num->?203402)->term->?203402)
     (M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool))
    (\(n:num).
         if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
            (n:num)
         then (a:?203402)
         else if (EVEN:num->bool) (n:num)
              then (f1:?203376->?203402)
                   ((EL:num->(?203376)list->?203376)
                    ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                     1 -
                     (n:num) DIV 2)
                   (l:(?203376)list))
              else (f2:?203376->?203402)
                   ((EL:num->(?203376)list->?203376)
                    ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                     1 -
                     (n:num) DIV 2)
                   (l:(?203376)list))))
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (SND:term#term->term)
    ((Varpairs:num->(term#term)list)
    ((LENGTH:(?203376)list->num) (l:(?203376)list)))) =
    (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
    (f2:?203376->?203402)
    (l:(?203376)list) [1]
proof
  let M be (?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool);
  let a be ?203402;
  let f1 f2 be ?203376->?203402;
  (MAP:(num->?203402)->(num)list->(?203402)list)
  ((f1:?203376->?203402) o
   (\(x:num).
        (EL:num->(?203376)list->?203376)
        ((LENGTH:(?203376)list->num) (l:(?203376)list) - 1 - (x:num))
        (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  ((f2:?203376->?203402) o
   (\(x:num).
        (EL:num->(?203376)list->?203376)
        ((LENGTH:(?203376)list->num) (l:(?203376)list) - 1 - (x:num))
        (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [2] by REWRITE_TAC [MAP_o; MAP_INDEXED];
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       (f1:?203376->?203402)
       ((EL:num->(?203376)list->?203376)
        ((LENGTH:(?203376)list->num) (l:(?203376)list) - 1 - (x:num))
       (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       (f2:?203376->?203402)
       ((EL:num->(?203376)list->?203376)
        ((LENGTH:(?203376)list->num) (l:(?203376)list) - 1 - (x:num))
       (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM o_DEF]),2;
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if (LENGTH:(?203376)list->num) (l:(?203376)list) <= (x:num)
       then (a:?203402)
       else (f1:?203376->?203402)
            ((EL:num->(?203376)list->?203376)
             ((LENGTH:(?203376)list->num) (l:(?203376)list) -
              1 -
              (x:num))
            (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if (LENGTH:(?203376)list->num) (l:(?203376)list) <= (x:num)
       then (a:?203402)
       else (f2:?203376->?203402)
            ((EL:num->(?203376)list->?203376)
             ((LENGTH:(?203376)list->num) (l:(?203376)list) -
              1 -
              (x:num))
            (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [4]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!L K. L <= K\\n           ==> (MAP (\\\\n. if K <= n then a else f n) (DOWNFROM L) =\\n                MAP f (DOWNFROM L))\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ INDUCT_TAC (REWRITE_TAC [MAP; DOWNFROM]))\n                  GEN_TAC)\n               (DISCH_THEN\n                  ((o) MP_TAC\n                     (MATCH_MP\n                        (ARITH_RULE\n                           (parse_term \"SUC L <= K ==> L <= K /\\\\ ~(K <= L)\"))))))\n            (DISCH_THEN\n               (CONJUNCTS_THEN2 (ANTE_RES_THEN SUBST1_TAC) ASSUME_TAC)))\n         (ASM_REWRITE_TAC []))) in\nSIMP_TAC [lemma; LE_REFL]"),3;
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if (LENGTH:(?203376)list->num) (l:(?203376)list) <= (x:num)
       then (a:?203402)
       else (f1:?203376->?203402)
            ((EL:num->(?203376)list->?203376)
             ((LENGTH:(?203376)list->num) (l:(?203376)list) -
              1 -
              (x:num))
            (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
          2 * (x:num) + 1
       then (a:?203402)
       else (f2:?203376->?203402)
            ((EL:num->(?203376)list->?203376)
             ((LENGTH:(?203376)list->num) (l:(?203376)list) -
              1 -
              (x:num))
            (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * x <= 2 * y + 1 <=> x <= y")]),4;
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if (LENGTH:(?203376)list->num) (l:(?203376)list) <= (x:num)
       then (a:?203402)
       else if (EVEN:num->bool) (2 * (x:num))
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num)) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num)) DIV 2)
                 (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
          2 * (x:num) + 1
       then (a:?203402)
       else if (EVEN:num->bool) (2 * (x:num) + 1)
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num) + 1) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num) + 1) DIV 2)
                 (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN_MULT; EVEN_ADD; MULT_DIV_LEMMA; ARITH]),5;
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
          2 * (x:num)
       then (a:?203402)
       else if (EVEN:num->bool) (2 * (x:num))
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num)) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num)) DIV 2)
                 (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(num->?203402)->(num)list->(?203402)list)
  (\(x:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <=
          2 * (x:num) + 1
       then (a:?203402)
       else if (EVEN:num->bool) (2 * (x:num) + 1)
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num) + 1) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (2 * (x:num) + 1) DIV 2)
                 (l:(?203376)list)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_MULT_LCANCEL; ARITH]),6;
  (MAP:(term->?203402)->(term)list->(?203402)list)
  ((termval:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)->(num->?203402)->term->?203402)
   (M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool))
  (\(n:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <= (n:num)
       then (a:?203402)
       else if (EVEN:num->bool) (n:num)
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (n:num) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (n:num) DIV 2)
                 (l:(?203376)list))))
  ((MAP:(num->term)->(num)list->(term)list)
   (\(n:num). (V:num->term) (2 * (n:num)))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list)))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f1:?203376->?203402)
  (l:(?203376)list) /\
  (MAP:(term->?203402)->(term)list->(?203402)list)
  ((termval:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)->(num->?203402)->term->?203402)
   (M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool))
  (\(n:num).
       if 2 * (LENGTH:(?203376)list->num) (l:(?203376)list) <= (n:num)
       then (a:?203402)
       else if (EVEN:num->bool) (n:num)
            then (f1:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (n:num) DIV 2)
                 (l:(?203376)list))
            else (f2:?203376->?203402)
                 ((EL:num->(?203376)list->?203376)
                  ((LENGTH:(?203376)list->num) (l:(?203376)list) -
                   1 -
                   (n:num) DIV 2)
                 (l:(?203376)list))))
  ((MAP:(num->term)->(num)list->(term)list)
   (\(n:num). (V:num->term) (2 * (n:num) + 1))
  ((DOWNFROM:num->(num)list)
  ((LENGTH:(?203376)list->num) (l:(?203376)list)))) =
  (MAP:(?203376->?203402)->(?203376)list->(?203402)list)
  (f2:?203376->?203402)
  (l:(?203376)list) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MAP_o; o_DEF; termval]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MAP_FST_VARPAIRS; MAP_SND_VARPAIRS]),8;
|miz}));;

let FORALL_TERMS_STRONG = Miz3_inline.prove
 (`!s t. terms (functions s) t <=> functions_term t SUBSET (functions s)`,
  ("@binding:Logic/fole.ml:241:4:FORALL_TERMS_STRONG:0", {miz|!(s:form->bool) (t:term).
    (terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool))
    (t:term) =
    ((functions_term:term->num#num->bool) (t:term) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [1]
proof
  let s be form->bool;
  !(v:num). ?(x:num). (v:num) = (x:num) [2] by MESON_TAC [];
  !(v:num).
      (?(x:num). (V:num->term) (v:num) = (V:num->term) (x:num)) \/
      (?(f:num) (l:(term)list).
           (V:num->term) (v:num) =
           (Fn:num->(term)list->term) (f:num) (l:(term)list) /\
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (functions:(form->bool)->num#num->bool) (s:form->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)))
           (l:(term)list)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),2;
  !(v:num).
      (terms:(num#num->bool)->term->bool)
      ((functions:(form->bool)->num#num->bool) (s:form->bool))
      ((V:num->term) (v:num)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [terms_CASES]),3;
  !(s':num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (t:term) =
           ((functions_term:term->num#num->bool) (t:term) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool)))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          ((Fn:num->(term)list->term) (s':num) (l:(term)list)) =
          (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
           (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           (l:(term)list)) SUBSET
           (functions:(form->bool)->num#num->bool) (s:form->bool)) [5]
  proof
    let s' be num;
    let l be (term)list;
    assume (ALL:(term->bool)->(term)list->bool)
           (\(t:term).
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                (s:form->bool))
                (t:term) =
                ((functions_term:term->num#num->bool) (t:term) SUBSET
                 (functions:(form->bool)->num#num->bool) (s:form->bool)))
           (l:(term)list) [6];
    (ALL:(term->bool)->(term)list->bool)
    (\(t:term).
         (terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool))
         (t:term) =
         ((functions_term:term->num#num->bool) (t:term) SUBSET
          (functions:(form->bool)->num#num->bool) (s:form->bool)))
    []
    ==> (ALL:(term->bool)->(term)list->bool)
        ((terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool)))
        [] =
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (functions_term:term->num#num->bool) (x:term) SUBSET
             (functions:(form->bool)->num#num->bool) (s:form->bool))
        [] [7] from REWRITE_TAC [ALL];
    !(h:term) (t:(term)list).
        ((ALL:(term->bool)->(term)list->bool)
         (\(t:term).
              (terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool))
              (t:term) =
              ((functions_term:term->num#num->bool) (t:term) SUBSET
               (functions:(form->bool)->num#num->bool) (s:form->bool)))
         (t:(term)list)
         ==> (ALL:(term->bool)->(term)list->bool)
             ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)))
             (t:(term)list) =
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term).
                  (functions_term:term->num#num->bool) (x:term) SUBSET
                  (functions:(form->bool)->num#num->bool)
                  (s:form->bool))
             (t:(term)list))
        ==> (ALL:(term->bool)->(term)list->bool)
            (\(t:term).
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool))
                 (t:term) =
                 ((functions_term:term->num#num->bool) (t:term) SUBSET
                  (functions:(form->bool)->num#num->bool)
                  (s:form->bool)))
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list))
        ==> (ALL:(term->bool)->(term)list->bool)
            ((terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)))
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list)) =
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term).
                 (functions_term:term->num#num->bool) (x:term) SUBSET
                 (functions:(form->bool)->num#num->bool) (s:form->bool))
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list)) [8]
    proof
      let h be term;
      let t be (term)list;
      assume (ALL:(term->bool)->(term)list->bool)
             (\(t:term).
                (terms:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                (s:form->bool))
                (t:term) =
                ((functions_term:term->num#num->bool) (t:term) SUBSET
                 (functions:(form->bool)->num#num->bool) (s:form->bool)))
             (t:(term)list)
             ==> (ALL:(term->bool)->(term)list->bool)
               ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)))
               (t:(term)list) =
               (ALL:(term->bool)->(term)list->bool)
               (\(x:term).
                    (functions_term:term->num#num->bool) (x:term) SUBSET
                    (functions:(form->bool)->num#num->bool)
                    (s:form->bool))
               (t:(term)list) [9];
      (terms:(num#num->bool)->term->bool)
      ((functions:(form->bool)->num#num->bool) (s:form->bool))
      (h:term) =
      ((functions_term:term->num#num->bool) (h:term) SUBSET
       (functions:(form->bool)->num#num->bool) (s:form->bool)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (t:term) =
           ((functions_term:term->num#num->bool) (t:term) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool)))
      (t:(term)list)
      ==> ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (h:term) /\
           (ALL:(term->bool)->(term)list->bool)
           ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)))
           (t:(term)list)) =
          ((functions_term:term->num#num->bool) (h:term) SUBSET
           (functions:(form->bool)->num#num->bool) (s:form->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           (\(x:term).
                (functions_term:term->num#num->bool) (x:term) SUBSET
                (functions:(form->bool)->num#num->bool) (s:form->bool))
           (t:(term)list)) [10]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL]),9,10;
    !(l:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(t:term).
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))
             (t:term) =
             ((functions_term:term->num#num->bool) (t:term) SUBSET
              (functions:(form->bool)->num#num->bool) (s:form->bool)))
        (l:(term)list)
        ==> (ALL:(term->bool)->(term)list->bool)
            ((terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)))
            (l:(term)list) =
            (ALL:(term->bool)->(term)list->bool)
            (\(x:term).
                 (functions_term:term->num#num->bool) (x:term) SUBSET
                 (functions:(form->bool)->num#num->bool) (s:form->bool))
            (l:(term)list) [11]
      by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),7,8;
    (ALL:(term->bool)->(term)list->bool)
    (\(t:term).
         (terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool))
         (t:term) =
         ((functions_term:term->num#num->bool) (t:term) SUBSET
          (functions:(form->bool)->num#num->bool) (s:form->bool)))
    (l:(term)list)
    ==> (ALL:(term->bool)->(term)list->bool)
        ((terms:(num#num->bool)->term->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool)))
        (l:(term)list) =
        (ALL:(term->bool)->(term)list->bool)
        (\(x:term).
             (functions_term:term->num#num->bool) (x:term) SUBSET
             (functions:(form->bool)->num#num->bool) (s:form->bool))
        (l:(term)list) [12]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),11;
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool)))
    (l:(term)list) =
    (ALL:(term->bool)->(term)list->bool)
    (\(x:term).
         (functions_term:term->num#num->bool) (x:term) SUBSET
         (functions:(form->bool)->num#num->bool) (s:form->bool))
    (l:(term)list) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),6,12;
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool)))
    (l:(term)list) =
    (ALL:((num#num->bool)->bool)->(num#num->bool)list->bool)
    (\(x:num#num->bool).
         (x:num#num->bool) SUBSET
         (functions:(form->bool)->num#num->bool) (s:form->bool))
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    (l:(term)list)) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL_MAP; o_DEF]),6,13;
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool)))
    (l:(term)list) =
    ((LIST_UNION:(num#num->bool)list->num#num->bool)
     ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
      (functions_term:term->num#num->bool)
     (l:(term)list)) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"s UNION t SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. LIST_UNION l SUBSET s <=> ALL (\\\\x. x SUBSET s) l\"),\n      (then_\n         (then_\n            (then_ LIST_INDUCT_TAC\n               (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n            (REPEAT STRIP_TAC)) (ASM_REWRITE_TAC [lemma1]))) in\nREWRITE_TAC [lemma2]"),6,14;
    ((s':num),(LENGTH:(term)list->num) (l:(term)list) IN
     (functions:(form->bool)->num#num->bool) (s:form->bool) /\
     (ALL:(term->bool)->(term)list->bool)
     ((terms:(num#num->bool)->term->bool)
     ((functions:(form->bool)->num#num->bool) (s:form->bool)))
     (l:(term)list)) =
    ((s':num),(LENGTH:(term)list->num) (l:(term)list) IN
     (functions:(form->bool)->num#num->bool) (s:form->bool) /\
     (LIST_UNION:(num#num->bool)list->num#num->bool)
     ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
      (functions_term:term->num#num->bool)
     (l:(term)list)) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),6,15;
    (?(f:num).
         (s':num) = (f:num) /\
         (?(l':(term)list).
              (l:(term)list) = (l':(term)list) /\
              (f:num),(LENGTH:(term)list->num) (l':(term)list) IN
              (functions:(form->bool)->num#num->bool) (s:form->bool) /\
              (ALL:(term->bool)->(term)list->bool)
              ((terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool)))
              (l':(term)list))) =
    (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
     (LIST_UNION:(num#num->bool)list->num#num->bool)
     ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
      (functions_term:term->num#num->bool)
     (l:(term)list)) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"(a INSERT b) SUBSET s <=> a IN s /\\\\ b SUBSET s\"),\n      (SET_TAC [])) in\nREWRITE_TAC [UNWIND_THM1; lemma0]"),6,16;
    (?(f:num) (l':(term)list).
         ((s':num) = (f:num) /\ (l:(term)list) = (l':(term)list)) /\
         (f:num),(LENGTH:(term)list->num) (l':(term)list) IN
         (functions:(form->bool)->num#num->bool) (s:form->bool) /\
         (ALL:(term->bool)->(term)list->bool)
         ((terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)))
         (l':(term)list)) =
    (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
     (LIST_UNION:(num#num->bool)list->num#num->bool)
     ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
      (functions_term:term->num#num->bool)
     (l:(term)list)) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),6,17;
    ((?(x:num).
          (Fn:num->(term)list->term) (s':num) (l:(term)list) =
          (V:num->term) (x:num)) \/
     (?(f:num) (l':(term)list).
          (Fn:num->(term)list->term) (s':num) (l:(term)list) =
          (Fn:num->(term)list->term) (f:num) (l':(term)list) /\
          (f:num),(LENGTH:(term)list->num) (l':(term)list) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (ALL:(term->bool)->(term)list->bool)
          ((terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool)))
          (l':(term)list))) =
    (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
     (LIST_UNION:(num#num->bool)list->num#num->bool)
     ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
      (functions_term:term->num#num->bool)
     (l:(term)list)) SUBSET
     (functions:(form->bool)->num#num->bool) (s:form->bool)) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),6,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [terms_CASES]),6,19;
  !(s':num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (t:term) =
           ((functions_term:term->num#num->bool) (t:term) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool)))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          ((Fn:num->(term)list->term) (s':num) (l:(term)list)) =
          (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
           (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           (l:(term)list)) SUBSET
           (functions:(form->bool)->num#num->bool) (s:form->bool)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),5;
  (!(v:num).
       (terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool))
       ((V:num->term) (v:num))) /\
  (!(s':num) (l:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool))
            (t:term) =
            ((functions_term:term->num#num->bool) (t:term) SUBSET
             (functions:(form->bool)->num#num->bool) (s:form->bool)))
       (l:(term)list)
       ==> (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           ((Fn:num->(term)list->term) (s':num) (l:(term)list)) =
           (((s':num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
            (LIST_UNION:(num#num->bool)list->num#num->bool)
            ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
             (functions_term:term->num#num->bool)
            (l:(term)list)) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool))) [21]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,20;
  (!(v:num).
       (terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool))
       ((V:num->term) (v:num)) =
       ((functions_term:term->num#num->bool) ((V:num->term) (v:num)) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool))) /\
  (!(s':num) (l:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool))
            (t:term) =
            ((functions_term:term->num#num->bool) (t:term) SUBSET
             (functions:(form->bool)->num#num->bool) (s:form->bool)))
       (l:(term)list)
       ==> (terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           ((Fn:num->(term)list->term) (s':num) (l:(term)list)) =
           ((functions_term:term->num#num->bool)
            ((Fn:num->(term)list->term) (s':num) (l:(term)list)) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EMPTY_SUBSET; functions_term]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),22;
|miz}));;

let FORALL_TERMS_RAW = Miz3_inline.prove
 (`!s t. terms (functions s) t ==> functions_term t SUBSET (functions s)`,
  ("@binding:Logic/fole.ml:268:4:FORALL_TERMS_RAW:0", {miz|!(s:form->bool) (t:term).
    (terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool))
    (t:term)
    ==> (functions_term:term->num#num->bool) (t:term) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool) [1] by REWRITE_TAC [FORALL_TERMS_STRONG];
|miz}));;

let FORALL_TERMS_INDEXED = Miz3_inline.prove
 (`!l n. ALL (terms (functions s)) l /\ n < LENGTH l
         ==> functions_term (EL n l) SUBSET functions s`,
  ("@binding:Logic/fole.ml:272:4:FORALL_TERMS_INDEXED:0", {miz|parameter s be form->bool;
!(l:(term)list) (n:num).
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool)))
    (l:(term)list) /\
    (n:num) < (LENGTH:(term)list->num) (l:(term)list)
    ==> (functions_term:term->num#num->bool)
        ((EL:num->(term)list->term) (n:num) (l:(term)list)) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool) [1]
proof
  !(n:num).
      (ALL:(term->bool)->(term)list->bool)
      ((terms:(num#num->bool)->term->bool)
      ((functions:(form->bool)->num#num->bool) (s:form->bool)))
      [] /\
      (n:num) < (LENGTH:(term)list->num) []
      ==> (functions_term:term->num#num->bool)
          ((EL:num->(term)list->term) (n:num) []) SUBSET
          (functions:(form->bool)->num#num->bool) (s:form->bool) [2]
    by REWRITE_TAC [ALL; LENGTH; CONJUNCT1 LT];
  !(h:term) (t:(term)list).
      (!(n:num).
           (ALL:(term->bool)->(term)list->bool)
           ((terms:(num#num->bool)->term->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool)))
           (t:(term)list) /\
           (n:num) < (LENGTH:(term)list->num) (t:(term)list)
           ==> (functions_term:term->num#num->bool)
               ((EL:num->(term)list->term) (n:num) (t:(term)list)) SUBSET
               (functions:(form->bool)->num#num->bool) (s:form->bool))
      ==> (!(n:num).
               (ALL:(term->bool)->(term)list->bool)
               ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)))
               ((CONS:term->(term)list->(term)list) (h:term)
               (t:(term)list)) /\
               (n:num) <
               (LENGTH:(term)list->num)
               ((CONS:term->(term)list->(term)list) (h:term)
               (t:(term)list))
               ==> (functions_term:term->num#num->bool)
                   ((EL:num->(term)list->term) (n:num)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (t:(term)list))) SUBSET
                   (functions:(form->bool)->num#num->bool)
                   (s:form->bool)) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !(n:num).
               (ALL:(term->bool)->(term)list->bool)
               ((terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool)))
               (t:(term)list) /\
               (n:num) < (LENGTH:(term)list->num) (t:(term)list)
               ==> (functions_term:term->num#num->bool)
                   ((EL:num->(term)list->term) (n:num) (t:(term)list)) SUBSET
                   (functions:(form->bool)->num#num->bool)
                   (s:form->bool) [4];
    (terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool))
    (h:term) /\
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool)
    ((functions:(form->bool)->num#num->bool) (s:form->bool)))
    (t:(term)list)
    ==> (functions_term:term->num#num->bool) (h:term) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool) [5]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [FORALL_TERMS_RAW]),4;
    ((terms:(num#num->bool)->term->bool)
     ((functions:(form->bool)->num#num->bool) (s:form->bool))
     (h:term) /\
     (ALL:(term->bool)->(term)list->bool)
     ((terms:(num#num->bool)->term->bool)
     ((functions:(form->bool)->num#num->bool) (s:form->bool)))
     (t:(term)list)) /\
    0 < (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list))
    ==> (functions_term:term->num#num->bool)
        ((EL:num->(term)list->term) 0
        ((CONS:term->(term)list->(term)list) (h:term) (t:(term)list))) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LT_SUC; LT_0; EL; HD]),4,5;
    !(n:num).
        (((terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          (h:term) /\
          (ALL:(term->bool)->(term)list->bool)
          ((terms:(num#num->bool)->term->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool)))
          (t:(term)list)) /\
         (n:num) <
         (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list))
         ==> (functions_term:term->num#num->bool)
             ((EL:num->(term)list->term) (n:num)
             ((CONS:term->(term)list->(term)list) (h:term)
             (t:(term)list))) SUBSET
             (functions:(form->bool)->num#num->bool) (s:form->bool))
        ==> ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))
             (h:term) /\
             (ALL:(term->bool)->(term)list->bool)
             ((terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)))
             (t:(term)list)) /\
            (SUC:num->num) (n:num) <
            (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list))
        ==> (functions_term:term->num#num->bool)
            ((EL:num->(term)list->term) ((SUC:num->num) (n:num))
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list))) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool) [7]
    proof
      let n be num;
      assume ((terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool))
              (h:term) /\
              (ALL:(term->bool)->(term)list->bool)
              ((terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool)))
              (t:(term)list)) /\
             (n:num) <
             (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list))
             ==> (functions_term:term->num#num->bool)
                 ((EL:num->(term)list->term) (n:num)
                 ((CONS:term->(term)list->(term)list) (h:term)
                 (t:(term)list))) SUBSET
                 (functions:(form->bool)->num#num->bool) (s:form->bool) [8];
      ((terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool))
       (h:term) /\
       (ALL:(term->bool)->(term)list->bool)
       ((terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool)))
       (t:(term)list)) /\
      (n:num) < (LENGTH:(term)list->num) (t:(term)list)
      ==> (functions_term:term->num#num->bool)
          ((EL:num->(term)list->term) (n:num) (t:(term)list)) SUBSET
          (functions:(form->bool)->num#num->bool) (s:form->bool) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,8;
      ((terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool))
       (h:term) /\
       (ALL:(term->bool)->(term)list->bool)
       ((terms:(num#num->bool)->term->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool)))
       (t:(term)list)) /\
      (n:num) < (LENGTH:(term)list->num) (t:(term)list)
      ==> (functions_term:term->num#num->bool)
          ((EL:num->(term)list->term) (n:num)
          ((TL:(term)list->(term)list)
          ((CONS:term->(term)list->(term)list) (h:term) (t:(term)list)))) SUBSET
          (functions:(form->bool)->num#num->bool) (s:form->bool) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TL]),4,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT_SUC; LT_0; EL; HD]),4,8,10;
    !(n:num).
        ((terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool))
         (h:term) /\
         (ALL:(term->bool)->(term)list->bool)
         ((terms:(num#num->bool)->term->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool)))
         (t:(term)list)) /\
        (n:num) <
        (SUC:num->num) ((LENGTH:(term)list->num) (t:(term)list))
        ==> (functions_term:term->num#num->bool)
            ((EL:num->(term)list->term) (n:num)
            ((CONS:term->(term)list->(term)list) (h:term)
            (t:(term)list))) SUBSET
            (functions:(form->bool)->num#num->bool) (s:form->bool) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; LENGTH; CONJUNCT1 LT]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key theorem.                                                          *)
(* ------------------------------------------------------------------------- *)

let NORMAL_THM = Miz3_inline.prove
 (`(?M:(A->bool)#(num->A list->A)#(num->A list->bool).
        interpretation (language s) M /\
        ~(Dom M = EMPTY) /\
        normal (functions s) M /\
        M satisfies s) <=>
   (?M:(A->bool)#(num->A list->A)#(num->A list->bool).
        interpretation (language s) M /\
        ~(Dom M = EMPTY) /\
        M satisfies (s UNION Eqaxioms (language s)))`,
  ("@binding:Logic/fole.ml:284:4:NORMAL_THM:0", {miz|parameter s be form->bool;
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     interpretation (language s)
     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
     ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) = {}) /\
     normal (functions s)
     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies s) =
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     interpretation (language s)
     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
     ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) = {}) /\
     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
     s UNION Eqaxioms (language s)) [1]
proof
  !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies s
      ==> normal (functions s)
          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> interpretation (language s)
          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language s)
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~(Dom
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               s /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {!! 0 (V 0 === V 0)} /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {!! 0
                (!! 1
                (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {Eqaxiom_Func fa | fa IN FST (language s)} /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               {Eqaxiom_Pred pa | pa IN SND (language s)}) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume M satisfies s [3];
    assume normal (functions s) M [4];
    assume ~(Dom M = {}) [5];
    assume interpretation (language s) M [6];
    !v p. p = !! 0 (V 0 === V 0) ==> valuation M v ==> holds M v p [7]
    proof
      let v be num->A;
      let p be form;
      assume p = !! 0 (V 0 === V 0) [8];
      assume valuation M v [9];
      p = !! 0 (V 0 === V 0)
      ==> valuation M v
      ==> M satisfies s
      ==> (!s' t v.
               valuation M v /\
               s' IN terms (functions s) /\
               t IN terms (functions s)
               ==> holds M v (s' === t) =
                   termval M v s' =
                   termval M v t)
      ==> holds M v (!! 0 (V 0 === V 0)) [10]
      proof
        assume p = !! 0 (V 0 === V 0) [11];
        assume valuation M v [12];
        assume M satisfies s [13];
        assume !s' t v.
                   valuation M v /\
                   s' IN terms (functions s) /\
                   t IN terms (functions s)
                   ==> holds M v (s' === t) =
                       termval M v s' =
                       termval M v t [14];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [holds; IN; terms_RULES; VALUATION_VALMOD]),6,5,14,13,12,11;
      holds M v (!! 0 (V 0 === V 0)) [15] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [normal])),6,5,4,3,9,8,10;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,15;
    !v p.
    p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
    ==> valuation M v
    ==> holds M v p [16]
    proof
      let v be num->A;
      let p be form;
      assume p =
             !! 0
             (!! 1
             (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) [17];
      assume valuation M v [18];
      p =
      !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
      ==> valuation M v
      ==> M satisfies s
      ==> (!s' t v.
               valuation M v /\
               s' IN terms (functions s) /\
               t IN terms (functions s)
               ==> holds M v (s' === t) =
                   termval M v s' =
                   termval M v t)
      ==> holds M v
          (!! 0
          (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) [19]
      proof
        assume p =
               !! 0
               (!! 1
               (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) [20];
        assume valuation M v [21];
        assume M satisfies s [22];
        assume !s' t v.
                   valuation M v /\
                   s' IN terms (functions s) /\
                   t IN terms (functions s)
                   ==> holds M v (s' === t) =
                       termval M v s' =
                       termval M v t [23];
        !a.
            Dom M a
            ==> (!a'.
                     Dom M a'
                     ==> (!a''.
                              Dom M a''
                              ==> holds M
                                  (valmod (2,a'')
                                  (valmod (1,a') (valmod (0,a) v)))
                                  (V 0 === V 1)
                              ==> holds M
                                  (valmod (2,a'')
                                  (valmod (1,a') (valmod (0,a) v)))
                                  (V 2 === V 1)
                              ==> holds M
                                  (valmod (2,a'')
                                  (valmod (1,a') (valmod (0,a) v)))
                                  (V 0 === V 2))) [24] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 4))
  [IN; terms_RULES; VALUATION_VALMOD]),6,5,23,22,21,20;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; IN]),6,5,23,22,21,20,24;
      holds M v
      (!! 0
      (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [normal])),6,5,4,3,18,17,19;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,18,17,25;
    !fa v p.
    p = Eqaxiom_Func fa
    ==> fa IN FST (language s)
    ==> valuation M v
    ==> holds M v p [26]
    proof
      let fa be num#num;
      let v be num->A;
      let p be form;
      assume p = Eqaxiom_Func fa [27];
      assume fa IN FST (language s) [28];
      assume valuation M v [29];
      p = Eqaxiom_Func (FST fa,SND fa)
      ==> FST fa,SND fa IN FST (language s)
      ==> (!v.
               valuation M v
               ==> holds M v (Eqaxiom_Func (FST fa,SND fa))) [30]
      proof
        assume p = Eqaxiom_Func (FST fa,SND fa) [31];
        assume FST fa,SND fa IN FST (language s) [32];
        p = Eqaxiom_Func fa
        ==> fa IN functions s
        ==> M satisfies s
        ==> (!s' t v.
                 valuation M v /\
                 s' IN terms (functions s) /\
                 t IN terms (functions s)
                 ==> holds M v (s' === t) =
                     termval M v s' =
                     termval M v t)
        ==> ~(Dom M = {})
        ==> interpretation (functions s,predicates s) M
        ==> (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&)
                      (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                     True)
                 ==> holds M v
                     (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                      Fn (FST fa) (MAP SND (Varpairs (SND fa))))) [33]
        proof
          assume p = Eqaxiom_Func fa [34];
          assume fa IN functions s [35];
          assume M satisfies s [36];
          assume !s' t v.
                     valuation M v /\
                     s' IN terms (functions s) /\
                     t IN terms (functions s)
                     ==> holds M v (s' === t) =
                         termval M v s' =
                         termval M v t [37];
          assume ~(Dom M = {}) [38];
          assume interpretation (functions s,predicates s) M [39];
          !v.
              valuation M v
              ==> holds M v
                  (ITLIST (&&)
                   (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                  True)
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [40]
          proof
            let v be num->A;
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                True)
            ==> holds M v
                (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [41]
            proof
              assume valuation M v [42];
              ALL (terms (functions s)) (MAP FST (Varpairs 0)) [43] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42;
              !n.
                  ALL (terms (functions s)) (MAP FST (Varpairs n))
                  ==> ALL (terms (functions s))
                      (MAP FST (Varpairs (SUC n))) [44]
              proof
                let n be num;
                assume ALL (terms (functions s)) (MAP FST (Varpairs n)) [45];
                terms (functions s) (V (2 * n)) [46] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),39,38,37,36,35,34,42,45;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42,45,46;
              !n. ALL (terms (functions s)) (MAP FST (Varpairs n)) [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,43,44;
              ALL (terms (functions s)) (MAP FST (Varpairs (SND fa))) [48] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,47;
              FST fa,LENGTH (MAP FST (Varpairs (SND fa))) IN
              functions s /\
              ALL (terms (functions s)) (MAP FST (Varpairs (SND fa))) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP; LENGTH_VARPAIRS]),39,38,37,36,35,34,42,48;
              terms (functions s)
              (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) [50] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES))),39,38,37,36,35,34,42,49;
              ALL (terms (functions s)) (MAP SND (Varpairs 0)) [51] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42;
              !n.
                  ALL (terms (functions s)) (MAP SND (Varpairs n))
                  ==> ALL (terms (functions s))
                      (MAP SND (Varpairs (SUC n))) [52]
              proof
                let n be num;
                assume ALL (terms (functions s)) (MAP SND (Varpairs n)) [53];
                terms (functions s) (V (2 * n + 1)) [54] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),39,38,37,36,35,34,42,53;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42,53,54;
              !n. ALL (terms (functions s)) (MAP SND (Varpairs n)) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,51,52;
              ALL (terms (functions s)) (MAP SND (Varpairs (SND fa))) [56] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,55;
              FST fa,LENGTH (MAP SND (Varpairs (SND fa))) IN
              functions s /\
              ALL (terms (functions s)) (MAP SND (Varpairs (SND fa))) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP; LENGTH_VARPAIRS]),39,38,37,36,35,34,42,56;
              terms (functions s)
              (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES))),39,38,37,36,35,34,42,57;
              terms (functions s)
              (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) /\
              terms (functions s)
              (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [59] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),39,38,37,36,35,34,42,50,58;
              valuation M v /\
              Fn (FST fa) (MAP FST (Varpairs (SND fa))) IN
              terms (functions s) /\
              Fn (FST fa) (MAP SND (Varpairs (SND fa))) IN
              terms (functions s) [60] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN]),39,38,37,36,35,34,42,59;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs 0)
              ==> MAP (termval M v o FST) (Varpairs 0) =
                  MAP (termval M v o SND) (Varpairs 0) [61] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),39,38,37,36,35,34,42;
              !n.
                  (ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                   ==> MAP (termval M v o FST) (Varpairs n) =
                       MAP (termval M v o SND) (Varpairs n))
                  ==> ALL (holds M v o (\(s,t). s === t))
                      (Varpairs (SUC n))
                  ==> MAP (termval M v o FST) (Varpairs (SUC n)) =
                      MAP (termval M v o SND) (Varpairs (SUC n)) [62]
              proof
                let n be num;
                assume ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                       ==> MAP (termval M v o FST) (Varpairs n) =
                           MAP (termval M v o SND) (Varpairs n) [63];
                holds M v (V (2 * n) === V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS (termval M v (V (2 * n)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS (termval M v (V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [64] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [terms_RULES; IN]),39,38,37,36,35,34,42,63;
                (holds M v o (\(s,t). s === t))
                (V (2 * n),V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS
                    ((termval M v o FST) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS
                    ((termval M v o SND) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [65] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),39,38,37,36,35,34,42,63,64;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),39,38,37,36,35,34,42,63,65;
              !n.
                  ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                  ==> MAP (termval M v o FST) (Varpairs n) =
                      MAP (termval M v o SND) (Varpairs n) [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,61,62;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> MAP (termval M v o FST) (Varpairs (SND fa)) =
                  MAP (termval M v o SND) (Varpairs (SND fa)) [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,66;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> Fun M (FST fa)
                  (MAP (termval M v o FST) (Varpairs (SND fa))) =
                  Fun M (FST fa)
                  (MAP (termval M v o SND) (Varpairs (SND fa))) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ AP_TERM_TAC (MP_TAC th))),39,38,37,36,35,34,42,67;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> Fun M (FST fa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND fa)))) =
                  Fun M (FST fa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND fa)))) [69] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),39,38,37,36,35,34,42,68;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> termval M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) =
                  termval M v
                  (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),39,38,37,36,35,34,42,69;
              holds M v
              (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
               Fn (FST fa) (MAP SND (Varpairs (SND fa)))) =
              termval M v (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) =
              termval M v (Fn (FST fa) (MAP SND (Varpairs (SND fa))))
              ==> ALL (holds M v o (\(s,t). s === t))
                  (Varpairs (SND fa))
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [71] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),39,38,37,36,35,34,42,70;
              (valuation M v /\
               Fn (FST fa) (MAP FST (Varpairs (SND fa))) IN
               terms (functions s) /\
               Fn (FST fa) (MAP SND (Varpairs (SND fa))) IN
               terms (functions s)
               ==> holds M v
                   (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                    Fn (FST fa) (MAP SND (Varpairs (SND fa)))) =
                   termval M v
                   (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) =
                   termval M v
                   (Fn (FST fa) (MAP SND (Varpairs (SND fa)))))
              ==> ALL (holds M v o (\(s,t). s === t))
                  (Varpairs (SND fa))
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),39,38,37,36,35,34,42,60,71;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [73] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "Fn (FST fa) (MAP FST (Varpairs (SND fa)))";
        parse_term "Fn (FST fa) (MAP SND (Varpairs (SND fa)))";
        parse_term "v:num->A"]))),39,38,37,36,35,34,42,72;
              ALL (holds M v)
              (MAP (\(s,t). s === t) (Varpairs (SND fa)))
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),39,38,37,36,35,34,42,73;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ANDS]),39,38,37,36,35,34,42,74;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),39,38,37,36,35,34,41;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),39,38,37,36,35,34,40;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                True)
            ==> holds M v
                (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [75] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [language; normal])),6,5,4,3,32,31,33;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                 True -->
                 Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds]),6,5,4,3,32,31,75;
        !v.
            valuation M v
            ==> holds M v
                (uclose
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                 True -->
                 Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa))))) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_UCLOSE_ALL),6,5,4,3,32,31,76;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [Eqaxiom_Func]),6,5,4,3,32,31,77;
      !v. valuation M v ==> holds M v (Eqaxiom_Func fa) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST_ALL_TAC (SYM (ISPEC (parse_term "fa:num#num") PAIR))),6,5,4,3,28,27,30;
      valuation M v ==> holds M v (Eqaxiom_Func fa) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,28,27,78;
      holds M v (Eqaxiom_Func fa) [80] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M (v:num->A)")),6,5,4,3,29,28,27,79;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,29,28,27,80;
    !pa v p.
    p = Eqaxiom_Pred pa
    ==> pa IN SND (language s)
    ==> valuation M v
    ==> holds M v p [81]
    proof
      let pa be num#num;
      let v be num->A;
      let p be form;
      assume p = Eqaxiom_Pred pa [82];
      assume pa IN SND (language s) [83];
      assume valuation M v [84];
      p = Eqaxiom_Pred (FST pa,SND pa)
      ==> FST pa,SND pa IN SND (language s)
      ==> (!v.
               valuation M v
               ==> holds M v (Eqaxiom_Pred (FST pa,SND pa))) [85]
      proof
        assume p = Eqaxiom_Pred (FST pa,SND pa) [86];
        assume FST pa,SND pa IN SND (language s) [87];
        p = Eqaxiom_Pred pa
        ==> pa IN predicates s
        ==> M satisfies s
        ==> (!s' t v.
                 valuation M v /\
                 s' IN terms (functions s) /\
                 t IN terms (functions s)
                 ==> holds M v (s' === t) =
                     termval M v s' =
                     termval M v t)
        ==> ~(Dom M = {})
        ==> interpretation (functions s,predicates s) M
        ==> (!v.
                 valuation M v
                 ==> holds M v
                     (ITLIST (&&)
                      (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                     True)
                 ==> Pred M (FST pa)
                     (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                     Pred M (FST pa)
                     (MAP (termval M v) (MAP SND (Varpairs (SND pa))))) [88]
        proof
          assume p = Eqaxiom_Pred pa [89];
          assume pa IN predicates s [90];
          assume M satisfies s [91];
          assume !s' t v.
                     valuation M v /\
                     s' IN terms (functions s) /\
                     t IN terms (functions s)
                     ==> holds M v (s' === t) =
                         termval M v s' =
                         termval M v t [92];
          assume ~(Dom M = {}) [93];
          assume interpretation (functions s,predicates s) M [94];
          !v.
              valuation M v
              ==> holds M v
                  (ITLIST (&&)
                   (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                  True)
              ==> Pred M (FST pa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                  Pred M (FST pa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [95]
          proof
            let v be num->A;
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                True)
            ==> Pred M (FST pa)
                (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                Pred M (FST pa)
                (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [96]
            proof
              assume valuation M v [97];
              ALL (holds M v o (\(s,t). s === t)) (Varpairs 0)
              ==> MAP (termval M v o FST) (Varpairs 0) =
                  MAP (termval M v o SND) (Varpairs 0) [98] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),94,93,92,91,90,89,97;
              !n.
                  (ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                   ==> MAP (termval M v o FST) (Varpairs n) =
                       MAP (termval M v o SND) (Varpairs n))
                  ==> ALL (holds M v o (\(s,t). s === t))
                      (Varpairs (SUC n))
                  ==> MAP (termval M v o FST) (Varpairs (SUC n)) =
                      MAP (termval M v o SND) (Varpairs (SUC n)) [99]
              proof
                let n be num;
                assume ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                       ==> MAP (termval M v o FST) (Varpairs n) =
                           MAP (termval M v o SND) (Varpairs n) [100];
                holds M v (V (2 * n) === V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS (termval M v (V (2 * n)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS (termval M v (V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [101] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [terms_RULES; IN]),94,93,92,91,90,89,97,100;
                (holds M v o (\(s,t). s === t))
                (V (2 * n),V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS
                    ((termval M v o FST) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS
                    ((termval M v o SND) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [102] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),94,93,92,91,90,89,97,100,101;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),94,93,92,91,90,89,97,100,102;
              !n.
                  ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                  ==> MAP (termval M v o FST) (Varpairs n) =
                      MAP (termval M v o SND) (Varpairs n) [103] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),94,93,92,91,90,89,97,98,99;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> MAP (termval M v o FST) (Varpairs (SND pa)) =
                  MAP (termval M v o SND) (Varpairs (SND pa)) [104] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(pa:num#num)"), (parse_term "n:num"))),94,93,92,91,90,89,97,103;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> Pred M (FST pa)
                  (MAP (termval M v o FST) (Varpairs (SND pa))) =
                  Pred M (FST pa)
                  (MAP (termval M v o SND) (Varpairs (SND pa))) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ AP_TERM_TAC (MP_TAC th))),94,93,92,91,90,89,97,104;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> Pred M (FST pa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                  Pred M (FST pa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),94,93,92,91,90,89,97,105;
              ALL (holds M v)
              (MAP (\(s,t). s === t) (Varpairs (SND pa)))
              ==> Pred M (FST pa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                  Pred M (FST pa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [107] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),94,93,92,91,90,89,97,106;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ANDS]),94,93,92,91,90,89,97,107;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),94,93,92,91,90,89,96;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),94,93,92,91,90,89,95;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                True)
            ==> Pred M (FST pa)
                (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                Pred M (FST pa)
                (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [108] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [language; normal])),6,5,4,3,87,86,88;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                 True -->
                 (Atom (FST pa) (MAP FST (Varpairs (SND pa))) <->
                  Atom (FST pa) (MAP SND (Varpairs (SND pa))))) [109] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),6,5,4,3,87,86,108;
        !v.
            valuation M v
            ==> holds M v
                (uclose
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                 True -->
                 (Atom (FST pa) (MAP FST (Varpairs (SND pa))) <->
                  Atom (FST pa) (MAP SND (Varpairs (SND pa)))))) [110] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_UCLOSE_ALL),6,5,4,3,87,86,109;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [Eqaxiom_Pred]),6,5,4,3,87,86,110;
      !v. valuation M v ==> holds M v (Eqaxiom_Pred pa) [111] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST_ALL_TAC (SYM (ISPEC (parse_term "pa:num#num") PAIR))),6,5,4,3,83,82,85;
      valuation M v ==> holds M v (Eqaxiom_Pred pa) [112] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,83,82,111;
      holds M v (Eqaxiom_Pred pa) [113] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M (v:num->A)")),6,5,4,3,84,83,82,112;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,84,83,82,113;
    (!v p. valuation M v /\ p = !! 0 (V 0 === V 0) ==> holds M v p) /\
    (!v p.
    valuation M v /\
    p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
    ==> holds M v p) /\
    (!v p.
    valuation M v /\ (?fa. fa IN FST (language s) /\ p = Eqaxiom_Func fa)
    ==> holds M v p) /\
    (!v p.
    valuation M v /\ (?pa. pa IN SND (language s) /\ p = Eqaxiom_Pred pa)
    ==> holds M v p) [114] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),6,5,4,3,7,16,26,81;
    (!v p. valuation M v /\ p IN {!! 0 (V 0 === V 0)} ==> holds M v p) /\
    (!v p.
    valuation M v /\
    p IN {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
    ==> holds M v p) /\
    (!v p.
    valuation M v /\ p IN {Eqaxiom_Func fa | fa IN FST (language s)}
    ==> holds M v p) /\
    (!v p.
    valuation M v /\ p IN {Eqaxiom_Pred pa | pa IN SND (language s)}
    ==> holds M v p) [115] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),6,5,4,3,114;
    M satisfies {!! 0 (V 0 === V 0)} /\
    M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
    M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)} [116] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),6,5,4,3,115;
    interpretation (language s) M /\
    ~(Dom M = {}) /\
    M satisfies s /\
    M satisfies {!! 0 (V 0 === V 0)} /\
    M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
    M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)} [117] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,116;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")),6,5,4,3,117;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       normal (functions s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       s)
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language s)
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           s /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           {!! 0 (V 0 === V 0)} /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           {!! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           {Eqaxiom_Func fa | fa IN FST (language s)} /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           {Eqaxiom_Pred pa | pa IN SND (language s)}) [118] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
      {Eqaxiom_Pred pa | pa IN SND (language s)}
      ==> (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          {Eqaxiom_Func fa | fa IN FST (language s)}
      ==> (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          {!! 0
           (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
      ==> (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          {!! 0 (V 0 === V 0)}
      ==> (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          s
      ==> ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> interpretation (language s)
          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
      ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language s)
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~(Dom
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               normal (functions s)
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               s) [119]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)} [120];
    assume M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} [121];
    assume M satisfies
           {!! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} [122];
    assume M satisfies {!! 0 (V 0 === V 0)} [123];
    assume M satisfies s [124];
    assume ~(Dom M = {}) [125];
    assume interpretation (language s) M [126];
    !equiv.
    (\a b.
    a IN Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    b IN Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    Pred (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) 0 [a; b]) =
    equiv
    ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       normal (functions s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       s) [127]
    proof
      let equiv be A->A->bool;
      assume (\a b. a IN Dom M /\ b IN Dom M /\ Pred M 0 [a; b]) =
             equiv [128];
      !canonize.
          (\a. @b. equiv a b) = canonize
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   interpretation (language s)
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~(Dom
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   normal (functions s)
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   s) [129]
      proof
        let canonize be A->A;
        assume (\a. @b. equiv a b) = canonize [130];
        !M'.
            {a | a IN
                 Dom
                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 a = canonize a},
            (\f l.
                 canonize
                 (Fun
                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  f
                 l)),
            Pred (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            M'
            ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language s)
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                     ~(Dom
                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                       {}) /\
                     normal (functions s)
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                     s) [131]
        proof
          let M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
          assume {a | a IN Dom M /\ a = canonize a},
                 (\f l. canonize (Fun M f l)),
                 Pred M =
                 M' [132];
          !a. equiv a a = (a IN Dom M) [133]
          proof
            let a be A;
            a IN Dom M
            ==> (a IN Dom M
                 ==> (!a'.
                          a' IN Dom M
                          ==> Pred M 0
                              (MAP (termval M (valmod (0,a') (\x. a)))
                              [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [134]
            proof
              assume a IN Dom M [135];
              ((a IN Dom M
               ==> Pred M 0
                   (MAP (termval M (valmod (0,a) (\x. a))) [V 0; V 0]))
              ==> Pred M 0 [a; a]) [136] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MAP; termval; valmod]),126,125,124,122,121,120,128,130,132,135;
              ((!a'.
                   a' IN Dom M
                   ==> Pred M 0
                       (MAP (termval M (valmod (0,a') (\x. a)))
                       [V 0; V 0]))
              ==> Pred M 0 [a; a]) [137] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),126,125,124,122,121,120,128,130,132,135,136;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,122,121,120,128,130,132,135,137;
            ~(a IN Dom M)
            ==> (a IN Dom M
                 ==> (!a'.
                          a' IN Dom M
                          ==> Pred M 0
                              (MAP (termval M (valmod (0,a') (\x. a)))
                              [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [138]
            proof
              assume ~(a IN Dom M) [139];
              qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,122,121,120,128,130,132,139;
            (a IN Dom M
             ==> (!a'.
                      a' IN Dom M
                      ==> Pred M 0
                          (MAP (termval M (valmod (0,a') (\x. a)))
                          [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:A IN Dom(M)")),126,125,124,122,121,120,128,130,132,134,138;
            (a IN Dom M /\
             !! 0 (Atom 0 [V 0; V 0]) = !! 0 (Atom 0 [V 0; V 0])
             ==> (!a'.
                      a' IN Dom M
                      ==> Pred M 0
                          (MAP (termval M (valmod (0,a') (\x. a)))
                          [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [141] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,122,121,120,128,130,132,140;
            (!p.
                 a IN Dom M /\ p = !! 0 (Atom 0 [V 0; V 0])
                 ==> (!a'.
                          a' IN Dom M
                          ==> Pred M 0
                              (MAP (termval M (valmod (0,a') (\x. a)))
                              [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [142] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "!!0 (Atom 0 [V 0; V 0])")))),126,125,124,122,121,120,128,130,132,141;
            (!p.
                 a IN Dom M /\ p = !! 0 (V 0 === V 0)
                 ==> (!a'.
                          a' IN Dom M
                          ==> holds M (valmod (0,a') (\x. a))
                              (V 0 === V 0)))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [143] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; holds]),126,125,124,122,121,120,128,130,132,142;
            (!p.
                 a IN Dom M /\ p = !! 0 (V 0 === V 0)
                 ==> holds M (\x. a) p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [144] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [holds]),126,125,124,122,121,120,128,130,132,143;
            (!p.
                 valuation M (\x. a) /\ p = !! 0 (V 0 === V 0)
                 ==> holds M (\x. a) p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [145] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,122,121,120,128,130,132,144;
            (!v p.
                 valuation M v /\ p = !! 0 (V 0 === V 0)
                 ==> holds M v p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [146] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:num. a:A")))),126,125,124,122,121,120,128,130,132,145;
            M satisfies {!! 0 (V 0 === V 0)}
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [147] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,122,121,120,128,130,132,146;
            (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
            (a IN Dom M) [148] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies { (!!0 (V 0 === V 0)) }")),126,125,124,123,122,121,120,128,130,132,147;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,148;
          (!a. equiv a a = (a IN Dom M))
          ==> interpretation (language s) M' /\
              ~(Dom M' = {}) /\
              (!s' t v.
                   valuation M' v /\
                   s' IN terms (functions s) /\
                   t IN terms (functions s)
                   ==> holds M' v (s' === t) =
                       termval M' v s' =
                       termval M' v t) /\
              M' satisfies s [149]
          proof
            assume !a. equiv a a = (a IN Dom M) [150];
            !a. equiv a (@b. equiv a b) = (a IN Dom M) [151]
            proof
              let a be A;
              (?b. equiv a b) = (a IN Dom M) [152] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV SELECT_CONV)),126,125,124,123,122,121,120,128,130,132,150,152;
            !a. equiv a (canonize a) = (a IN Dom M) [153] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,125,124,123,122,121,120,128,130,132,150,151;
            (!a. equiv a (canonize a) = (a IN Dom M))
            ==> interpretation (language s) M' /\
                ~(Dom M' = {}) /\
                (!s' t v.
                     valuation M' v /\
                     s' IN terms (functions s) /\
                     t IN terms (functions s)
                     ==> holds M' v (s' === t) =
                         termval M' v s' =
                         termval M' v t) /\
                M' satisfies s [154]
            proof
              assume !a. equiv a (canonize a) = (a IN Dom M) [155];
              !b a c. equiv a b ==> equiv c b ==> equiv a c [156]
              proof
                let b a c be A;
                (Pred M 0 [a; b]
                ==> b IN Dom M
                ==> a IN Dom M
                ==> c IN Dom M /\ b IN Dom M /\ Pred M 0 [c; b]
                ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [157]
                proof
                  assume (Pred M 0 [a; b]) [158];
                  assume b IN Dom M [159];
                  assume a IN Dom M [160];
                  (Pred M 0 [c; b]
                  ==> c IN Dom M
                  ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [161]
                  proof
                    assume (Pred M 0 [c; b]) [162];
                    assume c IN Dom M [163];
                    ((!a'.
                         a' IN Dom M
                         ==> (!a''.
                                  a'' IN Dom M
                                  ==> (!a'''.
                                           a''' IN Dom M
                                           ==> Pred M 0 [a'; a'']
                                           ==> Pred M 0 [a'''; a'']
                                           ==> Pred M 0 [a'; a'''])))
                    ==> Pred M 0 [a; c]) [164] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162;
                    ((!! 0
                     (!! 1
                     (!! 2
                     (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) =
                     !! 0
                     (!! 1
                     (!! 2
                     (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
                     ==> holds M (valmod (0,a) (valmod (1,b) (\n. c)))
                         (!! 0
                         (!! 1
                         (!! 2
                         (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))))
                    ==> Pred M 0 [a; c]) [165] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; valmod; Equal_DEF; MAP; termval; ARITH_EQ]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,164;
                    ((!p.
                         p =
                         !! 0
                         (!! 1
                         (!! 2
                         (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
                         ==> holds M
                             (valmod (0,a) (valmod (1,b) (\n. c)))
                             (!! 0
                             (!! 1
                             (!! 2
                             (V 0 === V 1 -->
                              V 2 === V 1 -->
                              V 0 === V 2)))))
                    ==> Pred M 0 [a; c]) [166] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "!!0 (!!1 (!!2 (V 0 === V 1 --> (V 2 === V 1 --> V 0 === V 2))))")))),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,165;
                    ((!p.
                         valuation M
                         (valmod (0,a) (valmod (1,b) (\n. c))) /\
                         p =
                         !! 0
                         (!! 1
                         (!! 2
                         (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
                         ==> holds M
                             (valmod (0,a) (valmod (1,b) (\n. c)))
                             p)
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [167] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VALUATION_VALMOD; valuation]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,166;
                    ((!v p.
                         valuation M v /\
                         p =
                         !! 0
                         (!! 1
                         (!! 2
                         (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
                         ==> holds M v p)
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [168] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "valmod (0,a) (valmod (1,b) (\\n. c:A))")))),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,167;
                    (M satisfies
                    {!! 0
                     (!! 1
                     (!! 2
                     (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [169] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,168;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies\n                 { (!!0 (!!1 (!!2\n                      (V 0 === V 1 --> (V 2 === V 1 --> V 0 === V 2))))) }")),126,125,124,123,122,121,120,128,130,132,150,155,160,159,158,163,162,169;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,160,159,158,161;
                (a IN Dom M /\ b IN Dom M /\ Pred M 0 [a; b]
                ==> c IN Dom M /\ b IN Dom M /\ Pred M 0 [c; b]
                ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,157;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,170;
              !a b c. equiv a b ==> equiv c b ==> equiv a c [171] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,156;
              (!a b c. equiv a b ==> equiv c b ==> equiv a c)
              ==> interpretation (language s) M' /\
                  ~(Dom M' = {}) /\
                  (!s' t v.
                       valuation M' v /\
                       s' IN terms (functions s) /\
                       t IN terms (functions s)
                       ==> holds M' v (s' === t) =
                           termval M' v s' =
                           termval M' v t) /\
                  M' satisfies s [172]
              proof
                assume !a b c. equiv a b ==> equiv c b ==> equiv a c [173];
                !a b. equiv a b ==> equiv b a [174] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173;
                (!a b. equiv a b ==> equiv b a)
                ==> interpretation (language s) M' /\
                    ~(Dom M' = {}) /\
                    (!s' t v.
                         valuation M' v /\
                         s' IN terms (functions s) /\
                         t IN terms (functions s)
                         ==> holds M' v (s' === t) =
                             termval M' v s' =
                             termval M' v t) /\
                    M' satisfies s [175]
                proof
                  assume !a b. equiv a b ==> equiv b a [176];
                  !a b. equiv a b ==> canonize a = canonize b [177]
                  proof
                    let a b be A;
                    assume equiv a b [178];
                    !b'. equiv a b' = equiv b b' [179]
                    proof
                      let b' be A;
                      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178;
                    (\b. equiv a b) = (\b'. equiv b b') [180] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,179;
                    (@b. equiv a b) = (@b'. equiv b b') [181] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,180;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,181;
                  (!a b. equiv a b ==> canonize a = canonize b)
                  ==> interpretation (language s) M' /\
                      ~(Dom M' = {}) /\
                      (!s' t v.
                           valuation M' v /\
                           s' IN terms (functions s) /\
                           t IN terms (functions s)
                           ==> holds M' v (s' === t) =
                               termval M' v s' =
                               termval M' v t) /\
                      M' satisfies s [182]
                  proof
                    assume !a b. equiv a b ==> canonize a = canonize b [183];
                    !a.
                        a IN Dom M
                        ==> (?x.
                                 x IN
                                 {a | a IN Dom M /\ a = canonize a}) [184]
                    proof
                      let a be A;
                      assume a IN Dom M [185];
                      ((!a'. a' IN Dom M ==> Pred M 0 [a'; a'])
                      ==> Pred M 0 [a; a]) [186] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),126,124,122,121,120,128,130,132,150,155,173,176,183,185,185;
                      (holds M (\n. a) (!! 0 (V 0 === V 0))
                      ==> Pred M 0 [a; a]) [187] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; Equal_DEF; MAP; termval; valmod]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,186;
                      ((valuation M (\n. a) /\
                       !! 0 (V 0 === V 0) = !! 0 (V 0 === V 0)
                       ==> holds M (\n. a) (!! 0 (V 0 === V 0)))
                      ==> Pred M 0 [a; a]) [188] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,187;
                      ((!v p.
                           valuation M v /\ p = !! 0 (V 0 === V 0)
                           ==> holds M v p)
                      ==> Pred M 0 [a; a]) [189] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "\\n:num. a:A"; parse_term "!! 0 (V 0 === V 0)"]))),126,124,122,121,120,128,130,132,150,155,173,176,183,185,188;
                      (M satisfies {!! 0 (V 0 === V 0)}
                      ==> Pred M 0 [a; a]) [190] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,189;
                      (Pred M 0 [a; a]) [191] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies\n               { (!!0 (V 0 === V 0)) }")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,190;
                      (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) [192] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,191;
                      equiv a a [193] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,192;
                      ?b. equiv a b [194] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,193;
                      equiv a (@b. equiv a b) [195] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,194;
                      equiv a (canonize a) [196] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,195;
                      canonize a IN Dom M /\
                      canonize a = canonize (canonize a) [197] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(equiv:A->A->bool) a (canonize a)")
  (fun th -> ASM_MESON_TAC [th])),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,196;
                      canonize a IN {a | a IN Dom M /\ a = canonize a} [198] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,197;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(canonize:A->A) a")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,198;
                    (?x. x IN Dom M)
                    ==> (?x. x IN {a | a IN Dom M /\ a = canonize a}) [199] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),126,124,123,122,121,120,128,130,132,150,155,173,176,183,184;
                    ~(Dom M = {})
                    ==> ~({a | a IN Dom M /\ a = canonize a} = {}) [200] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM]),126,124,123,122,121,120,128,130,132,150,155,173,176,183,199;
                    ~({a | a IN Dom M /\ a = canonize a} = {}) [201] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(Dom M :A->bool = EMPTY)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,200;
                    ~(Dom
                      ({a | a IN Dom M /\ a = canonize a},
                       (\f l. canonize (Fun M f l)),
                       Pred M) =
                      {}) [202] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,201;
                    ~(Dom M' = {}) [203] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,202;
                    ~(Dom M' = {})
                    ==> interpretation (language s) M' /\
                        ~(Dom M' = {}) /\
                        (!s' t v.
                             valuation M' v /\
                             s' IN terms (functions s) /\
                             t IN terms (functions s)
                             ==> holds M' v (s' === t) =
                                 termval M' v s' =
                                 termval M' v t) /\
                        M' satisfies s [204]
                    proof
                      assume ~(Dom M' = {}) [205];
                      !f l.
                          ALL
                          (\x. x IN {a | a IN Dom M /\ a = canonize a})
                          l
                          ==> f,LENGTH l IN functions s
                          ==> canonize (Fun M f l) IN
                              {a | a IN Dom M /\ a = canonize a} [206]
                      proof
                        let f be num;
                        let l be (A)list;
                        assume ALL
                               (\x.
                                    x IN
                                    {a | a IN Dom M /\ a = canonize a})
                               l [207];
                        assume f,LENGTH l IN functions s [208];
                        !x.
                            MEM x l /\ x IN Dom M /\ x = canonize x
                            ==> x IN Dom M [209] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207;
                        !x.
                            MEM x l /\
                            (\x.
                                 x IN
                                 {a | a IN Dom M /\ a = canonize a})
                            x
                            ==> (\x. x IN Dom M) x [210] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,209;
                        ?P.
                            (!x. MEM x l /\ P x ==> (\x. x IN Dom M) x) /\
                            ALL P l [211] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,210;
                        ALL (\x. x IN Dom M) l [212] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,211;
                        f,LENGTH l IN functions s /\
                        ALL (\x. x IN Dom M) l [213] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,212;
                        Fun M f l IN Dom M [214] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,213;
                        equiv (Fun M f l) (canonize (Fun M f l)) [215] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,214;
                        canonize (Fun M f l) IN Dom M /\
                        canonize (Fun M f l) =
                        canonize (canonize (Fun M f l)) [216] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "(equiv:A->A->bool) (Fun M f l) (canonize (Fun M f l))")
  (fun th -> ASM_MESON_TAC [th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,215;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,216;
                      !f l.
                          f,LENGTH l IN functions s /\
                          ALL
                          (\x. x IN {a | a IN Dom M /\ a = canonize a})
                          l
                          ==> canonize (Fun M f l) IN
                              {a | a IN Dom M /\ a = canonize a} [217] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,206;
                      !f l.
                          f,LENGTH l IN functions s /\
                          ALL
                          (\x.
                               x IN
                               Dom
                               ({a | a IN Dom M /\ a = canonize a},
                                (\f l. canonize (Fun M f l)),
                                Pred M))
                          l
                          ==> Fun
                              ({a | a IN Dom M /\ a = canonize a},
                               (\f l. canonize (Fun M f l)),
                               Pred M)
                              f
                              l IN
                              Dom
                              ({a | a IN Dom M /\ a = canonize a},
                               (\f l. canonize (Fun M f l)),
                               Pred M) [218] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,217;
                      !f l.
                          f,LENGTH l IN functions s /\
                          ALL (\x. x IN Dom M') l
                          ==> Fun M' f l IN Dom M' [219] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,218;
                      interpretation (language s) M' [220] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,219;
                      interpretation (language s) M'
                      ==> (!s' t v.
                               valuation M' v /\
                               s' IN terms (functions s) /\
                               t IN terms (functions s)
                               ==> holds M' v (s' === t) =
                                   termval M' v s' =
                                   termval M' v t) /\
                          M' satisfies s [221]
                      proof
                        assume interpretation (language s) M' [222];
                        !v.
                            valuation M v
                            ==> (!t.
                                     t IN terms (functions s)
                                     ==> termval M' (canonize o v) t =
                                         canonize (termval M v t)) [223]
                        proof
                          let v be num->A;
                          (!x. v x IN Dom M)
                          ==> (!t.
                                   t IN terms (functions s)
                                   ==> termval
                                       ({a | a IN Dom M /\
                                             a = canonize a},
                                        (\f l. canonize (Fun M f l)),
                                        Pred M)
                                       (canonize o v)
                                       t =
                                       canonize (termval M v t)) [224]
                          proof
                            assume !x. v x IN Dom M [225];
                            !f l.
                                ALL
                                (\t.
                                     t IN terms (functions s)
                                     ==> termval M' (canonize o v) t =
                                         canonize (termval M v t))
                                l
                                ==> Fn f l IN terms (functions s)
                                ==> canonize
                                    (Fun M f
                                    (MAP (termval M' (canonize o v)) l)) =
                                    canonize
                                    (Fun M f (MAP (termval M v) l)) [226]
                            proof
                              let f be num;
                              !l.
                                  Fn f l IN terms (functions s)
                                  ==> ALL
                                      (\t.
                                           t IN terms (functions s)
                                           ==> termval M'
                                               (canonize o v)
                                               t =
                                               canonize (termval M v t))
                                      l
                                  ==> canonize
                                      (Fun M f
                                      (MAP (termval M' (canonize o v))
                                      l)) =
                                      canonize
                                      (Fun M f (MAP (termval M v) l)) [227]
                              proof
                                let l be (term)list;
                                assume Fn f l IN terms (functions s) [228];
                                assume ALL
                                       (\t.
                                            t IN terms (functions s)
                                            ==> termval M'
                                                (canonize o v)
                                                t =
                                                canonize
                                                (termval M v t))
                                       l [229];
                                terms (functions s) (Fn f l)
                                ==> ALL
                                    (\t.
                                         terms (functions s) t
                                         ==> termval M' (canonize o v)
                                             t =
                                             canonize (termval M v t))
                                    l
                                ==> (!x. Dom M (v x))
                                ==> interpretation (language s) M'
                                ==> ~(Dom M' = {})
                                ==> (!a b.
                                         equiv a b
                                         ==> canonize a = canonize b)
                                ==> (!a b. equiv a b ==> equiv b a)
                                ==> (!a b c.
                                         equiv a b
                                         ==> equiv c b
                                         ==> equiv a c)
                                ==> (!a.
                                         equiv a (canonize a) = Dom M a)
                                ==> (!a. equiv a a = Dom M a)
                                ==> {a | Dom M a /\ a = canonize a},
                                    (\f l. canonize (Fun M f l)),
                                    Pred M =
                                    M'
                                ==> (\a. @b. equiv a b) = canonize
                                ==> (\a b.
                                         Dom M a /\
                                         Dom M b /\
                                         Pred M 0 [a; b]) =
                                    equiv
                                ==> M satisfies
                                    {Eqaxiom_Pred pa | SND (language s)
                                                       pa}
                                ==> M satisfies
                                    {Eqaxiom_Func fa | FST (language s)
                                                       fa}
                                ==> terms (functions s) (Fn f l) [230]
                                proof
                                  assume terms (functions s) (Fn f l) [231];
                                  assume ALL
                                         (\t.
                                              terms (functions s) t
                                              ==> termval M'
                                                  (canonize o v)
                                                  t =
                                                  canonize
                                                  (termval M v t))
                                         l [232];
                                  assume !x. Dom M (v x) [233];
                                  assume interpretation (language s) M' [234];
                                  assume ~(Dom M' = {}) [235];
                                  assume !a b.
                                             equiv a b
                                             ==> canonize a =
                                                 canonize b [236];
                                  assume !a b. equiv a b ==> equiv b a [237];
                                  assume !a b c.
                                             equiv a b
                                             ==> equiv c b
                                             ==> equiv a c [238];
                                  assume !a.
                                             equiv a (canonize a) =
                                             Dom M a [239];
                                  assume !a. equiv a a = Dom M a [240];
                                  assume {a | Dom M a /\ a = canonize a},
                                         (\f l. canonize (Fun M f l)),
                                         Pred M =
                                         M' [241];
                                  assume (\a. @b. equiv a b) = canonize [242];
                                  assume (\a b.
                                              Dom M a /\
                                              Dom M b /\
                                              Pred M 0 [a; b]) =
                                         equiv [243];
                                  assume M satisfies
                                         {Eqaxiom_Pred pa | SND
                                                            (language
                                                            s)
                                                            pa} [244];
                                  assume M satisfies
                                         {Eqaxiom_Func fa | FST
                                                            (language
                                                            s)
                                                            fa} [245];
                                  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),125,124,123,122,245,244,243,242,241,240,239,238,237,236,235,234,233,232,231;
                                terms (functions s) (Fn f l) [246] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,230;
                                functions_term (Fn f l) SUBSET
                                functions s [247] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,246;
                                interpretation
                                (functions s,predicates s)
                                M
                                ==> interpretation
                                    (functions_term (Fn f l),
                                     functions s)
                                    M [248] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,247;
                                interpretation (language s) M
                                ==> interpretation
                                    (functions_term (Fn f l),
                                     functions s)
                                    M [249] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,248;
                                interpretation
                                (functions_term (Fn f l),functions s)
                                M [250] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                   (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,249;
                                interpretation
                                (functions_term (Fn f l),functions s)
                                M /\
                                valuation M v [251] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,250;
                                ?any.
                                    interpretation
                                    (functions_term (Fn f l),any)
                                    M /\
                                    valuation M v [252] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,251;
                                termval M v (Fn f l) IN Dom M [253] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,252;
                                Fun M f (MAP (termval M v) l) IN Dom M [254] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 termval)]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,253;
                                !g.
                                    (?l'.
                                         (f = g /\ l = l') /\
                                         g,LENGTH l' IN functions s /\
                                         ALL (terms (functions s)) l')
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [255]
                                proof
                                  let g be num;
                                  !L.
                                      (f = g /\ l = L) /\
                                      g,LENGTH L IN functions s /\
                                      ALL (terms (functions s)) L
                                      ==> functions s (f,LENGTH l) /\
                                          ALL (\x. Dom M x)
                                          (MAP
                                           (termval M' (canonize o v))
                                          l) [256]
                                  proof
                                    let L be (term)list;
                                    ALL (terms (functions s)) l
                                    ==> functions s (f,LENGTH l)
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [257]
                                    proof
                                      assume ALL (terms (functions s))
                                             l [258];
                                      assume functions s (f,LENGTH l) [259];
                                      !u.
                                          MEM u l /\
                                          terms (functions s) u
                                          ==> ((\x. Dom M x) o
                                               termval M'
                                               (canonize o v))
                                              u [260]
                                      proof
                                        let u be term;
                                        terms (functions s) u
                                        ==> MEM u l
                                        ==> Dom M
                                            (termval M' (canonize o v)
                                            u) [261]
                                        proof
                                          assume terms (functions s) u [262];
                                          assume MEM u l [263];
                                          !ppp.
                                              interpretation
                                              (functions_term u,ppp)
                                              M' /\
                                              valuation M'
                                              (canonize o v) [264]
                                          proof
                                            let ppp be num#num->bool;
                                            !s' l'.
                                                ALL
                                                (\u.
                                                     !fns.
                                                         terms fns u
                                                         ==> functions_term
                                                             u SUBSET
                                                             fns)
                                                l'
                                                ==> (!fns.
                                                         terms fns
                                                         (Fn s' l')
                                                         ==> (s',
                                                              LENGTH l') INSERT
                                                             LIST_UNION
                                                             (MAP
                                                              functions_term
                                                             l') SUBSET
                                                             fns) [265]
                                            proof
                                              let s' be num;
                                              let l' be (term)list;
                                              ALL
                                              (\u.
                                                   !fns.
                                                       terms fns u
                                                       ==> functions_term
                                                           u SUBSET
                                                           fns)
                                              l'
                                              ==> (!fns.
                                                       terms fns
                                                       (Fn s' l')
                                                       ==> (s',
                                                            LENGTH l') INSERT
                                                           LIST_UNION
                                                           (MAP
                                                            functions_term
                                                           l') SUBSET
                                                           fns) [266]
                                              proof
                                                assume ALL
                                                       (\u.
                                                            !fns.
                                                               terms
                                                               fns
                                                               u
                                                               ==> 
                                                               functions_term
                                                               u SUBSET
                                                               fns)
                                                       l' [267];
                                                !fns.
                                                    terms fns
                                                    (Fn s' l')
                                                    ==> (s',LENGTH l') INSERT
                                                        LIST_UNION
                                                        (MAP
                                                         functions_term
                                                        l') SUBSET
                                                        fns [268]
                                                proof
                                                  let fns be num#num->bool;
                                                  !g.
                                                      (?l.
                                                           (s' = g /\
                                                            l' = l) /\
                                                           g,LENGTH l IN
                                                           fns /\
                                                           ALL
                                                           (terms fns)
                                                           l)
                                                      ==> (s',
                                                           LENGTH l') INSERT
                                                          LIST_UNION
                                                          (MAP
                                                           functions_term
                                                          l') SUBSET
                                                          fns [269]
                                                  proof
                                                    let g be num;
                                                    !L.
                                                        (s' = g /\
                                                         l' = L) /\
                                                        g,LENGTH L IN
                                                        fns /\
                                                        ALL (terms fns)
                                                        L
                                                        ==> (s',
                                                             LENGTH l') INSERT
                                                            LIST_UNION
                                                            (MAP
                                                             functions_term
                                                            l') SUBSET
                                                            fns [270]
                                                    proof
                                                      let L be (term)list;
                                                      ALL (terms fns)
                                                      l'
                                                      ==> s',LENGTH l' IN
                                                          fns
                                                      ==> (s',
                                                           LENGTH l') INSERT
                                                          LIST_UNION
                                                          (MAP
                                                           functions_term
                                                          l') SUBSET
                                                          fns [271]
                                                      proof
                                                        assume ALL
                                                               (terms
                                                               fns)
                                                               l' [272];
                                                        assume s',
                                                               LENGTH
                                                               l' IN
                                                               fns [273];
                                                        !tt.
                                                            MEM tt l' /\
                                                            (!fns.
                                                                terms
                                                                fns
                                                                tt
                                                                ==> 
                                                                functions_term
                                                                tt SUBSET
                                                                fns)
                                                            ==> functions_term
                                                                tt SUBSET
                                                                fns [274]
                                                        proof
                                                          let tt be term;
                                                          (!fns.
                                                               terms
                                                               fns
                                                               tt
                                                               ==> 
                                                               functions_term
                                                               tt SUBSET
                                                               fns)
                                                          ==> MEM tt l'
                                                          ==> functions_term
                                                              tt SUBSET
                                                              fns [275]
                                                          proof
                                                            assume !fns.
                                                                     terms
                                                                     fns
                                                                     tt
                                                                     ==> 
                                                                     functions_term
                                                                     tt SUBSET
                                                                     fns [276];
                                                            assume MEM
                                                                   tt
                                                                   l' [277];
                                                            ALL
                                                            (terms fns)
                                                            []
                                                            ==> MEM tt
                                                                []
                                                            ==> terms
                                                                fns
                                                                tt [278] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ALL; MEM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276;
                                                            !h t.
                                                                (ALL
                                                                 (terms
                                                                 fns)
                                                                 t
                                                                 ==> 
                                                                 MEM tt
                                                                 t
                                                                 ==> 
                                                                 terms
                                                                 fns
                                                                 tt)
                                                                ==> 
                                                                ALL
                                                                (terms
                                                                fns)
                                                                (CONS h
                                                                t)
                                                                ==> 
                                                                MEM tt
                                                                (CONS h
                                                                t)
                                                                ==> 
                                                                terms
                                                                fns
                                                                tt [279]
                                                            proof
                                                              let h be term;
                                                              let t be (term)list;
                                                              assume ALL (terms fns) t ==> MEM tt t ==> terms fns tt [280];
                                                              terms fns
                                                              h /\
                                                              ALL
                                                              (terms
                                                              fns)
                                                              t
                                                              ==> tt =
                                                                  h \/
                                                                  MEM
                                                                  tt
                                                                  t
                                                              ==> terms
                                                                  fns
                                                                  tt [281] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,280;
                                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MEM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,280,281;
                                                            !ll.
                                                                ALL
                                                                (terms
                                                                fns)
                                                                ll
                                                                ==> 
                                                                MEM tt
                                                                ll
                                                                ==> 
                                                                terms
                                                                fns
                                                                tt [282] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,278,279;
                                                            ALL
                                                            (terms fns)
                                                            l'
                                                            ==> MEM tt
                                                                l'
                                                            ==> terms
                                                                fns
                                                                tt [283] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "l':term list"), (parse_term "ll:term list"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,282;
                                                            MEM tt l'
                                                            ==> terms
                                                                fns
                                                                tt [284] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (terms fns) l'")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,276,283;
                                                            terms fns
                                                            tt [285] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM (tt:term) l'")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,277,276,284;
                                                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,277,276,285;
                                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,275;
                                                        !x.
                                                            MEM x l' /\
                                                            (!fns.
                                                                terms
                                                                fns
                                                                x
                                                                ==> 
                                                                functions_term
                                                                x SUBSET
                                                                fns)
                                                            ==> functions_term
                                                                x SUBSET
                                                                fns [286] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "tt:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,274;
                                                        !x.
                                                            MEM x l' /\
                                                            (!fns.
                                                                terms
                                                                fns
                                                                x
                                                                ==> 
                                                                functions_term
                                                                x SUBSET
                                                                fns)
                                                            ==> ((\x.
                                                                x SUBSET
                                                                fns) o
                                                                functions_term)
                                                                x [287] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,286;
                                                        (!x.
                                                             MEM x l' /\
                                                             (\u.
                                                                !fns.
                                                                terms
                                                                fns
                                                                u
                                                                ==> 
                                                                functions_term
                                                                u SUBSET
                                                                fns)
                                                             x
                                                             ==> 
                                                             ((\x.
                                                                x SUBSET
                                                                fns) o
                                                              functions_term)
                                                             x) /\
                                                        ALL
                                                        (\u.
                                                             !fns.
                                                                terms
                                                                fns
                                                                u
                                                                ==> 
                                                                functions_term
                                                                u SUBSET
                                                                fns)
                                                        l' [288] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,287;
                                                        ?P.
                                                            (!x.
                                                                MEM x
                                                                l' /\
                                                                P x
                                                                ==> 
                                                                ((\x.
                                                                x SUBSET
                                                                fns) o
                                                                functions_term)
                                                                x) /\
                                                            ALL P l' [289] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\u. !fns. terms fns u ==> functions_term u SUBSET fns")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,288;
                                                        ALL
                                                        ((\x.
                                                              x SUBSET
                                                              fns) o
                                                         functions_term)
                                                        l' [290] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,289;
                                                        ALL
                                                        (\x.
                                                             x SUBSET
                                                             fns)
                                                        (MAP
                                                         functions_term
                                                        l') [291] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,290;
                                                        LIST_UNION
                                                        (MAP
                                                         functions_term
                                                        l') SUBSET
                                                        fns [292] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"a SUBSET s /\\\\ b SUBSET s ==> (a UNION b) SUBSET s\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. ALL (\\\\x. x SUBSET s) l ==> LIST_UNION l SUBSET s\"),\n      (then_\n         (then_\n            (then_\n               (then_ LIST_INDUCT_TAC\n                  (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n               (REPEAT STRIP_TAC)) (MATCH_MP_TAC lemma0)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma2"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,291;
                                                        s',LENGTH l' IN
                                                        fns /\
                                                        LIST_UNION
                                                        (MAP
                                                         functions_term
                                                        l') SUBSET
                                                        fns [293] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,292;
                                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"a IN s /\\\\ b SUBSET s ==> (a INSERT b) SUBSET s\"),\n      (SET_TAC [])) in\nMATCH_MP_TAC lemma1"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,293;
                                                      s',LENGTH l' IN
                                                      fns /\
                                                      ALL (terms fns)
                                                      l'
                                                      ==> (s',
                                                           LENGTH l') INSERT
                                                          LIST_UNION
                                                          (MAP
                                                           functions_term
                                                          l') SUBSET
                                                          fns [294] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,271;
                                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,294;
                                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,270;
                                                  (?f l.
                                                       (s' = f /\
                                                        l' = l) /\
                                                       f,LENGTH l IN
                                                       fns /\
                                                       ALL (terms fns)
                                                       l)
                                                  ==> (s',LENGTH l') INSERT
                                                      LIST_UNION
                                                      (MAP
                                                       functions_term
                                                      l') SUBSET
                                                      fns [295] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,269;
                                                  (?x. Fn s' l' = V x) \/
                                                  (?f l.
                                                       Fn s' l' =
                                                       Fn f l /\
                                                       f,LENGTH l IN
                                                       fns /\
                                                       ALL (terms fns)
                                                       l)
                                                  ==> (s',LENGTH l') INSERT
                                                      LIST_UNION
                                                      (MAP
                                                       functions_term
                                                      l') SUBSET
                                                      fns [296] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,295;
                                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [terms_CASES]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,296;
                                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,268;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,266;
                                            !s l.
                                                ALL
                                                (\u.
                                                     !fns.
                                                         terms fns u
                                                         ==> functions_term
                                                             u SUBSET
                                                             fns)
                                                l
                                                ==> (!fns.
                                                         terms fns
                                                         (Fn s l)
                                                         ==> (s,
                                                              LENGTH l) INSERT
                                                             LIST_UNION
                                                             (MAP
                                                              functions_term
                                                             l) SUBSET
                                                             fns) [297] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,265;
                                            (!v fns.
                                                 terms fns (V v)
                                                 ==> functions_term
                                                     (V v) SUBSET
                                                     fns) /\
                                            (!s l.
                                                 ALL
                                                 (\u.
                                                      !fns.
                                                          terms fns u
                                                          ==> functions_term
                                                              u SUBSET
                                                              fns)
                                                 l
                                                 ==> (!fns.
                                                          terms fns
                                                          (Fn s l)
                                                          ==> functions_term
                                                              (Fn s l) SUBSET
                                                              fns)) [298] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions_term; EMPTY_SUBSET]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,297;
                                            !u fns.
                                                terms fns u
                                                ==> functions_term u SUBSET
                                                    fns [299] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,298;
                                            !fns.
                                                terms fns u
                                                ==> functions_term u SUBSET
                                                    fns [300] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "u:term"), (parse_term "u:term"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,299;
                                            terms (functions s) u
                                            ==> functions_term u SUBSET
                                                functions s [301] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "functions s"), (parse_term "fns:num#num->bool"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,300;
                                            functions_term u SUBSET
                                            functions s [302] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "terms (functions s) u")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,301;
                                            interpretation
                                            (functions s,predicates s)
                                            M'
                                            ==> interpretation
                                                (functions_term u,ppp)
                                                M' [303] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,302;
                                            interpretation (language s)
                                            M'
                                            ==> interpretation
                                                (functions_term u,ppp)
                                                M' [304] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,303;
                                            interpretation
                                            (functions_term u,ppp)
                                            M' [305] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                 (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,304;
                                            !x.
                                                canonize (v x) IN
                                                Dom M' [306]
                                            proof
                                              let x be num;
                                              canonize (v x) IN Dom M /\
                                              canonize (v x) =
                                              canonize (canonize (v x)) [307] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262;
                                              canonize (v x) IN
                                              {a | a IN Dom M /\
                                                   a = canonize a} [308] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,307;
                                              canonize (v x) IN
                                              Dom
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M) [309] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,308;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,309;
                                            valuation M' (canonize o v) [310] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,306;
                                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,305,310;
                                          ?any.
                                              interpretation
                                              (functions_term u,any)
                                              M' /\
                                              valuation M'
                                              (canonize o v) [311] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,264;
                                          termval M' (canonize o v) u IN
                                          Dom M' [312] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,311;
                                          termval M' (canonize o v) u IN
                                          Dom M /\
                                          termval M' (canonize o v) u =
                                          canonize
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [313] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262;
                                          {a | a IN Dom M /\
                                               a = canonize a}
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [314] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,313;
                                          {a | a IN Dom M /\
                                               a = canonize a}
                                          (termval
                                           ({a | a IN Dom M /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M)
                                           (canonize o v)
                                          u)
                                          ==> Dom M
                                              (termval
                                               ({a | a IN Dom M /\
                                                     a = canonize a},
                                                (\f l.
                                                     canonize
                                                     (Fun M f l)),
                                                Pred M)
                                               (canonize o v)
                                              u) [315] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,314;
                                          Dom
                                          ({a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M)
                                          (termval
                                           ({a | a IN Dom M /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M)
                                           (canonize o v)
                                          u)
                                          ==> Dom M
                                              (termval
                                               ({a | a IN Dom M /\
                                                     a = canonize a},
                                                (\f l.
                                                     canonize
                                                     (Fun M f l)),
                                                Pred M)
                                               (canonize o v)
                                              u) [316] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,315;
                                          Dom M'
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [317] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,316;
                                          termval M' (canonize o v) u IN
                                          Dom M'
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [318] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,317;
                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(termval M' ((canonize:A->A) o v) u) IN (Dom M')")
  MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,312,318;
                                        MEM u l /\
                                        terms (functions s) u
                                        ==> Dom M
                                            (termval M' (canonize o v)
                                            u) [319] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,261;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,319;
                                      !x.
                                          MEM x l /\
                                          terms (functions s) x
                                          ==> ((\x. Dom M x) o
                                               termval M'
                                               (canonize o v))
                                              x [320] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,260;
                                      ?P.
                                          (!x.
                                               MEM x l /\ P x
                                               ==> ((\x. Dom M x) o
                                                    termval M'
                                                    (canonize o v))
                                                   x) /\
                                          ALL P l [321] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,320;
                                      ALL
                                      ((\x. Dom M x) o
                                       termval M' (canonize o v))
                                      l [322] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,321;
                                      ALL (\x. Dom M x)
                                      (MAP (termval M' (canonize o v))
                                      l) [323] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,322;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,323;
                                    functions s (f,LENGTH l) /\
                                    ALL (terms (functions s)) l
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [324] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,257;
                                    f,LENGTH l IN functions s /\
                                    ALL (terms (functions s)) l
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [325] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,324;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,325;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,256;
                                (?f' l'.
                                     (f = f' /\ l = l') /\
                                     f',LENGTH l' IN functions s /\
                                     ALL (terms (functions s)) l')
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [326] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,255;
                                (?x. Fn f l = V x) \/
                                (?f' l'.
                                     Fn f l = Fn f' l' /\
                                     f',LENGTH l' IN functions s /\
                                     ALL (terms (functions s)) l')
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [327] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,326;
                                terms (functions s) (Fn f l)
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [328] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [terms_CASES]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,327;
                                Fn f l IN terms (functions s)
                                ==> f,
                                    LENGTH
                                    (MAP (termval M' (canonize o v)) l) IN
                                    functions s /\
                                    ALL (\x. x IN Dom M)
                                    (MAP (termval M' (canonize o v)) l) [329] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; LENGTH_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,328;
                                f,
                                LENGTH
                                (MAP (termval M' (canonize o v)) l) IN
                                functions s /\
                                ALL (\x. x IN Dom M)
                                (MAP (termval M' (canonize o v)) l) [330] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn f l IN terms (functions s)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,329;
                                Fun M f
                                (MAP (termval M' (canonize o v)) l) IN
                                Dom M [331] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [interpretation; language]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,330;
                                ?a. a IN Dom M [332] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228;
                                (!a.
                                    a IN Dom M
                                    ==> (!v.
                                             valuation M v /\
                                             f,LENGTH l IN
                                             FST (language s)
                                             ==> holds M v
                                                 (uclose
                                                 (ITLIST (&&)
                                                  (MAP
                                                   (\(s,t). s === t)
                                                  (Varpairs (LENGTH l)))
                                                  True -->
                                                  Fn f
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))) ===
                                                  Fn f
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))))
                                    ==> Pred M 0
                                        [Fun M f (MAP (termval M v) l);
                                         Fun M f
                                         (MAP
                                          (termval M' (canonize o v))
                                         l)]) [333]
                                proof
                                  let a be A;
                                  assume a IN Dom M [334];
                                  (!g.
                                      (?l'.
                                           (f = g /\ l = l') /\
                                           g,LENGTH l' IN functions s /\
                                           ALL (terms (functions s)) l')
                                      ==> (FST (language s)
                                           (f,LENGTH l)
                                           ==> holds M (\n. a)
                                               (uclose
                                               (ITLIST (&&)
                                                (MAP (\(s,t). s === t)
                                                (Varpairs (LENGTH l)))
                                                True -->
                                                Fn f
                                                (MAP FST
                                                (Varpairs (LENGTH l))) ===
                                                Fn f
                                                (MAP SND
                                                (Varpairs (LENGTH l))))))
                                      ==> Pred M 0
                                          [Fun M f
                                           (MAP (termval M v) l);
                                           Fun M f
                                           (MAP
                                            (termval M' (canonize o v))
                                           l)]) [335]
                                  proof
                                    let g be num;
                                    (!L.
                                        (f = g /\ l = L) /\
                                        g,LENGTH L IN functions s /\
                                        ALL (terms (functions s)) L
                                        ==> (FST (language s)
                                             (f,LENGTH l)
                                             ==> holds M (\n. a)
                                                 (uclose
                                                 (ITLIST (&&)
                                                  (MAP
                                                   (\(s,t). s === t)
                                                  (Varpairs (LENGTH l)))
                                                  True -->
                                                  Fn f
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))) ===
                                                  Fn f
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))))
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [336]
                                    proof
                                      let L be (term)list;
                                      (ALL (terms (functions s)) l
                                      ==> functions s (f,LENGTH l)
                                      ==> (functions s (f,LENGTH l)
                                           ==> holds M (\n. a)
                                               (uclose
                                               (ITLIST (&&)
                                                (MAP (\(s,t). s === t)
                                                (Varpairs (LENGTH l)))
                                                True -->
                                                Fn f
                                                (MAP FST
                                                (Varpairs (LENGTH l))) ===
                                                Fn f
                                                (MAP SND
                                                (Varpairs (LENGTH l))))))
                                      ==> Pred M 0
                                          [Fun M f
                                           (MAP (termval M v) l);
                                           Fun M f
                                           (MAP
                                            (termval M' (canonize o v))
                                           l)]) [337]
                                      proof
                                        assume ALL
                                               (terms (functions s))
                                               l [338];
                                        assume functions s (f,LENGTH l) [339];
                                        !k.
                                            (if 2 * LENGTH l <= k
                                             then a
                                             else if EVEN k
                                                  then termval M v
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         k DIV 2)
                                                       l)
                                                  else termval M'
                                                       (canonize o v)
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         k DIV 2)
                                                       l)) IN
                                            Dom M [340]
                                        proof
                                          let k be num;
                                          2 * LENGTH l <= k
                                          ==> (if 2 * LENGTH l <= k
                                               then a
                                               else if EVEN k
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           k DIV 2)
                                                         l)
                                                    else termval M'
                                                         (canonize o v)
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           k DIV 2)
                                                         l)) IN
                                              Dom M [341]
                                          proof
                                            assume 2 * LENGTH l <= k [342];
                                            qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,342;
                                          ~(2 * LENGTH l <= k)
                                          ==> (if 2 * LENGTH l <= k
                                               then a
                                               else if EVEN k
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           k DIV 2)
                                                         l)
                                                    else termval M'
                                                         (canonize o v)
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           k DIV 2)
                                                         l)) IN
                                              Dom M [343]
                                          proof
                                            assume ~(2 * LENGTH l <= k) [344];
                                            EVEN k
                                            ==> termval M v
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) IN
                                                Dom M [345]
                                            proof
                                              assume EVEN k [346];
                                              !ppp.
                                                  interpretation
                                                  (functions_term
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l),
                                                   ppp)
                                                  M /\
                                                  valuation M v [347]
                                              proof
                                                let ppp be num#num->bool;
                                                ~(2 * LENGTH l <= k)
                                                ==> LENGTH l -
                                                    1 -
                                                    k DIV 2 <
                                                    LENGTH l [348] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,346;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [349] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,348;
                                                ALL
                                                (terms (functions s))
                                                l /\
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [350] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,349;
                                                functions_term
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) SUBSET
                                                functions s [351] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,350;
                                                interpretation
                                                (functions s,
                                                 predicates s)
                                                M
                                                ==> interpretation
                                                    (functions_term
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l),
                                                     ppp)
                                                    M [352] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,351;
                                                interpretation
                                                (language s)
                                                M
                                                ==> interpretation
                                                    (functions_term
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l),
                                                     ppp)
                                                    M [353] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,352;
                                                interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M [354] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n              (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,353;
                                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,354;
                                              ?any.
                                                  interpretation
                                                  (functions_term
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l),
                                                   any)
                                                  M /\
                                                  valuation M v [355] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,347;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,355;
                                            ~EVEN k
                                            ==> termval M'
                                                (canonize o v)
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) IN
                                                Dom M [356]
                                            proof
                                              assume ~EVEN k [357];
                                              !ppp.
                                                  interpretation
                                                  (functions_term
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l),
                                                   ppp)
                                                  M' /\
                                                  valuation M'
                                                  (canonize o v) [358]
                                              proof
                                                let ppp be num#num->bool;
                                                ~(2 * LENGTH l <= k)
                                                ==> LENGTH l -
                                                    1 -
                                                    k DIV 2 <
                                                    LENGTH l [359] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,357;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [360] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,359;
                                                ALL
                                                (terms (functions s))
                                                l /\
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [361] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,360;
                                                functions_term
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) SUBSET
                                                functions s [362] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,361;
                                                interpretation
                                                (functions s,
                                                 predicates s)
                                                M'
                                                ==> interpretation
                                                    (functions_term
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l),
                                                     ppp)
                                                    M' [363] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,362;
                                                interpretation
                                                (language s)
                                                M'
                                                ==> interpretation
                                                    (functions_term
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l),
                                                     ppp)
                                                    M' [364] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,363;
                                                interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M' [365] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,364;
                                                !x.
                                                    canonize (v x) IN
                                                    Dom M /\
                                                    canonize (v x) =
                                                    canonize
                                                    (canonize (v x)) [366] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357;
                                                !x.
                                                    canonize (v x) IN
                                                    {a | a IN Dom M /\
                                                         a = canonize a} [367] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,366;
                                                !x.
                                                    (canonize o v) x IN
                                                    Dom
                                                    ({a | a IN Dom M /\
                                                          a =
                                                          canonize a},
                                                     (\f l.
                                                          canonize
                                                          (Fun M f l)),
                                                     Pred M) [368] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; o_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,367;
                                                !x.
                                                    (canonize o v) x IN
                                                    Dom M' [369] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,368;
                                                interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M' /\
                                                (!x.
                                                     (canonize o v) x IN
                                                     Dom M') [370] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,365,369;
                                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,370;
                                              ?any.
                                                  interpretation
                                                  (functions_term
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l),
                                                   any)
                                                  M' /\
                                                  valuation M'
                                                  (canonize o v) [371] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,358;
                                              termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M' [372] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,371;
                                              termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M /\
                                              termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) =
                                              canonize
                                              (termval M'
                                               (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l))
                                              ==> termval M'
                                                  (canonize o v)
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l) IN
                                                  Dom M [373] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357;
                                              termval
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M)
                                              (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              {a | a IN Dom M /\
                                                   a = canonize a}
                                              ==> termval
                                                  ({a | a IN Dom M /\
                                                        a = canonize a},
                                                   (\f l.
                                                        canonize
                                                        (Fun M f l)),
                                                   Pred M)
                                                  (canonize o v)
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l) IN
                                                  Dom M [374] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,373;
                                              termval
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M)
                                              (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M)
                                              ==> termval
                                                  ({a | a IN Dom M /\
                                                        a = canonize a},
                                                   (\f l.
                                                        canonize
                                                        (Fun M f l)),
                                                   Pred M)
                                                  (canonize o v)
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l) IN
                                                  Dom M [375] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,374;
                                              termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M'
                                              ==> termval M'
                                                  (canonize o v)
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l) IN
                                                  Dom M [376] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,375;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval M' ((canonize:A->A) o v)\n                                   (EL (LENGTH l - 1 - k DIV 2) l) IN\n                        (Dom M' :A->bool)")
  MP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,372,376;
                                            (if EVEN k
                                             then termval M v
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l)
                                             else termval M'
                                                  (canonize o v)
                                                  (EL
                                                   (LENGTH l -
                                                    1 -
                                                    k DIV 2)
                                                  l)) IN
                                            Dom M [377] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,345,356;
                                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,377;
                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "2 * LENGTH (l:term list) <= k")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,341,343;
                                        !x.
                                            (if 2 * LENGTH l <= x
                                             then a
                                             else if EVEN x
                                                  then termval M v
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         x DIV 2)
                                                       l)
                                                  else termval M'
                                                       (canonize o v)
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         x DIV 2)
                                                       l)) IN
                                            Dom M [378] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,340;
                                        valuation M
                                        (\n.
                                             if 2 * LENGTH l <= n
                                             then a
                                             else if EVEN n
                                                  then termval M v
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)
                                                  else termval M'
                                                       (canonize o v)
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)) [379] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,378;
                                        (!x.
                                            (x IN terms (functions s)
                                             ==> termval M'
                                                 (canonize o v)
                                                 x =
                                                 canonize
                                                 (termval M v x))
                                            ==> terms (functions s) x
                                            ==> MEM x l
                                            ==> Pred M 0
                                                [termval M v x;
                                                 termval M'
                                                 (canonize o v)
                                                 x]) [380]
                                        proof
                                          let x be term;
                                          assume x IN
                                                 terms (functions s)
                                                 ==> termval M'
                                                     (canonize o v)
                                                     x =
                                                     canonize
                                                     (termval M v x) [381];
                                          assume terms (functions s) x [382];
                                          assume MEM x l [383];
                                          !a b.
                                              a = canonize b /\
                                              b IN Dom M
                                              ==> equiv b a [384] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          termval M' (canonize o v) x =
                                          canonize (termval M v x) [385] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          functions_term x SUBSET
                                          functions s [386] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,382;
                                          interpretation
                                          (functions s,predicates s)
                                          M
                                          ==> interpretation
                                              (functions_term x,
                                               functions s)
                                              M [387] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,386;
                                          interpretation (language s) M
                                          ==> interpretation
                                              (functions_term x,
                                               functions s)
                                              M [388] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,387;
                                          interpretation
                                          (functions_term x,
                                           functions s)
                                          M [389] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                     (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,388;
                                          interpretation
                                          (functions_term x,
                                           functions s)
                                          M /\
                                          valuation M v [390] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,389;
                                          ?any.
                                              interpretation
                                              (functions_term x,any)
                                              M /\
                                              valuation M v [391] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,390;
                                          termval M v x IN Dom M [392] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,391;
                                          termval M' (canonize o v) x =
                                          canonize (termval M v x) /\
                                          termval M v x IN Dom M [393] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,385,392;
                                          equiv (termval M v x)
                                          (termval M' (canonize o v) x) [394] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a b. (a = canonize b) /\\ b IN Dom(M)\n                            ==> (equiv:A->A->bool) b a")
  MATCH_MP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,384,393;
                                          (termval M v x IN Dom M /\
                                          termval M' (canonize o v) x IN
                                          Dom M /\
                                          Pred M 0
                                          [termval M v x;
                                           termval M' (canonize o v) x]
                                          ==> Pred M 0
                                              [termval M v x;
                                               termval M'
                                               (canonize o v)
                                               x]) [395] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          (equiv (termval M v x)
                                          (termval M' (canonize o v) x)
                                          ==> Pred M 0
                                              [termval M v x;
                                               termval M'
                                               (canonize o v)
                                               x]) [396] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,395;
                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(equiv:A->A->bool) (termval M v x)\n                                         (termval M' (canonize o v) x)")
  MP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,394,396;
                                        (!x.
                                            MEM x l /\
                                            terms (functions s) x /\
                                            (x IN terms (functions s)
                                             ==> termval M'
                                                 (canonize o v)
                                                 x =
                                                 canonize
                                                 (termval M v x))
                                            ==> Pred M 0
                                                [termval M v x;
                                                 termval M'
                                                 (canonize o v)
                                                 x]) [397] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,380;
                                        (!x.
                                             MEM x l /\
                                             terms (functions s) x /\
                                             (x IN terms (functions s)
                                              ==> termval M'
                                                  (canonize o v)
                                                  x =
                                                  canonize
                                                  (termval M v x))
                                             ==> Pred M 0
                                                 [termval M v x;
                                                  termval M'
                                                  (canonize o v)
                                                  x]) /\
                                        ALL (terms (functions s)) l /\
                                        ALL
                                        (\t.
                                             t IN terms (functions s)
                                             ==> termval M'
                                                 (canonize o v)
                                                 t =
                                                 canonize
                                                 (termval M v t))
                                        l [398] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,397;
                                        (!x.
                                             MEM x l /\
                                             terms (functions s) x /\
                                             (x IN terms (functions s)
                                              ==> termval M'
                                                  (canonize o v)
                                                  x =
                                                  canonize
                                                  (termval M v x))
                                             ==> Pred M 0
                                                 [termval M v x;
                                                  termval M'
                                                  (canonize o v)
                                                  x]) /\
                                        ALL (\t. terms (functions s) t)
                                        l /\
                                        ALL
                                        (\t.
                                             t IN terms (functions s)
                                             ==> termval M'
                                                 (canonize o v)
                                                 t =
                                                 canonize
                                                 (termval M v t))
                                        l [399] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,398;
                                        (!x.
                                             MEM x l /\
                                             (\t.
                                                  terms (functions s) t /\
                                                  (t IN
                                                   terms (functions s)
                                                   ==> termval M'
                                                       (canonize o v)
                                                       t =
                                                       canonize
                                                       (termval M v t)))
                                             x
                                             ==> (\x.
                                                      Pred M 0
                                                      [termval M v x;
                                                       termval M'
                                                       (canonize o v)
                                                       x])
                                                 x) /\
                                        ALL
                                        (\t.
                                             terms (functions s) t /\
                                             (t IN terms (functions s)
                                              ==> termval M'
                                                  (canonize o v)
                                                  t =
                                                  canonize
                                                  (termval M v t)))
                                        l [400] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM AND_ALL])),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,399;
                                        ?P.
                                            (!x.
                                                 MEM x l /\ P x
                                                 ==> (\x.
                                                          Pred M 0
                                                          [termval M v
                                                           x;
                                                           termval M'
                                                           (canonize o
                                                            v)
                                                           x])
                                                     x) /\
                                            ALL P l [401] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\t. terms (functions s) t /\\\n                        (t IN terms (functions s)\n                         ==> (termval M' (canonize o v) t =\n                              (canonize:A->A) (termval M v t)))"))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,400;
                                        ALL
                                        (\x.
                                             Pred M 0
                                             [termval M v x;
                                              termval M' (canonize o v)
                                              x])
                                        l [402] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,401;
                                        valuation M
                                        (\n.
                                             if 2 * LENGTH l <= n
                                             then a
                                             else if EVEN n
                                                  then termval M v
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)
                                                  else termval M'
                                                       (canonize o v)
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)) /\
                                        ALL
                                        (\x.
                                             Pred M 0
                                             [termval M v x;
                                              termval M' (canonize o v)
                                              x])
                                        l [403] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,379,402;
                                        valuation M
                                        (\n.
                                             if 2 * LENGTH l <= n
                                             then a
                                             else if EVEN n
                                                  then termval M v
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)
                                                  else termval M'
                                                       (canonize o v)
                                                       (EL
                                                        (LENGTH l -
                                                         1 -
                                                         n DIV 2)
                                                       l)) /\
                                        ALL2 (\x y. Pred M 0 [x; y])
                                        (MAP (termval M v) l)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [404] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,403;
                                        ((valuation M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)) /\
                                         ALL2 (\x y. Pred M 0 [x; y])
                                         (MAP (termval M v) l)
                                         (MAP
                                          (termval M' (canonize o v))
                                         l)
                                         ==> Pred M 0
                                             [Fun M f
                                              (MAP (termval M v) l);
                                              Fun M f
                                              (MAP
                                               (termval M'
                                               (\x. canonize (v x)))
                                              l)])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [405] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,404;
                                        ((valuation M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)) /\
                                         ALL2 (\x y. Pred M 0 [x; y])
                                         (MAP (termval M v) l)
                                         (MAP
                                          (termval M' (canonize o v))
                                         l)
                                         ==> Pred M 0
                                             [Fun M f
                                              (MAP (termval M v) l);
                                              Fun M f
                                              (MAP
                                               (termval M'
                                               (canonize o v))
                                              l)])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [406] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) ONCE_DEPTH_CONV) [o_DEF]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,405;
                                        ((valuation M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l))
                                         ==> ALL2
                                             (\x y. Pred M 0 [x; y])
                                             (MAP (termval M v) l)
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)
                                         ==> Pred M 0
                                             [Fun M f
                                              (MAP (termval M v) l);
                                              Fun M f
                                              (MAP
                                               (termval M'
                                               (canonize o v))
                                              l)])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [407] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,406;
                                        (((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         (\(n:num).
                                              if 2 *
                                                 (LENGTH:(term)list->num)
                                                 (l:(term)list) <=
                                                 (n:num)
                                              then (a:A)
                                              else if (EVEN:num->bool)
                                                      (n:num)
                                                   then (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                        (v:num->A)
                                                        ((EL:num->(term)list->term)
                                                         ((LENGTH:(term)list->num)
                                                          (l:(term)list) -
                                                          1 -
                                                          (n:num) DIV 2)
                                                        (l:(term)list))
                                                   else (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                        ((canonize:A->A) o
                                                         (v:num->A))
                                                        ((EL:num->(term)list->term)
                                                         ((LENGTH:(term)list->num)
                                                          (l:(term)list) -
                                                          1 -
                                                          (n:num) DIV 2)
                                                        (l:(term)list)))
                                         ==> (ALL2:(A->A->bool)->(A)list->(A)list->bool)
                                             (\(x:A) (y:A).
                                                  (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                  0
                                                  [(x:A); (y:A)])
                                             ((MAP:(term->A)->(term)list->(A)list)
                                              (\(_624288:term).
                                                   (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                   (v:num->A)
                                                   (_624288:term))
                                             (l:(term)list))
                                             ((MAP:(term->A)->(term)list->(A)list)
                                              (\(_624290:term).
                                                   (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                   (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                   ((canonize:A->A) o
                                                    (v:num->A))
                                                   (_624290:term))
                                             (l:(term)list))
                                         ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                             0
                                             [(Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              (f:num)
                                              ((MAP:(term->A)->(term)list->(A)list)
                                               (\(_624296:term).
                                                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    (v:num->A)
                                                    (_624296:term))
                                              (l:(term)list));
                                              (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                                              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              (f:num)
                                              ((MAP:(term->A)->(term)list->(A)list)
                                               (\(_624298:term).
                                                    (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                    (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    ((canonize:A->A) o
                                                     (v:num->A))
                                                    (_624298:term))
                                              (l:(term)list))])
                                        ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            0
                                            [(Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                             (f:num)
                                             ((MAP:(term->A)->(term)list->(A)list)
                                              ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              (v:num->A))
                                             (l:(term)list));
                                             (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                                             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                             (f:num)
                                             ((MAP:(term->A)->(term)list->(A)list)
                                              ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              (\(x:num).
                                                   (canonize:A->A)
                                                   ((v:num->A) (x:num))))
                                             (l:(term)list))]) [408] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,407;
                                        ((valuation M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l))
                                         ==> ALL2
                                             (\x y. Pred M 0 [x; y])
                                             (MAP
                                              (termval M
                                              (\n.
                                                   if 2 * LENGTH l <= n
                                                   then a
                                                   else if EVEN n
                                                        then termval M
                                                             v
                                                             (EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                             l)
                                                        else termval M'
                                                             (canonize o
                                                              v)
                                                             (EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                             l)))
                                             (MAP FST
                                             (Varpairs (LENGTH l))))
                                             (MAP
                                              (termval M
                                              (\n.
                                                   if 2 * LENGTH l <= n
                                                   then a
                                                   else if EVEN n
                                                        then termval M
                                                             v
                                                             (EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                             l)
                                                        else termval M'
                                                             (canonize o
                                                              v)
                                                             (EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                             l)))
                                             (MAP SND
                                             (Varpairs (LENGTH l))))
                                         ==> Pred M 0
                                             [Fun M f
                                              (MAP
                                               (termval M
                                               (\n.
                                                    if 2 * LENGTH l <=
                                                       n
                                                    then a
                                                    else if EVEN n
                                                         then termval M
                                                              v
                                                              (
                                                              EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                              l)
                                                         else termval
                                                              M'
                                                              (canonize o
                                                              v)
                                                              (
                                                              EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                              l)))
                                              (MAP FST
                                              (Varpairs (LENGTH l))));
                                              Fun M f
                                              (MAP
                                               (termval M
                                               (\n.
                                                    if 2 * LENGTH l <=
                                                       n
                                                    then a
                                                    else if EVEN n
                                                         then termval M
                                                              v
                                                              (
                                                              EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                              l)
                                                         else termval
                                                              M'
                                                              (canonize o
                                                              v)
                                                              (
                                                              EL
                                                              (LENGTH l -
                                                              1 -
                                                              n DIV 2)
                                                              l)))
                                              (MAP SND
                                              (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [409] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,408;
                                        ((!w.
                                             valuation M w
                                             ==> ALL2
                                                 (\x y.
                                                      Pred M 0 [x; y])
                                                 (MAP (termval M w)
                                                 (MAP FST
                                                 (Varpairs (LENGTH l))))
                                                 (MAP (termval M w)
                                                 (MAP SND
                                                 (Varpairs (LENGTH l))))
                                             ==> Pred M 0
                                                 [Fun M f
                                                  (MAP (termval M w)
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))));
                                                  Fun M f
                                                  (MAP (termval M w)
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [410] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\n:num. if 2 * LENGTH l <= n then a\n                else if EVEN(n)\n                then termval M v\n                       (EL ((LENGTH l - 1) - (n DIV 2)) l) :A\n                else termval M' (canonize o v)\n                       (EL ((LENGTH l - 1) - (n DIV 2)) l)")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,409;
                                        ((!w.
                                             valuation M w
                                             ==> ALL
                                                 (\x.
                                                      Pred M 0
                                                      [termval M w
                                                       (FST x);
                                                       termval M w
                                                       (SND x)])
                                                 (Varpairs (LENGTH l))
                                             ==> Pred M 0
                                                 [Fun M f
                                                  (MAP (termval M w)
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))));
                                                  Fun M f
                                                  (MAP (termval M w)
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [411] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_VARPAIRS]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,410;
                                        ((!w.
                                             valuation M w
                                             ==> ALL
                                                 (\x.
                                                      Pred M 0
                                                      (MAP
                                                       (termval M w)
                                                      [FST x; SND x]))
                                                 (Varpairs (LENGTH l))
                                             ==> Pred M 0
                                                 [Fun M f
                                                  (MAP (termval M w)
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))));
                                                  Fun M f
                                                  (MAP (termval M w)
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (\x. canonize (v x)))
                                             l)]) [412] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,411;
                                        ((!w.
                                             valuation M w
                                             ==> ALL (holds M w)
                                                 (MAP
                                                  (\(s,t).
                                                       Atom 0 [s; t])
                                                 (Varpairs (LENGTH l)))
                                             ==> Pred M 0
                                                 [Fun M f
                                                  (MAP (termval M w)
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))));
                                                  Fun M f
                                                  (MAP (termval M w)
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [413] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP; o_DEF; PAIR_LEMMA; holds]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,412;
                                        ((!w.
                                             valuation M w
                                             ==> ALL (holds M w)
                                                 (MAP
                                                  (\(s,t).
                                                       Atom 0 [s; t])
                                                 (Varpairs (LENGTH l)))
                                             ==> Pred M 0
                                                 [termval M w
                                                  (Fn f
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))));
                                                  termval M w
                                                  (Fn f
                                                  (MAP SND
                                                  (Varpairs (LENGTH l))))])
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [414] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,413;
                                        ((!w.
                                             valuation M w
                                             ==> holds M w
                                                 (ITLIST (&&)
                                                  (MAP
                                                   (\(s,t). s === t)
                                                  (Varpairs (LENGTH l)))
                                                  True -->
                                                  Fn f
                                                  (MAP FST
                                                  (Varpairs (LENGTH l))) ===
                                                  Fn f
                                                  (MAP SND
                                                  (Varpairs (LENGTH l)))))
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [415] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; HOLDS_ANDS; Equal_DEF; MAP; GSYM MAP_o]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,414;
                                        ((~(Dom M = {})
                                         ==> (!w.
                                                  valuation M w
                                                  ==> holds M w
                                                      (ITLIST (&&)
                                                       (MAP
                                                        (\(s,t).
                                                             s === t)
                                                       (Varpairs
                                                       (LENGTH l)))
                                                       True -->
                                                       Fn f
                                                       (MAP FST
                                                       (Varpairs
                                                       (LENGTH l))) ===
                                                       Fn f
                                                       (MAP SND
                                                       (Varpairs
                                                       (LENGTH l))))))
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [416] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,415;
                                        (holds M (\n. a)
                                        (uclose
                                        (ITLIST (&&)
                                         (MAP (\(s,t). s === t)
                                         (Varpairs (LENGTH l)))
                                         True -->
                                         Fn f
                                         (MAP FST
                                         (Varpairs (LENGTH l))) ===
                                         Fn f
                                         (MAP SND
                                         (Varpairs (LENGTH l)))))
                                        ==> Pred M 0
                                            [Fun M f
                                             (MAP (termval M v) l);
                                             Fun M f
                                             (MAP
                                              (termval M'
                                              (canonize o v))
                                             l)]) [417] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLDS_UCLOSE_ANY))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,416;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,417;
                                      (functions s (f,LENGTH l) /\
                                      ALL (terms (functions s)) l
                                      ==> (functions s (f,LENGTH l)
                                           ==> holds M (\n. a)
                                               (uclose
                                               (ITLIST (&&)
                                                (MAP (\(s,t). s === t)
                                                (Varpairs (LENGTH l)))
                                                True -->
                                                Fn f
                                                (MAP FST
                                                (Varpairs (LENGTH l))) ===
                                                Fn f
                                                (MAP SND
                                                (Varpairs (LENGTH l))))))
                                      ==> Pred M 0
                                          [Fun M f
                                           (MAP (termval M v) l);
                                           Fun M f
                                           (MAP
                                            (termval M' (canonize o v))
                                           l)]) [418] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,337;
                                      (f,LENGTH l IN functions s /\
                                      ALL (terms (functions s)) l
                                      ==> (FST (language s)
                                           (f,LENGTH l)
                                           ==> holds M (\n. a)
                                               (uclose
                                               (ITLIST (&&)
                                                (MAP (\(s,t). s === t)
                                                (Varpairs (LENGTH l)))
                                                True -->
                                                Fn f
                                                (MAP FST
                                                (Varpairs (LENGTH l))) ===
                                                Fn f
                                                (MAP SND
                                                (Varpairs (LENGTH l))))))
                                      ==> Pred M 0
                                          [Fun M f
                                           (MAP (termval M v) l);
                                           Fun M f
                                           (MAP
                                            (termval M' (canonize o v))
                                           l)]) [419] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language; IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,418;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,419;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,336;
                                  ((?f' l'.
                                       (f = f' /\ l = l') /\
                                       f',LENGTH l' IN functions s /\
                                       ALL (terms (functions s)) l')
                                  ==> (FST (language s) (f,LENGTH l)
                                       ==> holds M (\n. a)
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            Fn f
                                            (MAP FST
                                            (Varpairs (LENGTH l))) ===
                                            Fn f
                                            (MAP SND
                                            (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [420] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,335;
                                  ((?x. Fn f l = V x) \/
                                  (?f' l'.
                                       Fn f l = Fn f' l' /\
                                       f',LENGTH l' IN functions s /\
                                       ALL (terms (functions s)) l')
                                  ==> (FST (language s) (f,LENGTH l)
                                       ==> holds M (\n. a)
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            Fn f
                                            (MAP FST
                                            (Varpairs (LENGTH l))) ===
                                            Fn f
                                            (MAP SND
                                            (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [421] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,420;
                                  (terms (functions s) (Fn f l)
                                  ==> (FST (language s) (f,LENGTH l)
                                       ==> holds M (\n. a)
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            Fn f
                                            (MAP FST
                                            (Varpairs (LENGTH l))) ===
                                            Fn f
                                            (MAP SND
                                            (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [422] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [terms_CASES]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,421;
                                  (Fn f l IN terms (functions s)
                                  ==> (f,LENGTH l IN FST (language s)
                                       ==> holds M (\n. a)
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            Fn f
                                            (MAP FST
                                            (Varpairs (LENGTH l))) ===
                                            Fn f
                                            (MAP SND
                                            (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [423] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,422;
                                  ((f,LENGTH l IN FST (language s)
                                   ==> holds M (\n. a)
                                       (uclose
                                       (ITLIST (&&)
                                        (MAP (\(s,t). s === t)
                                        (Varpairs (LENGTH l)))
                                        True -->
                                        Fn f
                                        (MAP FST (Varpairs (LENGTH l))) ===
                                        Fn f
                                        (MAP SND (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [424] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn f l IN terms (functions s)")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,423;
                                  ((valuation M (\n. a) /\
                                   f,LENGTH l IN FST (language s)
                                   ==> holds M (\n. a)
                                       (uclose
                                       (ITLIST (&&)
                                        (MAP (\(s,t). s === t)
                                        (Varpairs (LENGTH l)))
                                        True -->
                                        Fn f
                                        (MAP FST (Varpairs (LENGTH l))) ===
                                        Fn f
                                        (MAP SND (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [425] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,424;
                                  ((!v.
                                       valuation M v /\
                                       f,LENGTH l IN FST (language s)
                                       ==> holds M v
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            Fn f
                                            (MAP FST
                                            (Varpairs (LENGTH l))) ===
                                            Fn f
                                            (MAP SND
                                            (Varpairs (LENGTH l))))))
                                  ==> Pred M 0
                                      [Fun M f (MAP (termval M v) l);
                                       Fun M f
                                       (MAP (termval M' (canonize o v))
                                       l)]) [426] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n:num. a:A")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,425;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,426;
                                ((!v.
                                     valuation M v /\
                                     f,LENGTH l IN FST (language s)
                                     ==> holds M v
                                         (uclose
                                         (ITLIST (&&)
                                          (MAP (\(s,t). s === t)
                                          (Varpairs (LENGTH l)))
                                          True -->
                                          Fn f
                                          (MAP FST
                                          (Varpairs (LENGTH l))) ===
                                          Fn f
                                          (MAP SND
                                          (Varpairs (LENGTH l))))))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [427] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a:A. a IN Dom(M)") CHOOSE_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,332,333;
                                ((!v.
                                     valuation M v /\
                                     f,LENGTH l IN FST (language s)
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [428] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Eqaxiom_Func]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,427;
                                ((!v.
                                     valuation M v /\
                                     f,LENGTH l IN FST (language s) /\
                                     Eqaxiom_Func (f,LENGTH l) =
                                     Eqaxiom_Func (f,LENGTH l)
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [429] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,428;
                                ((!fa v.
                                     valuation M v /\
                                     fa IN FST (language s) /\
                                     Eqaxiom_Func (f,LENGTH l) =
                                     Eqaxiom_Func fa
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [430] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(f:num,LENGTH(l:term list))")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,429;
                                ((!v fa.
                                     valuation M v /\
                                     fa IN FST (language s) /\
                                     Eqaxiom_Func (f,LENGTH l) =
                                     Eqaxiom_Func fa
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [431] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,430;
                                ((!v.
                                     valuation M v /\
                                     (?fa.
                                          fa IN FST (language s) /\
                                          Eqaxiom_Func (f,LENGTH l) =
                                          Eqaxiom_Func fa)
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [432] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,431;
                                ((!p v.
                                     valuation M v /\
                                     (?fa.
                                          fa IN FST (language s) /\
                                          p = Eqaxiom_Func fa)
                                     ==> holds M v p)
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [433] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "Eqaxiom_Func (f,LENGTH (l:term list))")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,432;
                                ((!v p.
                                     valuation M v /\
                                     (?fa.
                                          fa IN FST (language s) /\
                                          p = Eqaxiom_Func fa)
                                     ==> holds M v p)
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [434] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,433;
                                ((!v p.
                                     valuation M v /\
                                     p IN
                                     {Eqaxiom_Func fa | fa IN
                                                        FST
                                                        (language s)}
                                     ==> holds M v p)
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [435] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,434;
                                (M satisfies
                                {Eqaxiom_Func fa | fa IN
                                                   FST (language s)}
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [436] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,435;
                                (Pred M 0
                                [Fun M f (MAP (termval M v) l);
                                 Fun M f
                                 (MAP (termval M' (canonize o v)) l)]) [437] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                   satisfies {Eqaxiom_Func fa | fa IN FST (language s)}")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,436;
                                (Fun M f (MAP (termval M v) l) IN Dom M /\
                                Fun M f
                                (MAP (termval M' (canonize o v)) l) IN
                                Dom M /\
                                Pred M 0
                                [Fun M f (MAP (termval M v) l);
                                 Fun M f
                                 (MAP (termval M' (canonize o v)) l)]) [438] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,254,331,437;
                                equiv (Fun M f (MAP (termval M v) l))
                                (Fun M f
                                (MAP (termval M' (canonize o v)) l)) [439] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,438;
                                equiv
                                (Fun M f
                                (MAP (termval M' (canonize o v)) l))
                                (Fun M f (MAP (termval M v) l)) [440] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,439;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,440;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,227;
                            !s' l.
                                ALL
                                (\t.
                                     t IN terms (functions s)
                                     ==> termval M' (canonize o v) t =
                                         canonize (termval M v t))
                                l
                                ==> Fn s' l IN terms (functions s)
                                ==> canonize
                                    (Fun M s'
                                    (MAP (termval M' (canonize o v)) l)) =
                                    canonize
                                    (Fun M s' (MAP (termval M v) l)) [441] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:num")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,226;
                            (!v'.
                                 V v' IN terms (functions s)
                                 ==> (canonize o v) v' =
                                     canonize (v v')) /\
                            (!s' l.
                                 ALL
                                 (\t.
                                      t IN terms (functions s)
                                      ==> termval M' (canonize o v) t =
                                          canonize (termval M v t))
                                 l
                                 ==> Fn s' l IN terms (functions s)
                                 ==> canonize
                                     (Fun M s'
                                     (MAP (termval M' (canonize o v))
                                     l)) =
                                     canonize
                                     (Fun M s' (MAP (termval M v) l))) [442] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,441;
                            (!v'.
                                 V v' IN terms (functions s)
                                 ==> termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     (canonize o v)
                                     (V v') =
                                     canonize (termval M v (V v'))) /\
                            (!s' l.
                                 ALL
                                 (\t.
                                      t IN terms (functions s)
                                      ==> termval
                                          ({a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M)
                                          (canonize o v)
                                          t =
                                          canonize (termval M v t))
                                 l
                                 ==> Fn s' l IN terms (functions s)
                                 ==> termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     (canonize o v)
                                     (Fn s' l) =
                                     canonize (termval M v (Fn s' l))) [443] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termval; Fun_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,442;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,443;
                          valuation M v
                          ==> (!t.
                                   t IN terms (functions s)
                                   ==> termval
                                       ({a | a IN Dom M /\
                                             a = canonize a},
                                        (\f l. canonize (Fun M f l)),
                                        Pred M)
                                       (canonize o v)
                                       t =
                                       canonize (termval M v t)) [444] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) ASSUME_TAC GSYM) (REWRITE_RULE [valuation; Dom_DEF; IN_ELIM_THM]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,224;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,444;
                        !v t.
                            valuation M v
                            ==> t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [445] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,223;
                        !v t.
                            valuation M v /\ t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [446] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,445;
                        !t v.
                            valuation M v /\ t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [447] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,446;
                        (!t v.
                             valuation M v /\ t IN terms (functions s)
                             ==> termval M' (canonize o v) t =
                                 canonize (termval M v t))
                        ==> (!s' t v.
                                 valuation M' v /\
                                 s' IN terms (functions s) /\
                                 t IN terms (functions s)
                                 ==> holds M' v (s' === t) =
                                     termval M' v s' =
                                     termval M' v t) /\
                            M' satisfies s [448]
                        proof
                          assume !t v.
                                     valuation M v /\
                                     t IN terms (functions s)
                                     ==> termval M' (canonize o v) t =
                                         canonize (termval M v t) [449];
                          !p a1 v.
                              valuation M v /\
                              LIST_UNION (MAP functions_term a1) SUBSET
                              functions s /\
                              {(p,LENGTH a1)} SUBSET predicates s
                              ==> Pred M' p
                                  (MAP (termval M' (canonize o v)) a1) =
                                  Pred M p (MAP (termval M v) a1) [450]
                          proof
                            let p be num;
                            !l v.
                                valuation M v /\
                                LIST_UNION (MAP functions_term l) SUBSET
                                functions s /\
                                {(p,LENGTH l)} SUBSET predicates s
                                ==> Pred M' p
                                    (MAP (termval M' (canonize o v)) l) =
                                    Pred M p (MAP (termval M v) l) [451]
                            proof
                              let l be (term)list;
                              !v.
                                  valuation M v /\
                                  LIST_UNION (MAP functions_term l) SUBSET
                                  functions s /\
                                  {(p,LENGTH l)} SUBSET predicates s
                                  ==> Pred M' p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [452]
                              proof
                                let v be num->A;
                                p,LENGTH l IN predicates s
                                ==> ALL
                                    (\x.
                                         functions_term x SUBSET
                                         functions s)
                                    l
                                ==> valuation M v
                                ==> Pred M' p
                                    (MAP (termval M' (canonize o v)) l) =
                                    Pred M p (MAP (termval M v) l) [453]
                                proof
                                  assume p,LENGTH l IN predicates s [454];
                                  assume ALL
                                         (\x.
                                              functions_term x SUBSET
                                              functions s)
                                         l [455];
                                  assume valuation M v [456];
                                  ?a. a IN Dom M [457] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454;
                                  !a.
                                      a IN Dom M
                                      ==> (!v.
                                               valuation M v /\
                                               p,LENGTH l IN
                                               SND (language s)
                                               ==> holds M v
                                                   (uclose
                                                   (ITLIST (&&)
                                                    (MAP
                                                     (\(s,t). s === t)
                                                    (Varpairs
                                                    (LENGTH l)))
                                                    True -->
                                                    (Atom p
                                                     (MAP FST
                                                     (Varpairs
                                                     (LENGTH l))) <->
                                                     Atom p
                                                     (MAP SND
                                                     (Varpairs
                                                     (LENGTH l)))))))
                                      ==> Pred M p
                                          (MAP
                                           (termval M' (canonize o v))
                                          l) =
                                          Pred M p
                                          (MAP (termval M v) l) [458]
                                  proof
                                    let a be A;
                                    assume a IN Dom M [459];
                                    !k.
                                        (if 2 * LENGTH l <= k
                                         then a
                                         else if EVEN k
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     k DIV 2)
                                                   l)) IN
                                        Dom M [460]
                                    proof
                                      let k be num;
                                      2 * LENGTH l <= k
                                      ==> (if 2 * LENGTH l <= k
                                           then a
                                           else if EVEN k
                                                then termval M v
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l)
                                                else termval M'
                                                     (canonize o v)
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l)) IN
                                          Dom M [461]
                                      proof
                                        assume 2 * LENGTH l <= k [462];
                                        qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,462;
                                      ~(2 * LENGTH l <= k)
                                      ==> (if 2 * LENGTH l <= k
                                           then a
                                           else if EVEN k
                                                then termval M v
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l)
                                                else termval M'
                                                     (canonize o v)
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       k DIV 2)
                                                     l)) IN
                                          Dom M [463]
                                      proof
                                        assume ~(2 * LENGTH l <= k) [464];
                                        EVEN k
                                        ==> termval M v
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) IN
                                            Dom M [465]
                                        proof
                                          assume EVEN k [466];
                                          !ppp.
                                              interpretation
                                              (functions_term
                                               (EL
                                                (LENGTH l -
                                                 1 -
                                                 k DIV 2)
                                               l),
                                               ppp)
                                              M /\
                                              valuation M v [467]
                                          proof
                                            let ppp be num#num->bool;
                                            !x.
                                                MEM x l /\
                                                functions_term x SUBSET
                                                functions s
                                                ==> terms (functions s)
                                                    x [468] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [FORALL_TERMS_STRONG]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466;
                                            (!x.
                                                 MEM x l /\
                                                 (\x.
                                                      functions_term x SUBSET
                                                      functions s)
                                                 x
                                                 ==> terms
                                                     (functions s)
                                                     x) /\
                                            ALL
                                            (\x.
                                                 functions_term x SUBSET
                                                 functions s)
                                            l [469] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,468;
                                            ?P.
                                                (!x.
                                                     MEM x l /\ P x
                                                     ==> terms
                                                         (functions s)
                                                         x) /\
                                                ALL P l [470] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x. functions_term x SUBSET functions s")),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,469;
                                            ALL (terms (functions s)) l [471] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,470;
                                            ~(2 * LENGTH l <= k)
                                            ==> LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [472] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,466;
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [473] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,472;
                                            ALL (terms (functions s)) l /\
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [474] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,471,473;
                                            functions_term
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) SUBSET
                                            functions s [475] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,474;
                                            interpretation
                                            (functions s,predicates s)
                                            M
                                            ==> interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M [476] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,475;
                                            interpretation (language s)
                                            M
                                            ==> interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M [477] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,476;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M [478] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n            (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,477;
                                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,478;
                                          ?any.
                                              interpretation
                                              (functions_term
                                               (EL
                                                (LENGTH l -
                                                 1 -
                                                 k DIV 2)
                                               l),
                                               any)
                                              M /\
                                              valuation M v [479] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,467;
                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,466,479;
                                        ~EVEN k
                                        ==> termval M' (canonize o v)
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) IN
                                            Dom M [480]
                                        proof
                                          assume ~EVEN k [481];
                                          !ppp.
                                              interpretation
                                              (functions_term
                                               (EL
                                                (LENGTH l -
                                                 1 -
                                                 k DIV 2)
                                               l),
                                               ppp)
                                              M' /\
                                              valuation M'
                                              (canonize o v) [482]
                                          proof
                                            let ppp be num#num->bool;
                                            ~EVEN k
                                            ==> ~(2 * LENGTH l <= k)
                                            ==> a IN Dom M
                                            ==> p,LENGTH l IN
                                                predicates s
                                            ==> ALL
                                                (\x.
                                                     terms
                                                     (functions s)
                                                     x)
                                                l
                                            ==> ALL
                                                (terms (functions s))
                                                l /\
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [483]
                                            proof
                                              assume ~EVEN k [484];
                                              assume ~(2 * LENGTH l <=
                                                       k) [485];
                                              assume a IN Dom M [486];
                                              assume p,LENGTH l IN
                                                     predicates s [487];
                                              assume ALL
                                                     (\x.
                                                          terms
                                                          (functions s)
                                                          x)
                                                     l [488];
                                              ~EVEN k
                                              ==> ~(2 * LENGTH l <= k)
                                              ==> a IN Dom M
                                              ==> p,LENGTH l IN
                                                  predicates s
                                              ==> ALL
                                                  (terms (functions s))
                                                  l
                                              ==> valuation M v
                                              ==> (!t v.
                                                       valuation M v /\
                                                       t IN
                                                       terms
                                                       (functions s)
                                                       ==> termval M'
                                                           (canonize o
                                                            v)
                                                           t =
                                                           canonize
                                                           (termval M v
                                                           t))
                                              ==> ~(Dom M' = {})
                                              ==> (!a b.
                                                       equiv a b
                                                       ==> canonize a =
                                                           canonize b)
                                              ==> (!a b.
                                                       equiv a b
                                                       ==> equiv b a)
                                              ==> (!a b c.
                                                       equiv a b
                                                       ==> equiv c b
                                                       ==> equiv a c)
                                              ==> (!a.
                                                       equiv a
                                                       (canonize a) =
                                                       (a IN Dom M))
                                              ==> (!a.
                                                       equiv a a =
                                                       (a IN Dom M))
                                              ==> {a | a IN Dom M /\
                                                       a = canonize a},
                                                  (\f l.
                                                       canonize
                                                       (Fun M f l)),
                                                  Pred M =
                                                  M'
                                              ==> (\a. (@) (equiv a)) =
                                                  canonize
                                              ==> ALL
                                                  (terms (functions s))
                                                  l /\
                                                  LENGTH l -
                                                  1 -
                                                  k DIV 2 <
                                                  LENGTH l [489]
                                              proof
                                                assume ~EVEN k [490];
                                                assume ~(2 * LENGTH l <=
                                                         k) [491];
                                                assume a IN Dom M [492];
                                                assume p,LENGTH l IN
                                                       predicates s [493];
                                                assume ALL
                                                       (terms
                                                       (functions s))
                                                       l [494];
                                                assume valuation M v [495];
                                                assume !t v.
                                                           valuation M
                                                           v /\
                                                           t IN
                                                           terms
                                                           (functions
                                                           s)
                                                           ==> termval
                                                               M'
                                                               (canonize o
                                                               v)
                                                               t =
                                                               canonize
                                                               (
                                                               termval
                                                               M
                                                               v
                                                               t) [496];
                                                assume ~(Dom M' = {}) [497];
                                                assume !a b.
                                                           equiv a b
                                                           ==> canonize
                                                               a =
                                                               canonize
                                                               b [498];
                                                assume !a b.
                                                           equiv a b
                                                           ==> equiv b
                                                               a [499];
                                                assume !a b c.
                                                           equiv a b
                                                           ==> equiv c
                                                               b
                                                           ==> equiv a
                                                               c [500];
                                                assume !a.
                                                           equiv a
                                                           (canonize a) =
                                                           (a IN Dom M) [501];
                                                assume !a.
                                                           equiv a a =
                                                           (a IN Dom M) [502];
                                                assume {a | a IN Dom M /\
                                                            a =
                                                            canonize a},
                                                       (\f l.
                                                            canonize
                                                            (Fun M f l)),
                                                       Pred M =
                                                       M' [503];
                                                assume (\a.
                                                            (@)
                                                            (equiv a)) =
                                                       canonize [504];
                                                ~(2 * LENGTH l <= k)
                                                ==> LENGTH l -
                                                    1 -
                                                    k DIV 2 <
                                                    LENGTH l [505] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),126,125,124,123,122,121,128,504,503,502,501,500,499,498,497,496,495,494,493,492,490;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [506] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),126,125,124,123,122,121,128,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,505;
                                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,504,503,502,501,500,499,498,497,496,495,494,493,492,491,490,506;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV ETA_CONV))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,449,456,488,487,486,485,484,489;
                                            ALL (terms (functions s)) l /\
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [507] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM FORALL_TERMS_STRONG])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,449,456,455,454,459,464,481,483;
                                            functions_term
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) SUBSET
                                            functions s [508] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,449,456,455,454,459,464,481,507;
                                            interpretation
                                            (functions s,predicates s)
                                            M'
                                            ==> interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M' [509] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,449,456,455,454,459,464,481,508;
                                            interpretation (language s)
                                            M'
                                            ==> interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M' [510] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,449,456,455,454,459,464,481,509;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M' [511] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n              (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,510;
                                            ~EVEN k
                                            ==> ~(2 * LENGTH l <= k)
                                            ==> a IN Dom M
                                            ==> p,LENGTH l IN
                                                predicates s
                                            ==> ALL
                                                (\x.
                                                     functions_term x SUBSET
                                                     functions s)
                                                l
                                            ==> (!x. v x IN Dom M)
                                            ==> (!t v.
                                                     (!x. v x IN Dom M) /\
                                                     t IN
                                                     terms
                                                     (functions s)
                                                     ==> termval M'
                                                         (canonize o v)
                                                         t =
                                                         canonize
                                                         (termval M v
                                                         t))
                                            ==> (!x.
                                                     canonize (v x) IN
                                                     {a | a IN Dom M /\
                                                          a =
                                                          canonize a}) [512]
                                            proof
                                              assume ~EVEN k [513];
                                              assume ~(2 * LENGTH l <=
                                                       k) [514];
                                              assume a IN Dom M [515];
                                              assume p,LENGTH l IN
                                                     predicates s [516];
                                              assume ALL
                                                     (\x.
                                                          functions_term
                                                          x SUBSET
                                                          functions s)
                                                     l [517];
                                              assume !x. v x IN Dom M [518];
                                              assume !t v.
                                                         (!x.
                                                              v x IN
                                                              Dom M) /\
                                                         t IN
                                                         terms
                                                         (functions s)
                                                         ==> termval M'
                                                             (canonize o
                                                              v)
                                                             t =
                                                             canonize
                                                             (termval M
                                                              v
                                                             t) [519];
                                              !x.
                                                  canonize (v x) IN
                                                  Dom M /\
                                                  canonize (v x) =
                                                  canonize
                                                  (canonize (v x)) [520] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,519,518,517,516,515,514,513;
                                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,519,518,517,516,515,514,513,520;
                                            !x.
                                                canonize (v x) IN
                                                {a | a IN Dom M /\
                                                     a = canonize a} [521] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,512;
                                            !x.
                                                (canonize o v) x IN
                                                Dom
                                                ({a | a IN Dom M /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M) [522] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; o_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,521;
                                            !x.
                                                (canonize o v) x IN
                                                Dom M' [523] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,522;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M' /\
                                            (!x.
                                                 (canonize o v) x IN
                                                 Dom M') [524] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,511,523;
                                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,524;
                                          ?any.
                                              interpretation
                                              (functions_term
                                               (EL
                                                (LENGTH l -
                                                 1 -
                                                 k DIV 2)
                                               l),
                                               any)
                                              M' /\
                                              valuation M'
                                              (canonize o v) [525] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,482;
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom M' [526] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,525;
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom M /\
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) =
                                          canonize
                                          (termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l))
                                          ==> termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M [527] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481;
                                          termval
                                          ({a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M)
                                          (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          {a | a IN Dom M /\
                                               a = canonize a}
                                          ==> termval
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M)
                                              (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M [528] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,527;
                                          termval
                                          ({a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M)
                                          (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom
                                          ({a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M)
                                          ==> termval
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M)
                                              (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M [529] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,528;
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom M'
                                          ==> termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M [530] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,529;
                                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval M' ((canonize:A->A) o v)\n                                 (EL (LENGTH l - 1 - k DIV 2) l) IN\n                      (Dom M' :A->bool)")
  MP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,481,526,530;
                                        (if EVEN k
                                         then termval M v
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l)
                                         else termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l)) IN
                                        Dom M [531] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,465,480;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,464,531;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "2 * LENGTH (l:term list) <= k")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,461,463;
                                    !x.
                                        (if 2 * LENGTH l <= x
                                         then a
                                         else if EVEN x
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     x DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     x DIV 2)
                                                   l)) IN
                                        Dom M [532] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,460;
                                    valuation M
                                    (\n.
                                         if 2 * LENGTH l <= n
                                         then a
                                         else if EVEN n
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)) [533] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,532;
                                    (!t.
                                        MEM t l /\
                                        terms (functions s) t
                                        ==> Pred M 0
                                            [termval M v t;
                                             termval M' (canonize o v)
                                             t]) [534]
                                    proof
                                      let t be term;
                                      (terms (functions s) t
                                      ==> MEM t l
                                      ==> Pred M 0
                                          [termval M v t;
                                           termval M' (canonize o v) t]) [535]
                                      proof
                                        assume terms (functions s) t [536];
                                        assume MEM t l [537];
                                        functions_term t SUBSET
                                        functions s [538] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,536;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term t,
                                             functions s)
                                            M [539] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,538;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term t,
                                             functions s)
                                            M [540] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,539;
                                        interpretation
                                        (functions_term t,functions s)
                                        M [541] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                     (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,540;
                                        interpretation
                                        (functions_term t,functions s)
                                        M /\
                                        valuation M v [542] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,541;
                                        ?any.
                                            interpretation
                                            (functions_term t,any)
                                            M /\
                                            valuation M v [543] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,542;
                                        termval M v t IN Dom M [544] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,543;
                                        equiv (termval M v t)
                                        (canonize (termval M v t)) [545] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "termval M v t IN (Dom(M):A->bool)")
  (fun th -> ASM_MESON_TAC [th])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,544;
                                        (termval M v t IN Dom M /\
                                        canonize (termval M v t) IN
                                        Dom M /\
                                        Pred M 0
                                        [termval M v t;
                                         canonize (termval M v t)]
                                        ==> Pred M 0
                                            [termval M v t;
                                             canonize (termval M v t)]) [546] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536;
                                        (equiv (termval M v t)
                                        (canonize (termval M v t))
                                        ==> Pred M 0
                                            [termval M v t;
                                             canonize (termval M v t)]) [547] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,546;
                                        (Pred M 0
                                        [termval M v t;
                                         canonize (termval M v t)]) [548] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(equiv:A->A->bool) (termval M v t)\n                                       (canonize (termval M v t))")
  MP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,545,547;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,537,536,548;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,535;
                                    (!x.
                                        MEM x l /\
                                        terms (functions s) x
                                        ==> Pred M 0
                                            [termval M v x;
                                             termval M' (canonize o v)
                                             x]) [549] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,534;
                                    (!x.
                                        MEM x l /\
                                        functions_term x SUBSET
                                        functions s
                                        ==> Pred M 0
                                            [termval M v x;
                                             termval M' (canonize o v)
                                             x]) [550] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORALL_TERMS_STRONG]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,549;
                                    (!x.
                                         MEM x l /\
                                         (\x.
                                              functions_term x SUBSET
                                              functions s)
                                         x
                                         ==> (\x.
                                                  Pred M 0
                                                  [termval M v x;
                                                   termval M'
                                                   (canonize o v)
                                                   x])
                                             x) /\
                                    ALL
                                    (\x.
                                         functions_term x SUBSET
                                         functions s)
                                    l [551] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,550;
                                    ?P.
                                        (!x.
                                             MEM x l /\ P x
                                             ==> (\x.
                                                      Pred M 0
                                                      [termval M v x;
                                                       termval M'
                                                       (canonize o v)
                                                       x])
                                                 x) /\
                                        ALL P l [552] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x. functions_term x SUBSET functions s"))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,551;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [termval M v x;
                                          termval M' (canonize o v) x])
                                    l [553] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,552;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         ((\x.
                                               [termval M v x;
                                                termval M'
                                                (canonize o v)
                                                x])
                                         x))
                                    l [554] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,553;
                                    ALL
                                    (Pred M 0 o
                                     (\x.
                                          [termval M v x;
                                           termval M' (canonize o v) x]))
                                    l [555] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,554;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [termval M v x;
                                          termval M'
                                          (\x. canonize (v x))
                                          x])
                                    l [556] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,555;
                                    ALL2 (\x y. Pred M 0 [x; y])
                                    (MAP (termval M v) l)
                                    (MAP
                                     (termval M' (\x. canonize (v x)))
                                    l) [557] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,556;
                                    (ALL2:(A->A->bool)->(A)list->(A)list->bool)
                                    (\(x:A) (y:A).
                                         (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         0
                                         [(x:A); (y:A)])
                                    ((MAP:(term->A)->(term)list->(A)list)
                                     (\(_629468:term).
                                          (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (v:num->A)
                                          (_629468:term))
                                    (l:(term)list))
                                    ((MAP:(term->A)->(term)list->(A)list)
                                     (\(_629470:term).
                                          (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                          (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          (\(x:num).
                                               (canonize:A->A)
                                               ((v:num->A) (x:num)))
                                          (_629470:term))
                                    (l:(term)list)) [558] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,557;
                                    ALL2 (\x y. Pred M 0 [x; y])
                                    (MAP
                                     (termval M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (\x.
                                                         canonize (v x))
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)))
                                    (MAP FST (Varpairs (LENGTH l))))
                                    (MAP
                                     (termval M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (\x.
                                                         canonize (v x))
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)))
                                    (MAP SND (Varpairs (LENGTH l)))) [559] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,558;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [(termval M
                                           (\n.
                                                if 2 * LENGTH l <= n
                                                then a
                                                else if EVEN n
                                                     then termval M v
                                                          (EL
                                                           (LENGTH l -
                                                            1 -
                                                            n DIV 2)
                                                          l)
                                                     else termval M'
                                                          (\x.
                                                              canonize
                                                              (v x))
                                                          (EL
                                                           (LENGTH l -
                                                            1 -
                                                            n DIV 2)
                                                          l)) o
                                           FST)
                                          x;
                                          (termval M
                                           (\n.
                                                if 2 * LENGTH l <= n
                                                then a
                                                else if EVEN n
                                                     then termval M v
                                                          (EL
                                                           (LENGTH l -
                                                            1 -
                                                            n DIV 2)
                                                          l)
                                                     else termval M'
                                                          (\x.
                                                              canonize
                                                              (v x))
                                                          (EL
                                                           (LENGTH l -
                                                            1 -
                                                            n DIV 2)
                                                          l)) o
                                           SND)
                                          x])
                                    (Varpairs (LENGTH l)) [560] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; FORALL2_VARPAIRS]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,559;
                                    ALL2 (\x y. Pred M 0 [x; y])
                                    (MAP
                                     (termval M
                                      (\n.
                                           if 2 * LENGTH l <= n
                                           then a
                                           else if EVEN n
                                                then termval M v
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       n DIV 2)
                                                     l)
                                                else termval M'
                                                     (\x.
                                                          canonize
                                                          (v x))
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       n DIV 2)
                                                     l)) o
                                      FST)
                                    (Varpairs (LENGTH l)))
                                    (MAP
                                     (termval M
                                      (\n.
                                           if 2 * LENGTH l <= n
                                           then a
                                           else if EVEN n
                                                then termval M v
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       n DIV 2)
                                                     l)
                                                else termval M'
                                                     (\x.
                                                          canonize
                                                          (v x))
                                                     (EL
                                                      (LENGTH l -
                                                       1 -
                                                       n DIV 2)
                                                     l)) o
                                      SND)
                                    (Varpairs (LENGTH l))) [561] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,560;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [termval M
                                          (\n.
                                               if 2 * LENGTH l <= n
                                               then a
                                               else if EVEN n
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)
                                                    else termval M'
                                                         (\x.
                                                              canonize
                                                              (v x))
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l))
                                          (FST x);
                                          termval M
                                          (\n.
                                               if 2 * LENGTH l <= n
                                               then a
                                               else if EVEN n
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)
                                                    else termval M'
                                                         (\x.
                                                              canonize
                                                              (v x))
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l))
                                          (SND x)])
                                    (Varpairs (LENGTH l)) [562] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_VARPAIRS]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,559;
                                    ALL
                                    (\x.
                                         holds M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (\x.
                                                             canonize
                                                             (v x))
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l))
                                         (Atom 0 [FST x; SND x]))
                                    (Varpairs (LENGTH l)) [563] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; MAP; termval]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,562;
                                    ALL
                                    (holds M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (canonize o v)
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)) o
                                     (\(s,t). Atom 0 [s; t]))
                                    (Varpairs (LENGTH l)) [564] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_LEMMA; o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,563;
                                    ALL
                                    (holds M
                                    (\n.
                                         if 2 * LENGTH l <= n
                                         then a
                                         else if EVEN n
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)))
                                    (MAP (\(s,t). Atom 0 [s; t])
                                    (Varpairs (LENGTH l))) [565] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,564;
                                    valuation M
                                    (\n.
                                         if 2 * LENGTH l <= n
                                         then a
                                         else if EVEN n
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)) /\
                                    ALL
                                    (holds M
                                    (\n.
                                         if 2 * LENGTH l <= n
                                         then a
                                         else if EVEN n
                                              then termval M v
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)
                                              else termval M'
                                                   (canonize o v)
                                                   (EL
                                                    (LENGTH l -
                                                     1 -
                                                     n DIV 2)
                                                   l)))
                                    (MAP (\(s,t). Atom 0 [s; t])
                                    (Varpairs (LENGTH l))) [566] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,533,565;
                                    (valuation M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (canonize o v)
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)) /\
                                     ALL
                                     (holds M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (canonize o v)
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)))
                                     (MAP (\(s,t). Atom 0 [s; t])
                                     (Varpairs (LENGTH l)))
                                     ==> Pred M p (MAP (termval M v) l) =
                                         Pred M p
                                         (MAP
                                          (termval M' (canonize o v))
                                         l))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [567] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (CONV_TAC SYM_CONV) (MATCH_MP_TAC th))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,566;
                                    (valuation M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (canonize o v)
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l))
                                     ==> ALL
                                         (holds M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)))
                                         (MAP (\(s,t). Atom 0 [s; t])
                                         (Varpairs (LENGTH l)))
                                     ==> Pred M p (MAP (termval M v) l) =
                                         Pred M p
                                         (MAP
                                          (termval M' (canonize o v))
                                         l))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [568] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,567;
                                    ((valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     (\(n:num).
                                          if 2 *
                                             (LENGTH:(term)list->num)
                                             (l:(term)list) <=
                                             (n:num)
                                          then (a:A)
                                          else if (EVEN:num->bool)
                                                  (n:num)
                                               then (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    (v:num->A)
                                                    ((EL:num->(term)list->term)
                                                     ((LENGTH:(term)list->num)
                                                      (l:(term)list) -
                                                      1 -
                                                      (n:num) DIV 2)
                                                    (l:(term)list))
                                               else (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                    (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    ((canonize:A->A) o
                                                     (v:num->A))
                                                    ((EL:num->(term)list->term)
                                                     ((LENGTH:(term)list->num)
                                                      (l:(term)list) -
                                                      1 -
                                                      (n:num) DIV 2)
                                                    (l:(term)list)))
                                     ==> (ALL:(form->bool)->(form)list->bool)
                                         ((holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         (\(n:num).
                                              if 2 *
                                                 (LENGTH:(term)list->num)
                                                 (l:(term)list) <=
                                                 (n:num)
                                              then (a:A)
                                              else if (EVEN:num->bool)
                                                      (n:num)
                                                   then (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                        (v:num->A)
                                                        ((EL:num->(term)list->term)
                                                         ((LENGTH:(term)list->num)
                                                          (l:(term)list) -
                                                          1 -
                                                          (n:num) DIV 2)
                                                        (l:(term)list))
                                                   else (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                                        (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                        ((canonize:A->A) o
                                                         (v:num->A))
                                                        ((EL:num->(term)list->term)
                                                         ((LENGTH:(term)list->num)
                                                          (l:(term)list) -
                                                          1 -
                                                          (n:num) DIV 2)
                                                        (l:(term)list))))
                                         ((MAP:(term#term->form)->(term#term)list->(form)list)
                                          (\((s:term),(t:term)).
                                               (Atom:num->(term)list->form)
                                               0
                                               [(s:term); (t:term)])
                                         ((Varpairs:num->(term#term)list)
                                         ((LENGTH:(term)list->num)
                                         (l:(term)list))))
                                     ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         (p:num)
                                         ((MAP:(term->A)->(term)list->(A)list)
                                          (\(_628219:term).
                                               (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                               (v:num->A)
                                               (_628219:term))
                                         (l:(term)list)) =
                                         (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         (p:num)
                                         ((MAP:(term->A)->(term)list->(A)list)
                                          (\(_628221:term).
                                               (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                               (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                               ((canonize:A->A) o
                                                (v:num->A))
                                               (_628221:term))
                                         (l:(term)list)))
                                    ==> (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (p:num)
                                        ((MAP:(term->A)->(term)list->(A)list)
                                         ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                          (M':(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         ((canonize:A->A) o (v:num->A)))
                                        (l:(term)list)) =
                                        (Pred:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->bool)
                                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        (p:num)
                                        ((MAP:(term->A)->(term)list->(A)list)
                                         ((termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         (v:num->A))
                                        (l:(term)list)) [569] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,568;
                                    (valuation M
                                     (\n.
                                          if 2 * LENGTH l <= n
                                          then a
                                          else if EVEN n
                                               then termval M v
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l)
                                               else termval M'
                                                    (canonize o v)
                                                    (EL
                                                     (LENGTH l -
                                                      1 -
                                                      n DIV 2)
                                                    l))
                                     ==> ALL
                                         (holds M
                                         (\n.
                                              if 2 * LENGTH l <= n
                                              then a
                                              else if EVEN n
                                                   then termval M v
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)
                                                   else termval M'
                                                        (canonize o v)
                                                        (EL
                                                         (LENGTH l -
                                                          1 -
                                                          n DIV 2)
                                                        l)))
                                         (MAP (\(s,t). Atom 0 [s; t])
                                         (Varpairs (LENGTH l)))
                                     ==> Pred M p
                                         (MAP
                                          (termval M
                                          (\n.
                                               if 2 * LENGTH l <= n
                                               then a
                                               else if EVEN n
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)
                                                    else termval M'
                                                         (canonize o v)
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)))
                                         (MAP FST
                                         (Varpairs (LENGTH l)))) =
                                         Pred M p
                                         (MAP
                                          (termval M
                                          (\n.
                                               if 2 * LENGTH l <= n
                                               then a
                                               else if EVEN n
                                                    then termval M v
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)
                                                    else termval M'
                                                         (canonize o v)
                                                         (EL
                                                          (LENGTH l -
                                                           1 -
                                                           n DIV 2)
                                                         l)))
                                         (MAP SND
                                         (Varpairs (LENGTH l)))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [570] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,569;
                                    (!w.
                                         valuation M w
                                         ==> ALL (holds M w)
                                             (MAP
                                              (\(s,t). Atom 0 [s; t])
                                             (Varpairs (LENGTH l)))
                                         ==> Pred M p
                                             (MAP (termval M w)
                                             (MAP FST
                                             (Varpairs (LENGTH l)))) =
                                             Pred M p
                                             (MAP (termval M w)
                                             (MAP SND
                                             (Varpairs (LENGTH l)))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [571] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\n:num. if 2 * LENGTH l <= n then a\n              else if EVEN(n)\n              then termval M v\n                     (EL ((LENGTH l - 1) - (n DIV 2)) l) :A\n              else termval M' (canonize o v)\n                     (EL ((LENGTH l - 1) - (n DIV 2)) l)")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,570;
                                    (!w.
                                         valuation M w
                                         ==> ALL (holds M w)
                                             (MAP
                                              (\(s,t). Atom 0 [s; t])
                                             (Varpairs (LENGTH l)))
                                         ==> Pred M p
                                             (MAP (termval M w o FST)
                                             (Varpairs (LENGTH l))) =
                                             Pred M p
                                             (MAP (termval M w o SND)
                                             (Varpairs (LENGTH l))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [572] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP_o]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,571;
                                    (!w.
                                         valuation M w
                                         ==> holds M w
                                             (ITLIST (&&)
                                              (MAP (\(s,t). s === t)
                                              (Varpairs (LENGTH l)))
                                              True -->
                                              (Atom p
                                               (MAP FST
                                               (Varpairs (LENGTH l))) <->
                                               Atom p
                                               (MAP SND
                                               (Varpairs (LENGTH l))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [573] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_ANDS; Equal_DEF; MAP; GSYM MAP_o]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,572;
                                    (~(Dom M = {})
                                     ==> (!w.
                                              valuation M w
                                              ==> holds M w
                                                  (ITLIST (&&)
                                                   (MAP
                                                    (\(s,t). s === t)
                                                   (Varpairs
                                                   (LENGTH l)))
                                                   True -->
                                                   (Atom p
                                                    (MAP FST
                                                    (Varpairs
                                                    (LENGTH l))) <->
                                                    Atom p
                                                    (MAP SND
                                                    (Varpairs
                                                    (LENGTH l)))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [574] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,573;
                                    holds M (\n. a)
                                    (uclose
                                    (ITLIST (&&)
                                     (MAP (\(s,t). s === t)
                                     (Varpairs (LENGTH l)))
                                     True -->
                                     (Atom p
                                      (MAP FST (Varpairs (LENGTH l))) <->
                                      Atom p
                                      (MAP SND (Varpairs (LENGTH l))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [575] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLDS_UCLOSE_ANY))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,574;
                                    (p,LENGTH l IN SND (language s)
                                     ==> holds M (\n. a)
                                         (uclose
                                         (ITLIST (&&)
                                          (MAP (\(s,t). s === t)
                                          (Varpairs (LENGTH l)))
                                          True -->
                                          (Atom p
                                           (MAP FST
                                           (Varpairs (LENGTH l))) <->
                                           Atom p
                                           (MAP SND
                                           (Varpairs (LENGTH l)))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [576] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [language]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,575;
                                    (valuation M (\n. a) /\
                                     p,LENGTH l IN SND (language s)
                                     ==> holds M (\n. a)
                                         (uclose
                                         (ITLIST (&&)
                                          (MAP (\(s,t). s === t)
                                          (Varpairs (LENGTH l)))
                                          True -->
                                          (Atom p
                                           (MAP FST
                                           (Varpairs (LENGTH l))) <->
                                           Atom p
                                           (MAP SND
                                           (Varpairs (LENGTH l)))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [577] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,576;
                                    (!v.
                                         valuation M v /\
                                         p,LENGTH l IN SND (language s)
                                         ==> holds M v
                                             (uclose
                                             (ITLIST (&&)
                                              (MAP (\(s,t). s === t)
                                              (Varpairs (LENGTH l)))
                                              True -->
                                              (Atom p
                                               (MAP FST
                                               (Varpairs (LENGTH l))) <->
                                               Atom p
                                               (MAP SND
                                               (Varpairs (LENGTH l)))))))
                                    ==> Pred M p
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) =
                                        Pred M p (MAP (termval M v) l) [578] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n:num. a:A")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,577;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,459,578;
                                  (!v.
                                       valuation M v /\
                                       p,LENGTH l IN SND (language s)
                                       ==> holds M v
                                           (uclose
                                           (ITLIST (&&)
                                            (MAP (\(s,t). s === t)
                                            (Varpairs (LENGTH l)))
                                            True -->
                                            (Atom p
                                             (MAP FST
                                             (Varpairs (LENGTH l))) <->
                                             Atom p
                                             (MAP SND
                                             (Varpairs (LENGTH l)))))))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [579] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a:A. a IN Dom(M)") CHOOSE_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,457,458;
                                  (!v.
                                       valuation M v /\
                                       p,LENGTH l IN SND (language s)
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [580] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Eqaxiom_Pred]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,579;
                                  (!v.
                                       valuation M v /\
                                       p,LENGTH l IN SND (language s) /\
                                       Eqaxiom_Pred (p,LENGTH l) =
                                       Eqaxiom_Pred (p,LENGTH l)
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [581] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,580;
                                  (!pa v.
                                       valuation M v /\
                                       pa IN SND (language s) /\
                                       Eqaxiom_Pred (p,LENGTH l) =
                                       Eqaxiom_Pred pa
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [582] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(p:num,LENGTH(l:term list))")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,581;
                                  (!v pa.
                                       valuation M v /\
                                       pa IN SND (language s) /\
                                       Eqaxiom_Pred (p,LENGTH l) =
                                       Eqaxiom_Pred pa
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [583] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,582;
                                  (!v.
                                       valuation M v /\
                                       (?pa.
                                            pa IN SND (language s) /\
                                            Eqaxiom_Pred (p,LENGTH l) =
                                            Eqaxiom_Pred pa)
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [584] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,583;
                                  (!p v.
                                       valuation M v /\
                                       (?pa.
                                            pa IN SND (language s) /\
                                            p = Eqaxiom_Pred pa)
                                       ==> holds M v p)
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [585] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "Eqaxiom_Pred (p,LENGTH (l:term list))")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,584;
                                  (!v p.
                                       valuation M v /\
                                       (?pa.
                                            pa IN SND (language s) /\
                                            p = Eqaxiom_Pred pa)
                                       ==> holds M v p)
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [586] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,585;
                                  (!v p.
                                       valuation M v /\
                                       p IN
                                       {Eqaxiom_Pred pa | pa IN
                                                          SND
                                                          (language s)}
                                       ==> holds M v p)
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [587] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,586;
                                  M satisfies
                                  {Eqaxiom_Pred pa | pa IN
                                                     SND (language s)}
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [588] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,449,456,455,454,587;
                                  Pred M p
                                  (MAP (termval M' (canonize o v)) l) =
                                  Pred M p (MAP (termval M v) l) [589] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies {Eqaxiom_Pred pa | pa IN SND (language s)}")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,456,455,454,588;
                                  Pred M p
                                  (MAP
                                   (termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                   (canonize o v))
                                  l) =
                                  Pred M p (MAP (termval M v) l) [590] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,456,455,454,589;
                                  Pred
                                  ({a | a IN Dom M /\ a = canonize a},
                                   (\f l. canonize (Fun M f l)),
                                   Pred M)
                                  p
                                  (MAP
                                   (termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                   (canonize o v))
                                  l) =
                                  Pred M p (MAP (termval M v) l) [591] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,456,455,454,590;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,456,455,454,591;
                                valuation M v /\
                                ALL
                                ((\x. x SUBSET functions s) o
                                 functions_term)
                                l /\
                                p,LENGTH l IN predicates s
                                ==> Pred M' p
                                    (MAP (termval M' (canonize o v)) l) =
                                    Pred M p (MAP (termval M v) l) [592] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC (REWRITE_RULE [o_DEF]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,453;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma3 = prove ((parse_term \"{x} SUBSET s <=> x IN s\"), (SET_TAC [])) in\nlet lemma4a =\n  prove\n    ((parse_term \"s UNION t SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nlet lemma4 =\n  prove\n    ((parse_term \"!l. LIST_UNION l SUBSET s <=> ALL (\\\\x. x SUBSET s) l\"),\n      (then_\n         (then_\n            (then_ LIST_INDUCT_TAC\n               (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n            (REPEAT STRIP_TAC)) (ASM_REWRITE_TAC [lemma4a]))) in\nREWRITE_TAC [lemma3; lemma4; ALL_MAP]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,592;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,452;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:term list")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,451;
                          !a0 a1 v.
                              valuation M v /\
                              LIST_UNION (MAP functions_term a1) SUBSET
                              functions s /\
                              {(a0,LENGTH a1)} SUBSET predicates s
                              ==> Pred M' a0
                                  (MAP (termval M' (canonize o v)) a1) =
                                  Pred M a0 (MAP (termval M v) a1) [593] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,450;
                          !a0 a1.
                              (!v.
                                   valuation M v /\
                                   functions_form a0 SUBSET functions s /\
                                   predicates_form a0 SUBSET
                                   predicates s
                                   ==> holds M' (canonize o v) a0 =
                                       holds M v a0) /\
                              (!v.
                                   valuation M v /\
                                   functions_form a1 SUBSET functions s /\
                                   predicates_form a1 SUBSET
                                   predicates s
                                   ==> holds M' (canonize o v) a1 =
                                       holds M v a1)
                              ==> (!v.
                                       valuation M v /\
                                       (functions_form a0 SUBSET
                                        functions s /\
                                        functions_form a1 SUBSET
                                        functions s) /\
                                       predicates_form a0 SUBSET
                                       predicates s /\
                                       predicates_form a1 SUBSET
                                       predicates s
                                       ==> (holds M' (canonize o v) a0
                                            ==> holds M' (canonize o v)
                                                a1) =
                                           (holds M v a0
                                            ==> holds M v a1)) [594] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449;
                          !a0 a1.
                              (!v.
                                   valuation M v /\
                                   functions_form a1 SUBSET functions s /\
                                   predicates_form a1 SUBSET
                                   predicates s
                                   ==> holds M' (canonize o v) a1 =
                                       holds M v a1)
                              ==> (!v.
                                       valuation M v /\
                                       functions_form a1 SUBSET
                                       functions s /\
                                       predicates_form a1 SUBSET
                                       predicates s
                                       ==> (!a.
                                                a IN Dom M'
                                                ==> holds M'
                                                    (valmod (a0,a)
                                                    (canonize o v))
                                                    a1) =
                                           (!a.
                                                a IN Dom M
                                                ==> holds M
                                                    (valmod (a0,a) v)
                                                    a1)) [595]
                          proof
                            let a0 be num;
                            let a1 be form;
                            !v.
                                valuation M v /\
                                functions_form a1 SUBSET functions s /\
                                predicates_form a1 SUBSET predicates s
                                ==> (!a.
                                         a IN Dom M'
                                         ==> holds M'
                                             (valmod (a0,a)
                                             (canonize o v))
                                             a1) =
                                    (!a.
                                         a IN Dom M
                                         ==> holds M'
                                             (valmod (a0,canonize a)
                                             (canonize o v))
                                             a1) [596]
                            proof
                              let v be num->A;
                              predicates_form a1 SUBSET predicates s
                              ==> functions_form a1 SUBSET functions s
                              ==> valuation M v
                              ==> (!a.
                                       a IN Dom M'
                                       ==> holds M'
                                           (valmod (a0,a)
                                           (canonize o v))
                                           a1) =
                                  (!a.
                                       a IN Dom M
                                       ==> holds M'
                                           (valmod (a0,canonize a)
                                           (canonize o v))
                                           a1) [597]
                              proof
                                assume predicates_form a1 SUBSET
                                       predicates s [598];
                                assume functions_form a1 SUBSET
                                       functions s [599];
                                assume valuation M v [600];
                                !P.
                                    (!a. a IN Dom M' ==> P a) =
                                    (!a. a IN Dom M ==> P (canonize a)) [601]
                                proof
                                  let P be A->bool;
                                  (!a.
                                       a IN Dom M /\ a = canonize a
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [602] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,600,599,598;
                                  (!a.
                                       a IN
                                       {a | a IN Dom M /\
                                            a = canonize a}
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [603] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,600,599,598,602;
                                  (!a.
                                       a IN
                                       Dom
                                       ({a | a IN Dom M /\
                                             a = canonize a},
                                        (\f l. canonize (Fun M f l)),
                                        Pred M)
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [604] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,600,599,598,603;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,600,599,598,604;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!P. (!a:A. a IN Dom(M') ==> P a) <=>\n                        (!a:A. a IN Dom(M) ==> P(canonize a))")
  (fun th -> REWRITE_TAC [th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,600,599,598,601;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,597;
                            !v.
                                valuation M v /\
                                functions_form a1 SUBSET functions s /\
                                predicates_form a1 SUBSET predicates s
                                ==> (!a.
                                         a IN Dom M'
                                         ==> holds M'
                                             (valmod (a0,a)
                                             (canonize o v))
                                             a1) =
                                    (!a.
                                         a IN Dom M
                                         ==> holds M'
                                             (canonize o
                                              valmod (a0,a) v)
                                             a1) [605] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let clemma1 =\n  prove\n    ((parse_term\n        \"canonize o valmod (x,a) v = valmod (x,canonize a) (canonize o v)\"),\n      (then_\n         (then_ (then_ (REWRITE_TAC [FUN_EQ_THM; o_THM; valmod]) GEN_TAC)\n            COND_CASES_TAC) (ASM_REWRITE_TAC []))) in\nREWRITE_TAC [clemma1]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,596;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> SIMP_TAC [GSYM th; VALUATION_VALMOD])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,605;
                          (!a0 a1 v.
                               valuation M v /\
                               LIST_UNION (MAP functions_term a1) SUBSET
                               functions s /\
                               {(a0,LENGTH a1)} SUBSET predicates s
                               ==> Pred M' a0
                                   (MAP (termval M' (canonize o v)) a1) =
                                   Pred M a0 (MAP (termval M v) a1)) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a0 SUBSET
                                    functions s /\
                                    predicates_form a0 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a0 =
                                        holds M v a0) /\
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        (functions_form a0 SUBSET
                                         functions s /\
                                         functions_form a1 SUBSET
                                         functions s) /\
                                        predicates_form a0 SUBSET
                                        predicates s /\
                                        predicates_form a1 SUBSET
                                        predicates s
                                        ==> (holds M' (canonize o v) a0
                                             ==> holds M'
                                                 (canonize o v)
                                                 a1) =
                                            (holds M v a0
                                             ==> holds M v a1))) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        functions_form a1 SUBSET
                                        functions s /\
                                        predicates_form a1 SUBSET
                                        predicates s
                                        ==> (!a.
                                                 a IN Dom M'
                                                 ==> holds M'
                                                     (valmod (a0,a)
                                                     (canonize o v))
                                                     a1) =
                                            (!a.
                                                 a IN Dom M
                                                 ==> holds M
                                                     (valmod (a0,a) v)
                                                     a1))) [606] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,593,594,595;
                          (!a0 a1 v.
                               valuation M v /\
                               LIST_UNION (MAP functions_term a1) SUBSET
                               functions s /\
                               {(a0,LENGTH a1)} SUBSET predicates s
                               ==> Pred M' a0
                                   (MAP (termval M' (canonize o v)) a1) =
                                   Pred M a0 (MAP (termval M v) a1)) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a0 SUBSET
                                    functions s /\
                                    predicates_form a0 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a0 =
                                        holds M v a0) /\
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        functions_form a0 UNION
                                        functions_form a1 SUBSET
                                        functions s /\
                                        predicates_form a0 UNION
                                        predicates_form a1 SUBSET
                                        predicates s
                                        ==> (holds M' (canonize o v) a0
                                             ==> holds M'
                                                 (canonize o v)
                                                 a1) =
                                            (holds M v a0
                                             ==> holds M v a1))) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        functions_form a1 SUBSET
                                        functions s /\
                                        predicates_form a1 SUBSET
                                        predicates s
                                        ==> (!a.
                                                 a IN Dom M'
                                                 ==> holds M'
                                                     (valmod (a0,a)
                                                     (canonize o v))
                                                     a1) =
                                            (!a.
                                                 a IN Dom M
                                                 ==> holds M
                                                     (valmod (a0,a) v)
                                                     a1))) [607] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let slemma1 =\n  prove\n    ((parse_term \"(s UNION t) SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nREWRITE_TAC [slemma1]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,606;
                          (!v.
                               valuation M v /\
                               functions_form False SUBSET functions s /\
                               predicates_form False SUBSET
                               predicates s
                               ==> holds M' (canonize o v) False =
                                   holds M v False) /\
                          (!a0 a1 v.
                               valuation M v /\
                               functions_form (Atom a0 a1) SUBSET
                               functions s /\
                               predicates_form (Atom a0 a1) SUBSET
                               predicates s
                               ==> holds M' (canonize o v) (Atom a0 a1) =
                                   holds M v (Atom a0 a1)) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a0 SUBSET
                                    functions s /\
                                    predicates_form a0 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a0 =
                                        holds M v a0) /\
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        functions_form (a0 --> a1) SUBSET
                                        functions s /\
                                        predicates_form (a0 --> a1) SUBSET
                                        predicates s
                                        ==> holds M' (canonize o v)
                                            (a0 --> a1) =
                                            holds M v (a0 --> a1))) /\
                          (!a0 a1.
                               (!v.
                                    valuation M v /\
                                    functions_form a1 SUBSET
                                    functions s /\
                                    predicates_form a1 SUBSET
                                    predicates s
                                    ==> holds M' (canonize o v) a1 =
                                        holds M v a1)
                               ==> (!v.
                                        valuation M v /\
                                        functions_form (!! a0 a1) SUBSET
                                        functions s /\
                                        predicates_form (!! a0 a1) SUBSET
                                        predicates s
                                        ==> holds M' (canonize o v)
                                            (!! a0 a1) =
                                            holds M v (!! a0 a1))) [608] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; functions_form; predicates_form]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,607;
                          !p v.
                              valuation M v /\
                              functions_form p SUBSET functions s /\
                              predicates_form p SUBSET predicates s
                              ==> holds M' (canonize o v) p =
                                  holds M v p [609] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,608;
                          (!p v.
                               valuation M v /\
                               functions_form p SUBSET functions s /\
                               predicates_form p SUBSET predicates s
                               ==> holds M' (canonize o v) p =
                                   holds M v p)
                          ==> (!s' t v.
                                   valuation M' v /\
                                   s' IN terms (functions s) /\
                                   t IN terms (functions s)
                                   ==> holds M' v (s' === t) =
                                       termval M' v s' =
                                       termval M' v t) /\
                              M' satisfies s [610]
                          proof
                            assume !p v.
                                       valuation M v /\
                                       functions_form p SUBSET
                                       functions s /\
                                       predicates_form p SUBSET
                                       predicates s
                                       ==> holds M' (canonize o v) p =
                                           holds M v p [611];
                            !t t' v.
                                valuation M' v /\
                                t IN terms (functions s) /\
                                t' IN terms (functions s)
                                ==> holds M' v (t === t') =
                                    termval M' v t =
                                    termval M' v t' [612]
                            proof
                              let t be term;
                              !u v.
                                  valuation M' v /\
                                  t IN terms (functions s) /\
                                  u IN terms (functions s)
                                  ==> holds M' v (t === u) =
                                      termval M' v t =
                                      termval M' v u [613]
                              proof
                                let u be term;
                                !v.
                                    valuation M' v /\
                                    t IN terms (functions s) /\
                                    u IN terms (functions s)
                                    ==> holds M' v (t === u) =
                                        termval M' v t =
                                        termval M' v u [614]
                                proof
                                  let v be num->A;
                                  u IN terms (functions s)
                                  ==> t IN terms (functions s)
                                  ==> valuation M' v
                                  ==> holds M' v (t === u) =
                                      termval M' v t =
                                      termval M' v u [615]
                                  proof
                                    assume u IN terms (functions s) [616];
                                    assume t IN terms (functions s) [617];
                                    assume valuation M' v [618];
                                    !ppp.
                                        interpretation
                                        (functions_term t,ppp)
                                        M /\
                                        valuation M v [619]
                                    proof
                                      let ppp be num#num->bool;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [620]
                                      proof
                                        assume !x.
                                                   v x IN Dom M /\
                                                   v x = canonize (v x) [621];
                                        (!x.
                                             Dom M (v x) /\
                                             v x = canonize (v x))
                                        ==> terms (functions s) u
                                        ==> terms (functions s) t
                                        ==> (!p v.
                                                 valuation M v /\
                                                 functions_form p SUBSET
                                                 functions s /\
                                                 predicates_form p SUBSET
                                                 predicates s
                                                 ==> holds M'
                                                     (canonize o v)
                                                     p =
                                                     holds M v p)
                                        ==> (!t v.
                                                 valuation M v /\
                                                 terms (functions s) t
                                                 ==> termval M'
                                                     (canonize o v)
                                                     t =
                                                     canonize
                                                     (termval M v t))
                                        ==> interpretation (language s)
                                            M'
                                        ==> ~(Dom M' = {})
                                        ==> (!a b.
                                                 equiv a b
                                                 ==> canonize a =
                                                     canonize b)
                                        ==> (!a b.
                                                 equiv a b
                                                 ==> equiv b a)
                                        ==> (!a b c.
                                                 equiv a b
                                                 ==> equiv c b
                                                 ==> equiv a c)
                                        ==> (!a.
                                                 equiv a (canonize a) =
                                                 Dom M a)
                                        ==> (!a. equiv a a = Dom M a)
                                        ==> {a | Dom M a /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M =
                                            M'
                                        ==> (\a. @b. equiv a b) =
                                            canonize
                                        ==> (\a b.
                                                 Dom M a /\
                                                 Dom M b /\
                                                 Pred M 0 [a; b]) =
                                            equiv
                                        ==> M satisfies
                                            {Eqaxiom_Pred pa | 
                                            SND (language s)
                                            pa}
                                        ==> M satisfies
                                            {Eqaxiom_Func fa | 
                                            FST (language s)
                                            fa}
                                        ==> terms (functions s) t [622]
                                        proof
                                          assume !x.
                                                     Dom M (v x) /\
                                                     v x =
                                                     canonize (v x) [623];
                                          assume terms (functions s) u [624];
                                          assume terms (functions s) t [625];
                                          assume !p v.
                                                     valuation M v /\
                                                     functions_form p SUBSET
                                                     functions s /\
                                                     predicates_form p SUBSET
                                                     predicates s
                                                     ==> holds M'
                                                         (canonize o v)
                                                         p =
                                                         holds M v p [626];
                                          assume !t v.
                                                     valuation M v /\
                                                     terms
                                                     (functions s)
                                                     t
                                                     ==> termval M'
                                                         (canonize o v)
                                                         t =
                                                         canonize
                                                         (termval M v
                                                         t) [627];
                                          assume interpretation
                                                 (language s)
                                                 M' [628];
                                          assume ~(Dom M' = {}) [629];
                                          assume !a b.
                                                     equiv a b
                                                     ==> canonize a =
                                                         canonize b [630];
                                          assume !a b.
                                                     equiv a b
                                                     ==> equiv b a [631];
                                          assume !a b c.
                                                     equiv a b
                                                     ==> equiv c b
                                                     ==> equiv a c [632];
                                          assume !a.
                                                     equiv a
                                                     (canonize a) =
                                                     Dom M a [633];
                                          assume !a.
                                                     equiv a a =
                                                     Dom M a [634];
                                          assume {a | Dom M a /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M =
                                                 M' [635];
                                          assume (\a. @b. equiv a b) =
                                                 canonize [636];
                                          assume (\a b.
                                                      Dom M a /\
                                                      Dom M b /\
                                                      Pred M 0 [a; b]) =
                                                 equiv [637];
                                          assume M satisfies
                                                 {Eqaxiom_Pred pa | 
                                                 SND (language s)
                                                 pa} [638];
                                          assume M satisfies
                                                 {Eqaxiom_Func fa | 
                                                 FST (language s)
                                                 fa} [639];
                                          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),125,124,123,122,639,638,637,636,635,634,633,632,631,630,629,628,627,626,625,624,623;
                                        terms (functions s) t [640] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,622;
                                        functions_term t SUBSET
                                        functions s [641] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,640;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term t,ppp)
                                            M [642] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,641;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term t,ppp)
                                            M [643] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,642;
                                        interpretation
                                        (functions_term t,ppp)
                                        M [644] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                    (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,643;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,621,644;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [645] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,620;
                                      valuation
                                      ({a | a IN Dom M /\
                                            a = canonize a},
                                       (\f l. canonize (Fun M f l)),
                                       Pred M)
                                      v
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          valuation M v [646] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,645;
                                      valuation M' v
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          valuation M v [647] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,646;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,647;
                                    ?any.
                                        interpretation
                                        (functions_term t,any)
                                        M /\
                                        valuation M v [648] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,619;
                                    termval M v t IN Dom M [649] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,648;
                                    !ppp.
                                        interpretation
                                        (functions_term u,ppp)
                                        M /\
                                        valuation M v [650]
                                    proof
                                      let ppp be num#num->bool;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [651]
                                      proof
                                        assume !x.
                                                   v x IN Dom M /\
                                                   v x = canonize (v x) [652];
                                        (!x.
                                             Dom M (v x) /\
                                             v x = canonize (v x))
                                        ==> terms (functions s) u
                                        ==> terms (functions s) t
                                        ==> (!p v.
                                                 valuation M v /\
                                                 functions_form p SUBSET
                                                 functions s /\
                                                 predicates_form p SUBSET
                                                 predicates s
                                                 ==> holds M'
                                                     (canonize o v)
                                                     p =
                                                     holds M v p)
                                        ==> (!t v.
                                                 valuation M v /\
                                                 terms (functions s) t
                                                 ==> termval M'
                                                     (canonize o v)
                                                     t =
                                                     canonize
                                                     (termval M v t))
                                        ==> interpretation (language s)
                                            M'
                                        ==> ~(Dom M' = {})
                                        ==> (!a b.
                                                 equiv a b
                                                 ==> canonize a =
                                                     canonize b)
                                        ==> (!a b.
                                                 equiv a b
                                                 ==> equiv b a)
                                        ==> (!a b c.
                                                 equiv a b
                                                 ==> equiv c b
                                                 ==> equiv a c)
                                        ==> (!a.
                                                 equiv a (canonize a) =
                                                 Dom M a)
                                        ==> (!a. equiv a a = Dom M a)
                                        ==> {a | Dom M a /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M =
                                            M'
                                        ==> (\a. @b. equiv a b) =
                                            canonize
                                        ==> (\a b.
                                                 Dom M a /\
                                                 Dom M b /\
                                                 Pred M 0 [a; b]) =
                                            equiv
                                        ==> M satisfies
                                            {Eqaxiom_Pred pa | 
                                            SND (language s)
                                            pa}
                                        ==> M satisfies
                                            {Eqaxiom_Func fa | 
                                            FST (language s)
                                            fa}
                                        ==> terms (functions s) u [653]
                                        proof
                                          assume !x.
                                                     Dom M (v x) /\
                                                     v x =
                                                     canonize (v x) [654];
                                          assume terms (functions s) u [655];
                                          assume terms (functions s) t [656];
                                          assume !p v.
                                                     valuation M v /\
                                                     functions_form p SUBSET
                                                     functions s /\
                                                     predicates_form p SUBSET
                                                     predicates s
                                                     ==> holds M'
                                                         (canonize o v)
                                                         p =
                                                         holds M v p [657];
                                          assume !t v.
                                                     valuation M v /\
                                                     terms
                                                     (functions s)
                                                     t
                                                     ==> termval M'
                                                         (canonize o v)
                                                         t =
                                                         canonize
                                                         (termval M v
                                                         t) [658];
                                          assume interpretation
                                                 (language s)
                                                 M' [659];
                                          assume ~(Dom M' = {}) [660];
                                          assume !a b.
                                                     equiv a b
                                                     ==> canonize a =
                                                         canonize b [661];
                                          assume !a b.
                                                     equiv a b
                                                     ==> equiv b a [662];
                                          assume !a b c.
                                                     equiv a b
                                                     ==> equiv c b
                                                     ==> equiv a c [663];
                                          assume !a.
                                                     equiv a
                                                     (canonize a) =
                                                     Dom M a [664];
                                          assume !a.
                                                     equiv a a =
                                                     Dom M a [665];
                                          assume {a | Dom M a /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M =
                                                 M' [666];
                                          assume (\a. @b. equiv a b) =
                                                 canonize [667];
                                          assume (\a b.
                                                      Dom M a /\
                                                      Dom M b /\
                                                      Pred M 0 [a; b]) =
                                                 equiv [668];
                                          assume M satisfies
                                                 {Eqaxiom_Pred pa | 
                                                 SND (language s)
                                                 pa} [669];
                                          assume M satisfies
                                                 {Eqaxiom_Func fa | 
                                                 FST (language s)
                                                 fa} [670];
                                          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),125,124,123,122,670,669,668,667,666,665,664,663,662,661,660,659,658,657,656,655,654;
                                        terms (functions s) u [671] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,653;
                                        functions_term u SUBSET
                                        functions s [672] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,671;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term u,ppp)
                                            M [673] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,672;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term u,ppp)
                                            M [674] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,673;
                                        interpretation
                                        (functions_term u,ppp)
                                        M [675] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                    (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,674;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,652,675;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [676] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,651;
                                      valuation
                                      ({a | a IN Dom M /\
                                            a = canonize a},
                                       (\f l. canonize (Fun M f l)),
                                       Pred M)
                                      v
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          valuation M v [677] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,676;
                                      valuation M' v
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          valuation M v [678] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,677;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,678;
                                    ?any.
                                        interpretation
                                        (functions_term u,any)
                                        M /\
                                        valuation M v [679] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,650;
                                    termval M v u IN Dom M [680] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,679;
                                    termval M v t IN Dom M /\
                                    termval M v u IN Dom M [681] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,649,680;
                                    termval M v t IN Dom M /\
                                    termval M v u IN Dom M
                                    ==> Pred M 0
                                        [termval
                                         ({a | a IN Dom M /\
                                               a = canonize a},
                                          (\f l. canonize (Fun M f l)),
                                          Pred M)
                                         v
                                         t;
                                         termval
                                         ({a | a IN Dom M /\
                                               a = canonize a},
                                          (\f l. canonize (Fun M f l)),
                                          Pred M)
                                         v
                                         u] =
                                        termval
                                        ({a | a IN Dom M /\
                                              a = canonize a},
                                         (\f l. canonize (Fun M f l)),
                                         Pred M)
                                        v
                                        t =
                                        termval
                                        ({a | a IN Dom M /\
                                              a = canonize a},
                                         (\f l. canonize (Fun M f l)),
                                         Pred M)
                                        v
                                        u [682]
                                    proof
                                      assume termval M v t IN Dom M /\
                                             termval M v u IN Dom M [683];
                                      !x. (canonize o v) x = v x [684]
                                      proof
                                        let x be num;
                                        (!x.
                                             v x IN Dom M /\
                                             v x = canonize (v x))
                                        ==> canonize (v x) = v x [685] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683;
                                        (!x.
                                             v x IN
                                             {a | a IN Dom M /\
                                                  a = canonize a})
                                        ==> canonize (v x) = v x [686] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,685;
                                        (!x.
                                             v x IN
                                             Dom
                                             ({a | a IN Dom M /\
                                                   a = canonize a},
                                              (\f l.
                                                   canonize (Fun M f l)),
                                              Pred M))
                                        ==> canonize (v x) = v x [687] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,686;
                                        (!x. v x IN Dom M')
                                        ==> canonize (v x) = v x [688] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,687;
                                        valuation M' v
                                        ==> canonize (v x) = v x [689] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,688;
                                        canonize (v x) = v x [690] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,689;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,690;
                                      canonize o v = v [691] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,684;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> (!x. v x IN Dom M) [692] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> (!x. v x IN Dom M) [693] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,692;
                                      (!x.
                                           v x IN
                                           Dom
                                           ({a | a IN Dom M /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M))
                                      ==> (!x. v x IN Dom M) [694] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,693;
                                      (!x. v x IN Dom M')
                                      ==> (!x. v x IN Dom M) [695] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,694;
                                      valuation M' v ==> valuation M v [696] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,617,616,683,695;
                                      valuation M v [697] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,696;
                                      valuation M v
                                      ==> Pred M 0
                                          [termval M' (canonize o v) t;
                                           termval M' (canonize o v) u] =
                                          termval M' (canonize o v) t =
                                          termval M' (canonize o v) u [698]
                                      proof
                                        assume valuation M v [699];
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        (canonize (termval M v t) IN
                                         Dom M /\
                                         canonize (termval M v u) IN
                                         Dom M /\
                                         Pred M 0
                                         [canonize (termval M v t);
                                          canonize (termval M v u)]) [700] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699;
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) [701] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,700;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        equiv (termval M v t)
                                        (termval M v u) [702] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699;
                                        equiv (termval M v t)
                                        (termval M v u) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [703] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        equiv (termval M v t)
                                        (termval M v u) /\
                                        equiv (termval M v t)
                                        (termval M v u) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [704] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,702,703;
                                        ?y.
                                            equiv
                                            (canonize (termval M v t))
                                            (canonize (termval M v u)) =
                                            y /\
                                            y =
                                            canonize (termval M v t) =
                                            canonize (termval M v u) [705] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(equiv:A->A->bool) (termval M v t) (termval M v u)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,704;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [706] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,705;
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) /\
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [707] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,701,706;
                                        ?y.
                                            Pred M 0
                                            [canonize (termval M v t);
                                             canonize (termval M v u)] =
                                            y /\
                                            y =
                                            canonize (termval M v t) =
                                            canonize (termval M v u) [708] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(equiv:A->A->bool) ((canonize:A->A) (termval M v t))\n                                   (canonize (termval M v u))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,707;
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [709] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,708;
                                        Pred M 0
                                        [termval M' (canonize o v) t;
                                         termval M' (canonize o v) u] =
                                        termval M' (canonize o v) t =
                                        termval M' (canonize o v) u [710] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,709;
                                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,699,710;
                                      Pred M 0
                                      [termval M' (canonize o v) t;
                                       termval M' (canonize o v) u] =
                                      termval M' (canonize o v) t =
                                      termval M' (canonize o v) u [711] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "valuation M (v:num->A)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,697,698;
                                      Pred M 0
                                      [termval M' v t; termval M' v u] =
                                      termval M' v t =
                                      termval M' v u [712] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "canonize o (v:num->A) = v")
  (fun th -> ONCE_REWRITE_TAC [GSYM th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,691,711;
                                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,683,712;
                                    Pred M 0
                                    [termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     v
                                     t;
                                     termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     v
                                     u] =
                                    termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                    v
                                    t =
                                    termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                    v
                                    u [713] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval M v t IN (Dom(M):A->bool) /\\\n                  termval M v u IN Dom(M)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,681,682;
                                    Pred
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                    0
                                    [termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     v
                                     t;
                                     termval
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M)
                                     v
                                     u] =
                                    termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                    v
                                    t =
                                    termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                    v
                                    u [714] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,713;
                                    Pred M' 0
                                    [termval M' v t; termval M' v u] =
                                    termval M' v t =
                                    termval M' v u [715] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,714;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; holds; MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,618,617,616,715;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,615;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,614;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,613;
                            !s' t v.
                                valuation M' v /\
                                s' IN terms (functions s) /\
                                t IN terms (functions s)
                                ==> holds M' v (s' === t) =
                                    termval M' v s' =
                                    termval M' v t [716] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,612;
                            !v p.
                                p IN s
                                ==> valuation M' v
                                ==> holds M' v p [717]
                            proof
                              let v be num->A;
                              let p be form;
                              assume p IN s [718];
                              assume valuation M' v [719];
                              !x. (canonize o v) x = v x [720]
                              proof
                                let x be num;
                                (!x.
                                     v x IN Dom M /\
                                     v x = canonize (v x))
                                ==> canonize (v x) = v x [721] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718;
                                (!x.
                                     v x IN
                                     {a | a IN Dom M /\ a = canonize a})
                                ==> canonize (v x) = v x [722] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,721;
                                (!x.
                                     v x IN
                                     Dom
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M))
                                ==> canonize (v x) = v x [723] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,722;
                                (!x. v x IN Dom M')
                                ==> canonize (v x) = v x [724] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,723;
                                valuation M' v ==> canonize (v x) = v x [725] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,724;
                                canonize (v x) = v x [726] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,725;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,726;
                              canonize o v = v [727] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,720;
                              (!x.
                                   v x IN Dom M /\ v x = canonize (v x))
                              ==> (!x. v x IN Dom M) [728] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718;
                              (!x.
                                   v x IN
                                   {a | a IN Dom M /\ a = canonize a})
                              ==> (!x. v x IN Dom M) [729] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,728;
                              (!x.
                                   v x IN
                                   Dom
                                   ({a | a IN Dom M /\ a = canonize a},
                                    (\f l. canonize (Fun M f l)),
                                    Pred M))
                              ==> (!x. v x IN Dom M) [730] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,729;
                              (!x. v x IN Dom M')
                              ==> (!x. v x IN Dom M) [731] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,730;
                              valuation M' v ==> valuation M v [732] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,718,731;
                              valuation M v [733] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,732;
                              valuation M v
                              ==> holds M' (canonize o v) p [734]
                              proof
                                assume valuation M v [735];
                                p IN s
                                ==> (!x.
                                         x IN functions_form p
                                         ==> (?t.
                                                  (?f.
                                                       f IN s /\
                                                       t =
                                                       functions_form f) /\
                                                  x IN t)) /\
                                    (!x.
                                         x IN predicates_form p
                                         ==> (?t.
                                                  (?f.
                                                       f IN s /\
                                                       t =
                                                       predicates_form
                                                       f) /\
                                                  x IN t)) [736] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,735;
                                p IN s
                                ==> functions_form p SUBSET
                                    UNIONS {functions_form f | f IN s} /\
                                    predicates_form p SUBSET
                                    UNIONS {predicates_form f | f IN s} [737] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,735,736;
                                functions_form p SUBSET
                                UNIONS {functions_form f | f IN s} /\
                                predicates_form p SUBSET
                                UNIONS {predicates_form f | f IN s} [738] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN s")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,735,737;
                                functions_form p SUBSET functions s /\
                                predicates_form p SUBSET predicates s [739] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; predicates]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,735,738;
                                predicates_form p SUBSET predicates s
                                ==> functions_form p SUBSET functions s
                                ==> holds M' (canonize o v) p [740]
                                proof
                                  assume predicates_form p SUBSET
                                         predicates s [741];
                                  assume functions_form p SUBSET
                                         functions s [742];
                                  predicates_form p SUBSET predicates s
                                  ==> functions_form p SUBSET
                                      functions s
                                  ==> valuation M v
                                  ==> p IN s
                                  ==> valuation M' v
                                  ==> (!p v.
                                           valuation M v /\
                                           functions_form p SUBSET
                                           functions s /\
                                           predicates_form p SUBSET
                                           predicates s
                                           ==> holds M' (canonize o v)
                                               p =
                                               holds M v p)
                                  ==> (!t v.
                                           valuation M v /\
                                           t IN terms (functions s)
                                           ==> termval M'
                                               (canonize o v)
                                               t =
                                               canonize (termval M v t))
                                  ==> interpretation (language s) M'
                                  ==> ~(Dom M' = {})
                                  ==> (!a b.
                                           equiv a b
                                           ==> canonize a = canonize b)
                                  ==> (!a b. equiv a b ==> equiv b a)
                                  ==> (!a b c.
                                           equiv a b
                                           ==> equiv c b
                                           ==> equiv a c)
                                  ==> (!a.
                                           equiv a (canonize a) =
                                           (a IN Dom M))
                                  ==> (!a. equiv a a = (a IN Dom M))
                                  ==> {a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M =
                                      M'
                                  ==> (\a. @b. equiv a b) = canonize
                                  ==> (\a b.
                                           a IN Dom M /\
                                           b IN Dom M /\
                                           Pred M 0 [a; b]) =
                                      equiv
                                  ==> (!v p.
                                           valuation M v /\
                                           p IN
                                           {Eqaxiom_Pred pa | pa IN
                                                              SND
                                                              (language
                                                              s)}
                                           ==> holds M v p)
                                  ==> (!v p.
                                           valuation M v /\
                                           p IN
                                           {Eqaxiom_Func fa | fa IN
                                                              FST
                                                              (language
                                                              s)}
                                           ==> holds M v p)
                                  ==> (!v p.
                                           valuation M v /\
                                           p IN
                                           {!! 0
                                            (!! 1
                                            (!! 2
                                            (V 0 === V 1 -->
                                             V 2 === V 1 -->
                                             V 0 === V 2)))}
                                           ==> holds M v p)
                                  ==> (!v p.
                                           valuation M v /\
                                           p IN {!! 0 (V 0 === V 0)}
                                           ==> holds M v p)
                                  ==> (!v p.
                                           valuation M v /\ p IN s
                                           ==> holds M v p)
                                  ==> holds M' (canonize o v) p [743]
                                  proof
                                    assume predicates_form p SUBSET
                                           predicates s [744];
                                    assume functions_form p SUBSET
                                           functions s [745];
                                    assume valuation M v [746];
                                    assume p IN s [747];
                                    assume valuation M' v [748];
                                    assume !p v.
                                               valuation M v /\
                                               functions_form p SUBSET
                                               functions s /\
                                               predicates_form p SUBSET
                                               predicates s
                                               ==> holds M'
                                                   (canonize o v)
                                                   p =
                                                   holds M v p [749];
                                    assume !t v.
                                               valuation M v /\
                                               t IN terms (functions s)
                                               ==> termval M'
                                                   (canonize o v)
                                                   t =
                                                   canonize
                                                   (termval M v t) [750];
                                    assume interpretation (language s)
                                           M' [751];
                                    assume ~(Dom M' = {}) [752];
                                    assume !a b.
                                               equiv a b
                                               ==> canonize a =
                                                   canonize b [753];
                                    assume !a b.
                                               equiv a b ==> equiv b a [754];
                                    assume !a b c.
                                               equiv a b
                                               ==> equiv c b
                                               ==> equiv a c [755];
                                    assume !a.
                                               equiv a (canonize a) =
                                               (a IN Dom M) [756];
                                    assume !a. equiv a a = (a IN Dom M) [757];
                                    assume {a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M =
                                           M' [758];
                                    assume (\a. @b. equiv a b) =
                                           canonize [759];
                                    assume (\a b.
                                                a IN Dom M /\
                                                b IN Dom M /\
                                                Pred M 0 [a; b]) =
                                           equiv [760];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {Eqaxiom_Pred pa | 
                                               pa IN
                                               SND (language s)}
                                               ==> holds M v p [761];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {Eqaxiom_Func fa | 
                                               fa IN
                                               FST (language s)}
                                               ==> holds M v p [762];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {!! 0
                                                (!! 1
                                                (!! 2
                                                (V 0 === V 1 -->
                                                 V 2 === V 1 -->
                                                 V 0 === V 2)))}
                                               ==> holds M v p [763];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {!! 0 (V 0 === V 0)}
                                               ==> holds M v p [764];
                                    assume !v p.
                                               valuation M v /\ p IN s
                                               ==> holds M v p [765];
                                    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),126,125,765,764,763,762,761,760,759,758,757,756,755,754,753,752,751,750,749,748,747,746,745,744;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [satisfies])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,735,742,741,743;
                                holds M' (canonize o v) p [766] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "functions_form p SUBSET functions s /\\\n                predicates_form p SUBSET predicates s")
  STRIP_ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,735,739,740;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,735,766;
                              holds M' (canonize o v) p [767] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "valuation M (v:num->A)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,733,734;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "canonize o (v:num->A) = v")
  (fun th -> ONCE_REWRITE_TAC [GSYM th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,719,718,727,767;
                            !v p.
                                valuation M' v /\ p IN s
                                ==> holds M' v p [768] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,717;
                            M' satisfies s [769] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,768;
                            (!s' t v.
                                 valuation M' v /\
                                 s' IN terms (functions s) /\
                                 t IN terms (functions s)
                                 ==> holds M' v (s' === t) =
                                     termval M' v s' =
                                     termval M' v t) /\
                            M' satisfies s [770] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,716,769;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,611,770;
                          (!s' t v.
                               valuation M' v /\
                               s' IN terms (functions s) /\
                               t IN terms (functions s)
                               ==> holds M' v (s' === t) =
                                   termval M' v s' =
                                   termval M' v t) /\
                          M' satisfies s [771] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p v. valuation M (v:num->A) /\\\n          (functions_form p) SUBSET (functions s) /\\\n          (predicates_form p) SUBSET (predicates s)\n          ==> (holds M' ((canonize:A->A) o v) p <=> holds M v p)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,609,610;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,449,771;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!t v. valuation M (v:num->A) /\\\n                      t IN terms (functions s)\n                      ==> (termval M' (canonize o v) t =\n                           (canonize:A->A) (termval M v t))")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,447,448;
                      interpretation (language s) M' /\
                      (interpretation (language s) M'
                       ==> (!s' t v.
                                valuation M' v /\
                                s' IN terms (functions s) /\
                                t IN terms (functions s)
                                ==> holds M' v (s' === t) =
                                    termval M' v s' =
                                    termval M' v t) /\
                           M' satisfies s) [772] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,220,221;
                      interpretation (language s) M' /\
                      (!s' t v.
                           valuation M' v /\
                           s' IN terms (functions s) /\
                           t IN terms (functions s)
                           ==> holds M' v (s' === t) =
                               termval M' v s' =
                               termval M' v t) /\
                      M' satisfies s [773] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,772;
                      interpretation (language s) M' /\
                      ~(Dom M' = {}) /\
                      (!s' t v.
                           valuation M' v /\
                           s' IN terms (functions s) /\
                           t IN terms (functions s)
                           ==> holds M' v (s' === t) =
                               termval M' v s' =
                               termval M' v t) /\
                      M' satisfies s [774] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,773;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,774;
                    interpretation (language s) M' /\
                    ~(Dom M' = {}) /\
                    (!s' t v.
                         valuation M' v /\
                         s' IN terms (functions s) /\
                         t IN terms (functions s)
                         ==> holds M' v (s' === t) =
                             termval M' v s' =
                             termval M' v t) /\
                    M' satisfies s [775] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(Dom M' :A->bool = EMPTY)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,203,204;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,775;
                  interpretation (language s) M' /\
                  ~(Dom M' = {}) /\
                  (!s' t v.
                       valuation M' v /\
                       s' IN terms (functions s) /\
                       t IN terms (functions s)
                       ==> holds M' v (s' === t) =
                           termval M' v s' =
                           termval M' v t) /\
                  M' satisfies s [776] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a:A b. equiv a b ==> (canonize a :A = canonize b)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,177,182;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,776;
                interpretation (language s) M' /\
                ~(Dom M' = {}) /\
                (!s' t v.
                     valuation M' v /\
                     s' IN terms (functions s) /\
                     t IN terms (functions s)
                     ==> holds M' v (s' === t) =
                         termval M' v s' =
                         termval M' v t) /\
                M' satisfies s [777] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A b. equiv a b ==> equiv b a") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,174,175;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,777;
              interpretation (language s) M' /\
              ~(Dom M' = {}) /\
              (!s' t v.
                   valuation M' v /\
                   s' IN terms (functions s) /\
                   t IN terms (functions s)
                   ==> holds M' v (s' === t) =
                       termval M' v s' =
                       termval M' v t) /\
              M' satisfies s [778] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A b c. equiv a b ==> equiv c b ==> equiv a c")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,171,172;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,155,778;
            interpretation (language s) M' /\
            ~(Dom M' = {}) /\
            (!s' t v.
                 valuation M' v /\
                 s' IN terms (functions s) /\
                 t IN terms (functions s)
                 ==> holds M' v (s' === t) =
                     termval M' v s' =
                     termval M' v t) /\
            M' satisfies s [779] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. equiv a (canonize a :A) <=> a IN Dom(M)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,153,154;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,128,130,132,150,779;
          interpretation (language s) M' /\
          ~(Dom M' = {}) /\
          (!s' t v.
               valuation M' v /\
               s' IN terms (functions s) /\
               t IN terms (functions s)
               ==> holds M' v (s' === t) =
                   termval M' v s' =
                   termval M' v t) /\
          M' satisfies s [780] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. equiv a a <=> a IN Dom(M)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,133,149;
          interpretation (language s) M' /\
          ~(Dom M' = {}) /\
          normal (functions s) M' /\
          M' satisfies s [781] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [normal]),126,125,124,123,122,121,120,128,130,132,780;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M':(A->bool)#(num->A list->A)#(num->A list->bool)")),126,125,124,123,122,121,120,128,130,132,781;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "M' = { a:A | a IN Dom(M) /\\ (a = canonize a) },\n                   (\\f l. canonize(Fun(M) f l)),Pred(M)")),126,125,124,123,122,121,120,128,130,131;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "canonize = \\a:A. @b:A. equiv a b")),126,125,124,123,122,121,120,128,129;
    ?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
    interpretation (language s)
    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) = {}) /\
    normal (functions s)
    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies s [782] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "equiv = \\a:A b. a IN Dom(M) /\\ b IN Dom(M) /\\\n                              Pred(M) 0 [a; b]")),126,125,124,123,122,121,120,127;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),126,125,124,123,122,121,120,782;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       s /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {!! 0 (V 0 === V 0)} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {!! 0
        (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {Eqaxiom_Func fa | fa IN FST (language s)} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {Eqaxiom_Pred pa | pa IN SND (language s)})
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language s)
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           normal (functions s)
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           s) [783] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),119;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       normal (functions s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       s) =
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s)
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
       ~(Dom (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       s /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {!! 0 (V 0 === V 0)} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {!! 0
        (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {Eqaxiom_Func fa | fa IN FST (language s)} /\
       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       {Eqaxiom_Pred pa | pa IN SND (language s)}) [784] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),118,783;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Eqaxioms_DEF; SATISFIES_UNION]),784;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Compactness and Lowenheim-Skolem for normal models.                       *)
(* ------------------------------------------------------------------------- *)

let FUNCTIONS_SUBSET = Miz3_inline.prove
 (`!s t. t SUBSET s ==> functions t SUBSET functions s`,
  ("@binding:Logic/fole.ml:840:4:FUNCTIONS_SUBSET:0", {miz|!(s:form->bool) (t:form->bool).
    (t:form->bool) SUBSET (s:form->bool)
    ==> (functions:(form->bool)->num#num->bool) (t:form->bool) SUBSET
        (functions:(form->bool)->num#num->bool) (s:form->bool) [1]
proof
  !(s:form->bool) (t:form->bool).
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
                        (x:num#num) IN (t:num#num->bool))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; functions; IN_ELIM_THM; IN_UNIONS]),2;
|miz}));;

let INTERPRETATION_MODIFY_LANGUAGE = Miz3_inline.prove
 (`!s s' t.
        t SUBSET s /\
        (?M. interpretation (language s) M /\
             ~(Dom M :A->bool = EMPTY) /\
             M satisfies t)
        ==> ?M. interpretation (language s') M /\
                ~(Dom M :A->bool = EMPTY) /\
                M satisfies t`,
  ("@binding:Logic/fole.ml:844:4:INTERPRETATION_MODIFY_LANGUAGE:0", {miz|!(s:form->bool) (s':form->bool) (t:form->bool).
    (t:form->bool) SUBSET (s:form->bool) /\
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
             (s':form->bool))
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {}) /\
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
             (t:form->bool)) [1]
proof
  let s s' t be form->bool;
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
      ==> (t:form->bool) SUBSET (s:form->bool)
      ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s':form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool) [3];
    assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) [4];
    assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [5];
    assume (t:form->bool) SUBSET (s:form->bool) [6];
    !(f:num) (l:(A)list).
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list)
        ==> (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s':form->bool)
        ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s:form->bool)
             then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (l:(A)list)
             else @(a:A).
                      (a:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [7]
    proof
      let f be num;
      let l be (A)list;
      assume (ALL:(A->bool)->(A)list->bool)
             (\(x:A).
                  (x:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (l:(A)list) [8];
      assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
             (functions:(form->bool)->num#num->bool) (s':form->bool) [9];
      (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
      (functions:(form->bool)->num#num->bool) (s:form->bool)
      ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
          (f:num)
          (l:(A)list) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [10]
      proof
        assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
               (functions:(form->bool)->num#num->bool) (s:form->bool) [11];
        (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (s:form->bool) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,9,8,11;
        (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
        (f:num)
        (l:(A)list) IN
        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),6,5,4,3,9,8,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,11,13;
      ~((f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (s:form->bool))
      ==> (@(a:A).
               (a:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [14]
      proof
        assume ~((f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (s:form->bool)) [15];
        ?(a:A).
            (a:A) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),6,5,4,3,9,8,15;
        (@(a:A).
             (a:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),6,5,4,3,9,8,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,15,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,9,8,10,14;
    !(f:num) (l:(A)list).
        (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
        (functions:(form->bool)->num#num->bool) (s':form->bool) /\
        (ALL:(A->bool)->(A)list->bool)
        (\(x:A).
             (x:A) IN
             (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        (l:(A)list)
        ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s:form->bool)
             then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (l:(A)list)
             else @(a:A).
                      (a:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) IN
            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,7;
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
                          (s:form->bool)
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
                        (s:form->bool)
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
               (p:form)) [20]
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
                     (s:form->bool)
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
            (p:form) [21]
        proof
          assume (p:form) IN (t:form->bool) [22];
          assume !(x:num).
                     (v:num->A) (x:num) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [23];
          !(f:num) (zs:(A)list).
              (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
              (functions_form:form->num#num->bool) (p:form)
              ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (zs:(A)list) =
                  (if (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (functions:(form->bool)->num#num->bool)
                      (s:form->bool)
                   then (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (f:num)
                        (zs:(A)list)
                   else @(a:A).
                            (a:A) IN
                            (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [24]
          proof
            let f be num;
            let zs be (A)list;
            assume (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                   (functions_form:form->num#num->bool) (p:form) [25];
            (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool)
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) =
                (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) [26]
            proof
              assume (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                     (functions:(form->bool)->num#num->bool)
                     (s:form->bool) [27];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,23,22,25,27;
            ~((f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
              (functions:(form->bool)->num#num->bool) (s:form->bool))
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (zs:(A)list) =
                (@(a:A).
                     (a:A) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [28]
            proof
              assume ~((f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                       (functions:(form->bool)->num#num->bool)
                       (s:form->bool)) [29];
              ~(?(t:num#num->bool).
                    (?(f:form).
                         (f:form) IN (s:form->bool) /\
                         (t:num#num->bool) =
                         (functions_form:form->num#num->bool) (f:form)) /\
                    (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                    (t:num#num->bool))
              ==> (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                  (functions_form:form->num#num->bool) (p:form)
              ==> (p:form) IN (t:form->bool)
              ==> (!(x:num).
                       (v:num->A) (x:num) IN
                       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
              ==> (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                  (t:form->bool)
              ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                    {})
              ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s:form->bool))
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              ==> (!(x:form).
                       (x:form) IN (t:form->bool)
                       ==> (x:form) IN (s:form->bool))
              ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (zs:(A)list) =
                  (@(a:A).
                       (a:A) IN
                       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [30]
              proof
                assume ~(?(t:num#num->bool).
                             (?(f:form).
                                  (f:form) IN (s:form->bool) /\
                                  (t:num#num->bool) =
                                  (functions_form:form->num#num->bool)
                                  (f:form)) /\
                             (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                             (t:num#num->bool)) [31];
                assume (f:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                       (functions_form:form->num#num->bool) (p:form) [32];
                assume (p:form) IN (t:form->bool) [33];
                assume !(x:num).
                           (v:num->A) (x:num) IN
                           (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [34];
                assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                       (t:form->bool) [35];
                assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                         {}) [36];
                assume (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                       (s:form->bool))
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [37];
                assume !(x:form).
                           (x:form) IN (t:form->bool)
                           ==> (x:form) IN (s:form->bool) [38];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),38,37,36,35,34,33,32,31;
              (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
              (f:num)
              (zs:(A)list) =
              (@(a:A).
                   (a:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_UNIONS; functions; SUBSET; IN_ELIM_THM])),6,5,4,3,23,22,25,29,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,23,22,25,29,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,23,22,25,26,28;
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
           (\(g:num) (zs:(A)list).
                if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                   (functions:(form->bool)->num#num->bool)
                   (s:form->bool)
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
                        (s:form->bool)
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
                            (s:form->bool)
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
                   (zs:(A)list)) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF]),6,5,4,3,23,22,24;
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
                       (s:form->bool)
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
              (p:form) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FUNCTIONS),6,5,4,3,23,22,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,23,22,41;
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
                     (s:form->bool)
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
            (p:form) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),6,5,4,3,42;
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
                        (s:form->bool)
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
               (p:form)) [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),6,5,4,3,20;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,43;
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
                          (s:form->bool)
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
                 (p:form)) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),6,5,4,3,19;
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
                      (s:form->bool)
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
             (p:form)) [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,44;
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
                          (s:form->bool)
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
                 (p:form)) [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,4,3,45;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (!(v:num->A) (p:form).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
              (\(g:num) (zs:(A)list).
                   if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                      (functions:(form->bool)->num#num->bool)
                      (s:form->bool)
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
                          (s:form->bool)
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
                 (p:form)) [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation; Dom_DEF]),6,5,4,3,46;
    (!(v:num->A) (p:form).
         (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
         (v:num->A) /\
         (p:form) IN (t:form->bool)
         ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A)
             (p:form))
    ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
        (\(g:num) (zs:(A)list).
             if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s:form->bool)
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
        (t:form->bool) [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),6,5,4,3,47;
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}) /\
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool)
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
    (t:form->bool) [49]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies]))),6,5,4,3,48;
    (!(f:num) (l:(A)list).
         (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
         (functions:(form->bool)->num#num->bool) (s':form->bool) /\
         (ALL:(A->bool)->(A)list->bool)
         (\(x:A).
              (x:A) IN
              (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
         (l:(A)list)
         ==> (if (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (s:form->bool)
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
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
      {}) /\
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool)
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
    (t:form->bool) [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,18,49;
    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s':form->bool))
    ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
     (\(g:num) (zs:(A)list).
          if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool)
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
    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
      ((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
       (\(g:num) (zs:(A)list).
            if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
               (functions:(form->bool)->num#num->bool) (s:form->bool)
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
      {}) /\
    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)),
    (\(g:num) (zs:(A)list).
         if (g:num),(LENGTH:(A)list->num) (zs:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool)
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
    (t:form->bool) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF; interpretation; language]),6,5,4,3,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "Dom(M):A->bool,\n              (\\g zs. if (g,LENGTH zs) IN functions s then Fun(M) g zs\n                      else @a. a IN Dom(M)),\n              Pred(M)")),6,5,4,3,51;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let INTERPRETATION_RESTRICT_LANGUAGE = Miz3_inline.prove
 (`!s s' t.
        s' SUBSET s /\
        (?M. interpretation (language s) M /\
             ~(Dom M :A->bool = EMPTY) /\
             M satisfies t)
        ==> ?M. interpretation (language s') M /\
                ~(Dom M :A->bool = EMPTY) /\
                M satisfies t`,
  ("@binding:Logic/fole.ml:878:4:INTERPRETATION_RESTRICT_LANGUAGE:0", {miz|!(s:form->bool) (s':form->bool) (t:form->bool).
    (s':form->bool) SUBSET (s:form->bool) /\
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
             (s':form->bool))
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {}) /\
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
             (t:form->bool)) [1]
proof
  let s s' t be form->bool;
  (!(x:form).
       (x:form) IN (s':form->bool) ==> (x:form) IN (s:form->bool))
  ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           (!(f:num) (l:(A)list).
                (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s:form->bool) /\
                (ALL:(A->bool)->(A)list->bool)
                (\(x:A).
                     (x:A) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (l:(A)list)
                ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (f:num)
                    (l:(A)list) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool))
  ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           (!(f:num) (l:(A)list).
                (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s':form->bool) /\
                (ALL:(A->bool)->(A)list->bool)
                (\(x:A).
                     (x:A) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (l:(A)list)
                ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (f:num)
                    (l:(A)list) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool)) [2]
  proof
    assume !(x:form).
               (x:form) IN (s':form->bool)
               ==> (x:form) IN (s:form->bool) [3];
    !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        (!(f:num) (l:(A)list).
             (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) /\
             (ALL:(A->bool)->(A)list->bool)
             (\(x:A).
                  (x:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (l:(A)list)
             ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (f:num)
                 (l:(A)list) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
        (t:form->bool)
        ==> (!(f:num) (l:(A)list).
                 (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool)
                 (s':form->bool) /\
                 (ALL:(A->bool)->(A)list->bool)
                 (\(x:A).
                      (x:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (l:(A)list)
                 ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (f:num)
                     (l:(A)list) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (t:form->bool) [4]
    proof
      let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
      (t:form->bool)
      ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {})
      ==> (!(f:num) (l:(A)list).
               (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
               (functions:(form->bool)->num#num->bool) (s:form->bool) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (x:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (l:(A)list)
               ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (f:num)
                   (l:(A)list) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
      ==> (!(f:num) (l:(A)list).
               (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
               (functions:(form->bool)->num#num->bool) (s':form->bool) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (x:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (l:(A)list)
               ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (f:num)
                   (l:(A)list) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          (t:form->bool) [5]
      proof
        assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool) [6];
        assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) [7];
        assume !(f:num) (l:(A)list).
                   (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                   (functions:(form->bool)->num#num->bool)
                   (s:form->bool) /\
                   (ALL:(A->bool)->(A)list->bool)
                   (\(x:A).
                        (x:A) IN
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (l:(A)list)
                   ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                       (f:num)
                       (l:(A)list) IN
                       (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [8];
        !(f:num) (l:(A)list).
            (ALL:(A->bool)->(A)list->bool)
            (\(x:A).
                 (x:A) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (l:(A)list)
            ==> (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s':form->bool)
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (l:(A)list) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [9]
        proof
          let f be num;
          let l be (A)list;
          assume (ALL:(A->bool)->(A)list->bool)
                 (\(x:A).
                      (x:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (l:(A)list) [10];
          assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool)
                 (s':form->bool) [11];
          (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FUNCTIONS_SUBSET; SUBSET]),3,8,7,6,11,10;
          (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (ALL:(A->bool)->(A)list->bool)
          (\(x:A).
               (x:A) IN
               (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
          (l:(A)list) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,6,11,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,8,7,6,11,10,13;
        !(f:num) (l:(A)list).
            (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s':form->bool) /\
            (ALL:(A->bool)->(A)list->bool)
            (\(x:A).
                 (x:A) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (l:(A)list)
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (l:(A)list) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),3,8,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,6,14;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),3,4;
  (!(x:form).
       (x:form) IN (s':form->bool) ==> (x:form) IN (s:form->bool)) /\
  (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       (!(f:num) (l:(A)list).
            (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool) /\
            (ALL:(A->bool)->(A)list->bool)
            (\(x:A).
                 (x:A) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (l:(A)list)
            ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                (f:num)
                (l:(A)list) IN
                (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
       ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
         {}) /\
       (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
       (t:form->bool))
  ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           (!(f:num) (l:(A)list).
                (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                (functions:(form->bool)->num#num->bool) (s':form->bool) /\
                (ALL:(A->bool)->(A)list->bool)
                (\(x:A).
                     (x:A) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                (l:(A)list)
                ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (f:num)
                    (l:(A)list) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
           ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
             {}) /\
           (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
           (t:form->bool)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; language; interpretation]),15;
|miz}));;

let FUNCTIONS_INSERT = Miz3_inline.prove
 (`functions(p INSERT s) = functions_form p UNION functions s`,
  ("@binding:Logic/fole.ml:896:4:FUNCTIONS_INSERT:0", {miz|parameter p be form;
parameter s be form->bool;
(functions:(form->bool)->num#num->bool)
((p:form) INSERT (s:form->bool)) =
(functions_form:form->num#num->bool) (p:form) UNION
(functions:(form->bool)->num#num->bool) (s:form->bool) [1]
proof
  !(x:num#num).
      (?(t:num#num->bool).
           (?(f:form).
                ((f:form) = (p:form) \/ (f:form) IN (s:form->bool)) /\
                (!(x:num#num).
                     ((x:num#num) IN (t:num#num->bool)) =
                     ((x:num#num) IN
                      (functions_form:form->num#num->bool) (f:form)))) /\
           (x:num#num) IN (t:num#num->bool)) =
      ((x:num#num) IN (functions_form:form->num#num->bool) (p:form) \/
       (?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (!(x:num#num).
                      ((x:num#num) IN (t:num#num->bool)) =
                      ((x:num#num) IN
                       (functions_form:form->num#num->bool) (f:form)))) /\
            (x:num#num) IN (t:num#num->bool))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [EXTENSION; functions; IN_UNION; IN_INSERT; IN_UNIONS; IN_ELIM_THM]),2;
|miz}));;

let FUNCTIONS_UNION = Miz3_inline.prove
 (`functions (s UNION t) = functions s UNION functions t`,
  ("@binding:Logic/fole.ml:902:4:FUNCTIONS_UNION:0", {miz|parameter s t be form->bool;
(functions:(form->bool)->num#num->bool)
((s:form->bool) UNION (t:form->bool)) =
(functions:(form->bool)->num#num->bool) (s:form->bool) UNION
(functions:(form->bool)->num#num->bool) (t:form->bool) [1]
proof
  !(x:num#num).
      (?(t':num#num->bool).
           (?(f:form).
                ((f:form) IN (s:form->bool) \/
                 (f:form) IN (t:form->bool)) /\
                (!(x:num#num).
                     ((x:num#num) IN (t':num#num->bool)) =
                     ((x:num#num) IN
                      (functions_form:form->num#num->bool) (f:form)))) /\
           (x:num#num) IN (t':num#num->bool)) =
      ((?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (!(x:num#num).
                      ((x:num#num) IN (t:num#num->bool)) =
                      ((x:num#num) IN
                       (functions_form:form->num#num->bool) (f:form)))) /\
            (x:num#num) IN (t:num#num->bool)) \/
       (?(t':num#num->bool).
            (?(f:form).
                 (f:form) IN (t:form->bool) /\
                 (!(x:num#num).
                      ((x:num#num) IN (t':num#num->bool)) =
                      ((x:num#num) IN
                       (functions_form:form->num#num->bool) (f:form)))) /\
            (x:num#num) IN (t':num#num->bool))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; functions; IN_UNION; IN_UNIONS; IN_ELIM_THM]),2;
|miz}));;

let PREDICATES_UNION = Miz3_inline.prove
 (`predicates (s UNION t) = predicates s UNION predicates t`,
  ("@binding:Logic/fole.ml:907:4:PREDICATES_UNION:0", {miz|parameter s t be form->bool;
(predicates:(form->bool)->num#num->bool)
((s:form->bool) UNION (t:form->bool)) =
(predicates:(form->bool)->num#num->bool) (s:form->bool) UNION
(predicates:(form->bool)->num#num->bool) (t:form->bool) [1]
proof
  !(x:num#num).
      (?(t':num#num->bool).
           (?(f:form).
                ((f:form) IN (s:form->bool) \/
                 (f:form) IN (t:form->bool)) /\
                (!(x:num#num).
                     ((x:num#num) IN (t':num#num->bool)) =
                     ((x:num#num) IN
                      (predicates_form:form->num#num->bool) (f:form)))) /\
           (x:num#num) IN (t':num#num->bool)) =
      ((?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (!(x:num#num).
                      ((x:num#num) IN (t:num#num->bool)) =
                      ((x:num#num) IN
                       (predicates_form:form->num#num->bool) (f:form)))) /\
            (x:num#num) IN (t:num#num->bool)) \/
       (?(t':num#num->bool).
            (?(f:form).
                 (f:form) IN (t:form->bool) /\
                 (!(x:num#num).
                      ((x:num#num) IN (t':num#num->bool)) =
                      ((x:num#num) IN
                       (predicates_form:form->num#num->bool) (f:form)))) /\
            (x:num#num) IN (t':num#num->bool))) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; predicates; IN_UNION; IN_UNIONS; IN_ELIM_THM]),2;
|miz}));;

let FUNCTIONS_FORM_UCLOSE = Miz3_inline.prove
 (`functions_form(uclose p) = functions_form p`,
  ("@binding:Logic/fole.ml:912:4:FUNCTIONS_FORM_UCLOSE:0", {miz|parameter p be form;
(functions_form:form->num#num->bool) ((uclose:form->form) (p:form)) =
(functions_form:form->num#num->bool) (p:form) [1]
proof
  (functions_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   []
  (p:form)) =
  (functions_form:form->num#num->bool) (p:form) [2]
    by ASM_REWRITE_TAC [ITLIST; functions_form];
  !(h:num) (t:(num)list).
      (functions_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (t:(num)list)
      (p:form)) =
      (functions_form:form->num#num->bool) (p:form)
      ==> (functions_form:form->num#num->bool)
          ((ITLIST:(num->form->form)->(num)list->form->form)
           (!! :num->form->form)
           ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))
          (p:form)) =
          (functions_form:form->num#num->bool) (p:form) [3]
  proof
    let h be num;
    let t be (num)list;
    assume (functions_form:form->num#num->bool)
           ((ITLIST:(num->form->form)->(num)list->form->form)
            (!! :num->form->form)
            (t:(num)list)
           (p:form)) =
           (functions_form:form->num#num->bool) (p:form) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ITLIST; functions_form]),4;
  !(l:(num)list).
      (functions_form:form->num#num->bool)
      ((ITLIST:(num->form->form)->(num)list->form->form)
       (!! :num->form->form)
       (l:(num)list)
      (p:form)) =
      (functions_form:form->num#num->bool) (p:form) [5]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  (functions_form:form->num#num->bool)
  ((ITLIST:(num->form->form)->(num)list->form->form)
   (!! :num->form->form)
   ((list_of_set:(num->bool)->(num)list)
   ((FV:form->num->bool) (p:form)))
  (p:form)) =
  (functions_form:form->num#num->bool) (p:form) [6]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "list_of_set(FV p)"), (parse_term "l:num list"))),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [uclose]),6;
|miz}));;

let FUNCTIONS_TERM_FNV1 = Miz3_inline.prove
 (`functions_term (Fn p (MAP FST (Varpairs n))) = {(p,n)}`,
  ("@binding:Logic/fole.ml:918:4:FUNCTIONS_TERM_FNV1:0", {miz|parameter p n be num;
(functions_term:term->num#num->bool)
((Fn:num->(term)list->term) (p:num)
((MAP:(term#term->term)->(term#term)list->(term)list)
 (FST:term#term->term)
((Varpairs:num->(term#term)list) (n:num)))) =
{((p:num),(n:num))} [1]
proof
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (FST:term#term->term)
  ((Varpairs:num->(term#term)list) 0))) =
  {} [2] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {}
      ==> (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (FST:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))) =
          {} [3]
  proof
    let n be num;
    assume (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (FST:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)))) =
           {} [4];
    {} UNION
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (FST:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION]),4,5;
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {} [6] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (FST:term#term->term)
  ((Varpairs:num->(term#term)list) (n:num)))) =
  {} [7]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),6;
  ((p:num),(n:num)) INSERT
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (FST:term#term->term)
  ((Varpairs:num->(term#term)list) (n:num)))) =
  {((p:num),(n:num))} [8] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; LENGTH_MAP; LENGTH_VARPAIRS]),8;
|miz}));;

let FUNCTIONS_FORM_FNV1 = Miz3_inline.prove
 (`!n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = EMPTY`,
  ("@binding:Logic/fole.ml:926:4:FUNCTIONS_FORM_FNV1:0", {miz|!(n:num).
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (FST:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [1]
proof
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (FST:term#term->term)
  ((Varpairs:num->(term#term)list) 0))) =
  {} [2] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {}
      ==> (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (FST:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))) =
          {} [3]
  proof
    let n be num;
    assume (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (FST:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)))) =
           {} [4];
    {} UNION
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (FST:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FUNCTIONS_FORM_FNV2 = Miz3_inline.prove
 (`!n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = EMPTY`,
  ("@binding:Logic/fole.ml:932:4:FUNCTIONS_FORM_FNV2:0", {miz|!(n:num).
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (SND:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [1]
proof
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (SND:term#term->term)
  ((Varpairs:num->(term#term)list) 0))) =
  {} [2] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {}
      ==> (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (SND:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))) =
          {} [3]
  proof
    let n be num;
    assume (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (SND:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)))) =
           {} [4];
    {} UNION
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (SND:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FUNCTIONS_TERM_FNV2 = Miz3_inline.prove
 (`functions_term (Fn p (MAP SND (Varpairs n))) = {(p,n)}`,
  ("@binding:Logic/fole.ml:938:4:FUNCTIONS_TERM_FNV2:0", {miz|parameter p n be num;
(functions_term:term->num#num->bool)
((Fn:num->(term)list->term) (p:num)
((MAP:(term#term->term)->(term#term)list->(term)list)
 (SND:term#term->term)
((Varpairs:num->(term#term)list) (n:num)))) =
{((p:num),(n:num))} [1]
proof
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (SND:term#term->term)
  ((Varpairs:num->(term#term)list) 0))) =
  {} [2] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {}
      ==> (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (SND:term#term->term)
          ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))) =
          {} [3]
  proof
    let n be num;
    assume (LIST_UNION:(num#num->bool)list->num#num->bool)
           ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
            (functions_term:term->num#num->bool)
           ((MAP:(term#term->term)->(term#term)list->(term)list)
            (SND:term#term->term)
           ((Varpairs:num->(term#term)list) (n:num)))) =
           {} [4];
    {} UNION
    (LIST_UNION:(num#num->bool)list->num#num->bool)
    ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
     (functions_term:term->num#num->bool)
    ((MAP:(term#term->term)->(term#term)list->(term)list)
     (SND:term#term->term)
    ((Varpairs:num->(term#term)list) (n:num)))) =
    {} [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [UNION_EMPTY]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION]),4,5;
  !(n:num).
      (LIST_UNION:(num#num->bool)list->num#num->bool)
      ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
       (functions_term:term->num#num->bool)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (n:num)))) =
      {} [6] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (SND:term#term->term)
  ((Varpairs:num->(term#term)list) (n:num)))) =
  {} [7]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),6;
  ((p:num),(n:num)) INSERT
  (LIST_UNION:(num#num->bool)list->num#num->bool)
  ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
   (functions_term:term->num#num->bool)
  ((MAP:(term#term->term)->(term#term)list->(term)list)
   (SND:term#term->term)
  ((Varpairs:num->(term#term)list) (n:num)))) =
  {((p:num),(n:num))} [8] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; LENGTH_MAP; LENGTH_VARPAIRS]),8;
|miz}));;

let FUNCTIONS_EQCONJ = Miz3_inline.prove
 (`!n. functions_form(ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t])
                                       (Varpairs n)) True) = EMPTY`,
  ("@binding:Logic/fole.ml:946:4:FUNCTIONS_EQCONJ:0", {miz|!(n:num).
    (functions_form:form->num#num->bool)
    ((ITLIST:(form->form->form)->(form)list->form->form)
     ((&&):form->form->form)
     ((MAP:(term#term->form)->(term#term)list->(form)list)
      (\((s:term),(t:term)).
           (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
     ((Varpairs:num->(term#term)list) (n:num)))
    (True:form)) =
    {} [1]
proof
  (functions_form:form->num#num->bool)
  ((ITLIST:(form->form->form)->(form)list->form->form)
   ((&&):form->form->form)
   ((MAP:(term#term->form)->(term#term)list->(form)list)
    (\((s:term),(t:term)).
         (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
   ((Varpairs:num->(term#term)list) 0))
  (True:form)) =
  {} [2] by REWRITE_TAC
  [Varpairs_DEF;
  ITLIST;
  MAP;
  True_DEF;
  Not_DEF;
  functions_form;
  UNION_EMPTY;
  PAIR_LEMMA;
  And_DEF;
  Or_DEF];
  !(n:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)).
             (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
       ((Varpairs:num->(term#term)list) (n:num)))
      (True:form)) =
      {}
      ==> (functions_form:form->num#num->bool)
          ((ITLIST:(form->form->form)->(form)list->form->form)
           ((&&):form->form->form)
           ((MAP:(term#term->form)->(term#term)list->(form)list)
            (\((s:term),(t:term)).
                 (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
           ((Varpairs:num->(term#term)list) ((SUC:num->num) (n:num))))
          (True:form)) =
          {} [3]
  proof
    let n be num;
    assume (functions_form:form->num#num->bool)
           ((ITLIST:(form->form->form)->(form)list->form->form)
            ((&&):form->form->form)
            ((MAP:(term#term->form)->(term#term)list->(form)list)
             (\((s:term),(t:term)).
                  (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
            ((Varpairs:num->(term#term)list) (n:num)))
           (True:form)) =
           {} [4];
    (functions_form:form->num#num->bool)
    ((ITLIST:(form->form->form)->(form)list->form->form)
     ((&&):form->form->form)
     ((MAP:(term#term->form)->(term#term)list->(form)list)
      (\((s:term),(t:term)).
           (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
     ((Varpairs:num->(term#term)list) (n:num)))
    ((False:form) --> (False:form))) =
    {}
    ==> ((LIST_UNION:(num#num->bool)list->num#num->bool)
         [(functions_term:term->num#num->bool)
          ((V:num->term) (2 * (n:num)));
          (functions_term:term->num#num->bool)
          ((V:num->term) (2 * (n:num) + 1))] UNION
         (functions_form:form->num#num->bool)
         ((ITLIST:(form->form->form)->(form)list->form->form)
          ((&&):form->form->form)
          ((MAP:(term#term->form)->(term#term)list->(form)list)
           (\((s:term),(t:term)).
                (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
          ((Varpairs:num->(term#term)list) (n:num)))
         ((False:form) --> (False:form)))) UNION
        (functions_form:form->num#num->bool)
        ((ITLIST:(form->form->form)->(form)list->form->form)
         ((&&):form->form->form)
         ((MAP:(term#term->form)->(term#term)list->(form)list)
          (\((s:term),(t:term)).
               (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
         ((Varpairs:num->(term#term)list) (n:num)))
        ((False:form) --> (False:form))) =
        {} [5]
    proof
      assume (functions_form:form->num#num->bool)
             ((ITLIST:(form->form->form)->(form)list->form->form)
              ((&&):form->form->form)
              ((MAP:(term#term->form)->(term#term)list->(form)list)
               (\((s:term),(t:term)).
                    (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
              ((Varpairs:num->(term#term)list) (n:num)))
             ((False:form) --> (False:form))) =
             {} [6];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LIST_UNION; functions_term; UNION_EMPTY]),6;
    ((LIST_UNION:(num#num->bool)list->num#num->bool)
     [(functions_term:term->num#num->bool)
      ((V:num->term) (2 * (n:num)));
      (functions_term:term->num#num->bool)
      ((V:num->term) (2 * (n:num) + 1))] UNION
     (functions_form:form->num#num->bool)
     ((ITLIST:(form->form->form)->(form)list->form->form)
      ((&&):form->form->form)
      ((MAP:(term#term->form)->(term#term)list->(form)list)
       (\((s:term),(t:term)).
            (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
      ((Varpairs:num->(term#term)list) (n:num)))
     ((False:form) --> (False:form)))) UNION
    (functions_form:form->num#num->bool)
    ((ITLIST:(form->form->form)->(form)list->form->form)
     ((&&):form->form->form)
     ((MAP:(term#term->form)->(term#term)list->(form)list)
      (\((s:term),(t:term)).
           (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
     ((Varpairs:num->(term#term)list) (n:num)))
    ((False:form) --> (False:form))) =
    {} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [True_DEF; Not_DEF])),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [Varpairs_DEF;
  ITLIST;
  MAP;
  True_DEF;
  Not_DEF;
  functions_form;
  UNION_EMPTY;
  PAIR_LEMMA;
  And_DEF;
  Or_DEF]),4,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FUNCTIONS_EQAXIOM_FUNC = Miz3_inline.prove
 (`!fa. functions_form (Eqaxiom_Func fa) = {fa}`,
  ("@binding:Logic/fole.ml:955:4:FUNCTIONS_EQAXIOM_FUNC:0", {miz|!(fa:num#num).
    (functions_form:form->num#num->bool)
    ((Eqaxiom_Func:num#num->form) (fa:num#num)) =
    {(fa:num#num)} [1]
proof
  !(p1:num) (p2:num).
      {} UNION
      {((p1:num),(p2:num))} UNION
      {((p1:num),(p2:num))} UNION
      {} =
      {((p1:num),(p2:num))} [2]
    by REWRITE_TAC [UNION_EMPTY; UNION_IDEMPOT];
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)).
             (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
       ((Varpairs:num->(term#term)list) (p2:num)))
      (True:form)) UNION
      {((p1:num),(p2:num))} UNION
      {((p1:num),(p2:num))} UNION
      {} =
      {((p1:num),(p2:num))} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_EQCONJ]),2;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)).
             (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
       ((Varpairs:num->(term#term)list) (p2:num)))
      (True:form)) UNION
      (functions_term:term->num#num->bool)
      ((Fn:num->(term)list->term) (p1:num)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (FST:term#term->term)
      ((Varpairs:num->(term#term)list) (p2:num)))) UNION
      (functions_term:term->num#num->bool)
      ((Fn:num->(term)list->term) (p1:num)
      ((MAP:(term#term->term)->(term#term)list->(term)list)
       (SND:term#term->term)
      ((Varpairs:num->(term#term)list) (p2:num)))) UNION
      {} =
      {((p1:num),(p2:num))} [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_TERM_FNV1; FUNCTIONS_TERM_FNV2]),3;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)). (s:term) === (t:term))
       ((Varpairs:num->(term#term)list) (p2:num)))
       (True:form) -->
       (Fn:num->(term)list->term) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (FST:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num))) ===
       (Fn:num->(term)list->term) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (SND:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num)))) =
      {((p1:num),(p2:num))} [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; Equal_DEF; MAP; LIST_UNION]),4;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((uclose:form->form)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)). (s:term) === (t:term))
       ((Varpairs:num->(term#term)list) (p2:num)))
       (True:form) -->
       (Fn:num->(term)list->term) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (FST:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num))) ===
       (Fn:num->(term)list->term) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (SND:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num))))) =
      {((p1:num),(p2:num))} [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_FORM_UCLOSE]),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; Eqaxiom_Func]),6;
|miz}));;

let FUNCTIONS_EQAXIOM_PRED = Miz3_inline.prove
 (`!pa. functions_form (Eqaxiom_Pred pa) = EMPTY`,
  ("@binding:Logic/fole.ml:964:4:FUNCTIONS_EQAXIOM_PRED:0", {miz|!(pa:num#num).
    (functions_form:form->num#num->bool)
    ((Eqaxiom_Pred:num#num->form) (pa:num#num)) =
    {} [1]
proof
  ((((=) :(num#num->bool)->(num#num->bool)->bool)
    ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
      (EMPTY :num#num->bool))
     ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
       ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
         ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
           ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
             ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
               (EMPTY :num#num->bool)) (EMPTY :num#num->bool)))
            (EMPTY :num#num->bool)))
          ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
            ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
              (EMPTY :num#num->bool)) (EMPTY :num#num->bool)))
           (EMPTY :num#num->bool))))
        ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
          ((((UNION) :(num#num->bool)->(num#num->bool)->num#num->bool)
            (EMPTY :num#num->bool)) (EMPTY :num#num->bool)))
         (EMPTY :num#num->bool)))) (EMPTY :num#num->bool))))
   (EMPTY :num#num->bool)) [2]
    by REWRITE_TAC [UNION_EMPTY; UNION_IDEMPOT];
  !(p2:num).
      {} UNION
      (((((LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (FST:term#term->term)
          ((Varpairs:num->(term#term)list) (p2:num)))) UNION
          (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          ((MAP:(term#term->term)->(term#term)list->(term)list)
           (SND:term#term->term)
          ((Varpairs:num->(term#term)list) (p2:num))))) UNION
         {}) UNION
        ((LIST_UNION:(num#num->bool)list->num#num->bool)
         ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
          (functions_term:term->num#num->bool)
         ((MAP:(term#term->term)->(term#term)list->(term)list)
          (SND:term#term->term)
         ((Varpairs:num->(term#term)list) (p2:num)))) UNION
         (LIST_UNION:(num#num->bool)list->num#num->bool)
         ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
          (functions_term:term->num#num->bool)
         ((MAP:(term#term->term)->(term#term)list->(term)list)
          (FST:term#term->term)
         ((Varpairs:num->(term#term)list) (p2:num))))) UNION
        {}) UNION
       ((LIST_UNION:(num#num->bool)list->num#num->bool)
        ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
         (functions_term:term->num#num->bool)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (SND:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num)))) UNION
        (LIST_UNION:(num#num->bool)list->num#num->bool)
        ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
         (functions_term:term->num#num->bool)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (FST:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num))))) UNION
       {}) UNION
      {} =
      {} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_FORM_FNV1; FUNCTIONS_FORM_FNV2]),2;
  !(p1:num) (p2:num).
      {} UNION
      (functions_form:form->num#num->bool)
      ((Atom:num->(term)list->form) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (FST:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num))) <->
       (Atom:num->(term)list->form) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (SND:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num)))) =
      {} [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; Iff_DEF; And_DEF; Not_DEF; Or_DEF]),3;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)).
             (Atom:num->(term)list->form) 0 [(s:term); (t:term)])
       ((Varpairs:num->(term#term)list) (p2:num)))
      (True:form)) UNION
      (functions_form:form->num#num->bool)
      ((Atom:num->(term)list->form) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (FST:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num))) <->
       (Atom:num->(term)list->form) (p1:num)
       ((MAP:(term#term->term)->(term#term)list->(term)list)
        (SND:term#term->term)
       ((Varpairs:num->(term#term)list) (p2:num)))) =
      {} [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_EQCONJ]),4;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)). (s:term) === (t:term))
       ((Varpairs:num->(term#term)list) (p2:num)))
       (True:form) -->
       ((Atom:num->(term)list->form) (p1:num)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (FST:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num))) <->
        (Atom:num->(term)list->form) (p1:num)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (SND:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num))))) =
      {} [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; Equal_DEF; MAP; LIST_UNION]),5;
  !(p1:num) (p2:num).
      (functions_form:form->num#num->bool)
      ((uclose:form->form)
      ((ITLIST:(form->form->form)->(form)list->form->form)
       ((&&):form->form->form)
       ((MAP:(term#term->form)->(term#term)list->(form)list)
        (\((s:term),(t:term)). (s:term) === (t:term))
       ((Varpairs:num->(term#term)list) (p2:num)))
       (True:form) -->
       ((Atom:num->(term)list->form) (p1:num)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (FST:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num))) <->
        (Atom:num->(term)list->form) (p1:num)
        ((MAP:(term#term->term)->(term#term)list->(term)list)
         (SND:term#term->term)
        ((Varpairs:num->(term#term)list) (p2:num)))))) =
      {} [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_FORM_UCLOSE]),6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM; Eqaxiom_Pred]),7;
|miz}));;

let FUNCTIONS_EQAXIOM = Miz3_inline.prove
 (`functions (Eqaxioms (language s)) = functions s`,
  ("@binding:Logic/fole.ml:975:4:FUNCTIONS_EQAXIOM:0", {miz|parameter s be form->bool;
(functions:(form->bool)->num#num->bool)
((Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(s:form->bool))) =
(functions:(form->bool)->num#num->bool) (s:form->bool) [1]
proof
  !(x:num#num).
      ((x:num#num) IN
       (UNIONS:((num#num->bool)->bool)->num#num->bool)
       {(functions_form:form->num#num->bool) (f:form) | (f:form) =
                                                        (!! :num->form->form)
                                                        0
                                                        ((V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         0) \/
                                                        (f:form) =
                                                        (!! :num->form->form)
                                                        0
                                                        ((!! :num->form->form)
                                                         1
                                                        ((!! :num->form->form)
                                                         2
                                                        ((V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         1 -->
                                                         (V:num->term)
                                                         2 ===
                                                         (V:num->term)
                                                         1 -->
                                                         (V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         2))) \/
                                                        (f:form) IN
                                                        {(Eqaxiom_Func:num#num->form)
                                                         (fa:num#num) | 
                                                        (fa:num#num) IN
                                                        (functions:(form->bool)->num#num->bool)
                                                        (s:form->bool)} \/
                                                        (f:form) IN
                                                        {(Eqaxiom_Pred:num#num->form)
                                                         (pa:num#num) | 
                                                        (pa:num#num) IN
                                                        (predicates:(form->bool)->num#num->bool)
                                                        (s:form->bool)}}) =
      ((x:num#num) IN
       (UNIONS:((num#num->bool)->bool)->num#num->bool)
       {(functions_form:form->num#num->bool) (f:form) | (f:form) IN
                                                        (s:form->bool)}) [2]
  proof
    let x be num#num;
    (?(fa:num#num).
     (?(t:num#num->bool).
          (?(f:form).
               (f:form) IN (s:form->bool) /\
               (t:num#num->bool) =
               (functions_form:form->num#num->bool) (f:form)) /\
          (fa:num#num) IN (t:num#num->bool)) /\
     (x:num#num) = (fa:num#num)) =
    (?(f:form).
     (f:form) IN (s:form->bool) /\
     (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [3]
      by MESON_TAC [];
    (?(fa:num#num).
         (fa:num#num) IN
         (functions:(form->bool)->num#num->bool) (s:form->bool) /\
         (x:num#num) = (fa:num#num)) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM]),3;
    ((?(fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN {(fa:num#num)}) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN {})) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),4;
    ((?(fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Func:num#num->form) (fa:num#num))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Pred:num#num->form) (fa:num#num)))) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_EQAXIOM_FUNC; FUNCTIONS_EQAXIOM_PRED]),5;
    ((x:num#num) IN
     (functions_term:term->num#num->bool) ((V:num->term) 0) UNION
     (functions_term:term->num#num->bool) ((V:num->term) 0) UNION
     {} \/
     (x:num#num) IN
     ((functions_term:term->num#num->bool) ((V:num->term) 0) UNION
      (functions_term:term->num#num->bool) ((V:num->term) 1) UNION
      {}) UNION
     ((functions_term:term->num#num->bool) ((V:num->term) 2) UNION
      (functions_term:term->num#num->bool) ((V:num->term) 1) UNION
      {}) UNION
     (functions_term:term->num#num->bool) ((V:num->term) 0) UNION
     (functions_term:term->num#num->bool) ((V:num->term) 2) UNION
     {} \/
     (?(fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Func:num#num->form) (fa:num#num))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Pred:num#num->form) (fa:num#num)))) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; IN_UNION; NOT_IN_EMPTY]),6;
    ((x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)) \/
     (x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0
     ((!! :num->form->form) 1
     ((!! :num->form->form) 2
     ((V:num->term) 0 === (V:num->term) 1 -->
      (V:num->term) 2 === (V:num->term) 1 -->
      (V:num->term) 0 === (V:num->term) 2)))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Func:num#num->form) (fa:num#num))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (x:num#num) IN
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Pred:num#num->form) (fa:num#num)))) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (x:num#num) IN (functions_form:form->num#num->bool) (f:form)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; Equal_DEF; LIST_UNION; MAP]),7;
    ((x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)) \/
     (x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0
     ((!! :num->form->form) 1
     ((!! :num->form->form) 2
     ((V:num->term) 0 === (V:num->term) 1 -->
      (V:num->term) 2 === (V:num->term) 1 -->
      (V:num->term) 0 === (V:num->term) 2)))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (?(t:num#num->bool).
               (t:num#num->bool) =
               (functions_form:form->num#num->bool)
               ((Eqaxiom_Func:num#num->form) (fa:num#num)) /\
               (x:num#num) IN (t:num#num->bool))) \/
     (?(fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (?(t:num#num->bool).
               (t:num#num->bool) =
               (functions_form:form->num#num->bool)
               ((Eqaxiom_Pred:num#num->form) (fa:num#num)) /\
               (x:num#num) IN (t:num#num->bool)))) =
    (?(f:form).
         (f:form) IN (s:form->bool) /\
         (?(t:num#num->bool).
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form) /\
              (x:num#num) IN (t:num#num->bool))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM2]),8;
    ((x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)) \/
     (x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0
     ((!! :num->form->form) 1
     ((!! :num->form->form) 2
     ((V:num->term) 0 === (V:num->term) 1 -->
      (V:num->term) 2 === (V:num->term) 1 -->
      (V:num->term) 0 === (V:num->term) 2)))) \/
     (?(fa:num#num) (t:num#num->bool).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Func:num#num->form) (fa:num#num)) /\
          (x:num#num) IN (t:num#num->bool)) \/
     (?(fa:num#num) (t:num#num->bool).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Pred:num#num->form) (fa:num#num)) /\
          (x:num#num) IN (t:num#num->bool))) =
    (?(f:form) (t:num#num->bool).
         (f:form) IN (s:form->bool) /\
         (t:num#num->bool) =
         (functions_form:form->num#num->bool) (f:form) /\
         (x:num#num) IN (t:num#num->bool)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM]),9;
    ((x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)) \/
     (x:num#num) IN
     (functions_form:form->num#num->bool)
     ((!! :num->form->form) 0
     ((!! :num->form->form) 1
     ((!! :num->form->form) 2
     ((V:num->term) 0 === (V:num->term) 1 -->
      (V:num->term) 2 === (V:num->term) 1 -->
      (V:num->term) 0 === (V:num->term) 2)))) \/
     (?(t:num#num->bool) (fa:num#num).
          (fa:num#num) IN
          (functions:(form->bool)->num#num->bool) (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Func:num#num->form) (fa:num#num)) /\
          (x:num#num) IN (t:num#num->bool)) \/
     (?(t:num#num->bool) (fa:num#num).
          (fa:num#num) IN
          (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool)
          ((Eqaxiom_Pred:num#num->form) (fa:num#num)) /\
          (x:num#num) IN (t:num#num->bool))) =
    (?(t:num#num->bool) (f:form).
         (f:form) IN (s:form->bool) /\
         (t:num#num->bool) =
         (functions_form:form->num#num->bool) (f:form) /\
         (x:num#num) IN (t:num#num->bool)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),10;
    (?(t:num#num->bool) (fa:num#num) (f:form).
         ((f:form) =
          (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool) \/
         ((f:form) =
          (!! :num->form->form) 0
          ((!! :num->form->form) 1
          ((!! :num->form->form) 2
          ((V:num->term) 0 === (V:num->term) 1 -->
           (V:num->term) 2 === (V:num->term) 1 -->
           (V:num->term) 0 === (V:num->term) 2))) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool) \/
         (((f:form) = (Eqaxiom_Func:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (functions:(form->bool)->num#num->bool) (s:form->bool)) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool) \/
         (((f:form) = (Eqaxiom_Pred:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (predicates:(form->bool)->num#num->bool) (s:form->bool)) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool) (f:form).
         ((f:form) IN (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_OR_THM; GSYM CONJ_ASSOC; UNWIND_THM2]),11;
    (?(t:num#num->bool) (fa:num#num) (f:form).
         (((f:form) =
           (!! :num->form->form) 0
           ((V:num->term) 0 === (V:num->term) 0) \/
           (f:form) =
           (!! :num->form->form) 0
           ((!! :num->form->form) 1
           ((!! :num->form->form) 2
           ((V:num->term) 0 === (V:num->term) 1 -->
            (V:num->term) 2 === (V:num->term) 1 -->
            (V:num->term) 0 === (V:num->term) 2))) \/
           (f:form) = (Eqaxiom_Func:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (functions:(form->bool)->num#num->bool) (s:form->bool) \/
           (f:form) = (Eqaxiom_Pred:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (predicates:(form->bool)->num#num->bool) (s:form->bool)) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool) (f:form).
         ((f:form) IN (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(a \\/ b) /\\ c <=> a /\\ c \\/ b /\\ c")]),12;
    (?(t:num#num->bool) (f:form) (fa:num#num).
         (((f:form) =
           (!! :num->form->form) 0
           ((V:num->term) 0 === (V:num->term) 0) \/
           (f:form) =
           (!! :num->form->form) 0
           ((!! :num->form->form) 1
           ((!! :num->form->form) 2
           ((V:num->term) 0 === (V:num->term) 1 -->
            (V:num->term) 2 === (V:num->term) 1 -->
            (V:num->term) 0 === (V:num->term) 2))) \/
           (f:form) = (Eqaxiom_Func:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (functions:(form->bool)->num#num->bool) (s:form->bool) \/
           (f:form) = (Eqaxiom_Pred:num#num->form) (fa:num#num) /\
           (fa:num#num) IN
           (predicates:(form->bool)->num#num->bool) (s:form->bool)) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool) (f:form).
         ((f:form) IN (s:form->bool) /\
          (t:num#num->bool) =
          (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_EXISTS_THM]),13;
    (?(t:num#num->bool).
         (?(f:form).
              (?(fa:num#num).
                   (f:form) =
                   (!! :num->form->form) 0
                   ((V:num->term) 0 === (V:num->term) 0) \/
                   (f:form) =
                   (!! :num->form->form) 0
                   ((!! :num->form->form) 1
                   ((!! :num->form->form) 2
                   ((V:num->term) 0 === (V:num->term) 1 -->
                    (V:num->term) 2 === (V:num->term) 1 -->
                    (V:num->term) 0 === (V:num->term) 2))) \/
                   (f:form) = (Eqaxiom_Func:num#num->form) (fa:num#num) /\
                   (fa:num#num) IN
                   (functions:(form->bool)->num#num->bool)
                   (s:form->bool) \/
                   (f:form) = (Eqaxiom_Pred:num#num->form) (fa:num#num) /\
                   (fa:num#num) IN
                   (predicates:(form->bool)->num#num->bool)
                   (s:form->bool)) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool).
         (?(f:form).
              (f:form) IN (s:form->bool) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),14;
    (?(t:num#num->bool).
         (?(f:form).
              ((f:form) =
               (!! :num->form->form) 0
               ((V:num->term) 0 === (V:num->term) 0) \/
               (f:form) =
               (!! :num->form->form) 0
               ((!! :num->form->form) 1
               ((!! :num->form->form) 2
               ((V:num->term) 0 === (V:num->term) 1 -->
                (V:num->term) 2 === (V:num->term) 1 -->
                (V:num->term) 0 === (V:num->term) 2))) \/
               (?(fa:num#num).
                    (f:form) =
                    (Eqaxiom_Func:num#num->form) (fa:num#num) /\
                    (fa:num#num) IN
                    (functions:(form->bool)->num#num->bool)
                    (s:form->bool) \/
                    (f:form) =
                    (Eqaxiom_Pred:num#num->form) (fa:num#num) /\
                    (fa:num#num) IN
                    (predicates:(form->bool)->num#num->bool)
                    (s:form->bool))) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool).
         (?(f:form).
              (f:form) IN (s:form->bool) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [16]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_OR_EXISTS_THM]),15;
    (?(t:num#num->bool).
         (?(f:form).
              ((f:form) =
               (!! :num->form->form) 0
               ((V:num->term) 0 === (V:num->term) 0) \/
               (f:form) =
               (!! :num->form->form) 0
               ((!! :num->form->form) 1
               ((!! :num->form->form) 2
               ((V:num->term) 0 === (V:num->term) 1 -->
                (V:num->term) 2 === (V:num->term) 1 -->
                (V:num->term) 0 === (V:num->term) 2))) \/
               (?(fa:num#num).
                    (f:form) =
                    (Eqaxiom_Func:num#num->form) (fa:num#num) /\
                    (fa:num#num) IN
                    (functions:(form->bool)->num#num->bool)
                    (s:form->bool)) \/
               (?(pa:num#num).
                    (f:form) =
                    (Eqaxiom_Pred:num#num->form) (pa:num#num) /\
                    (pa:num#num) IN
                    (predicates:(form->bool)->num#num->bool)
                    (s:form->bool))) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool).
         (?(f:form).
              (f:form) IN (s:form->bool) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [OR_EXISTS_THM]),16;
    (?(t:num#num->bool).
         (?(f:form).
              ((f:form) =
               (!! :num->form->form) 0
               ((V:num->term) 0 === (V:num->term) 0) \/
               (f:form) =
               (!! :num->form->form) 0
               ((!! :num->form->form) 1
               ((!! :num->form->form) 2
               ((V:num->term) 0 === (V:num->term) 1 -->
                (V:num->term) 2 === (V:num->term) 1 -->
                (V:num->term) 0 === (V:num->term) 2))) \/
               (?(fa:num#num).
                    (fa:num#num) IN
                    (functions:(form->bool)->num#num->bool)
                    (s:form->bool) /\
                    (f:form) =
                    (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
               (?(pa:num#num).
                    (pa:num#num) IN
                    (predicates:(form->bool)->num#num->bool)
                    (s:form->bool) /\
                    (f:form) =
                    (Eqaxiom_Pred:num#num->form) (pa:num#num))) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) =
    (?(t:num#num->bool).
         (?(f:form).
              (f:form) IN (s:form->bool) /\
              (t:num#num->bool) =
              (functions_form:form->num#num->bool) (f:form)) /\
         (x:num#num) IN (t:num#num->bool)) [18] by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC
  ((o)
     ((o) ((o) ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) BINDER_CONV)
        LAND_CONV) ONCE_DEPTH_CONV) [CONJ_SYM]),17;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM]),18;
  !(x:num#num).
      ((x:num#num) IN
       (UNIONS:((num#num->bool)->bool)->num#num->bool)
       {(functions_form:form->num#num->bool) (f:form) | (f:form) =
                                                        (!! :num->form->form)
                                                        0
                                                        ((V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         0) \/
                                                        (f:form) =
                                                        (!! :num->form->form)
                                                        0
                                                        ((!! :num->form->form)
                                                         1
                                                        ((!! :num->form->form)
                                                         2
                                                        ((V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         1 -->
                                                         (V:num->term)
                                                         2 ===
                                                         (V:num->term)
                                                         1 -->
                                                         (V:num->term)
                                                         0 ===
                                                         (V:num->term)
                                                         2))) \/
                                                        (f:form) IN
                                                        {(Eqaxiom_Func:num#num->form)
                                                         (fa:num#num) | 
                                                        (fa:num#num) IN
                                                        (FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                        (s:form->bool))} \/
                                                        (f:form) IN
                                                        {(Eqaxiom_Pred:num#num->form)
                                                         (pa:num#num) | 
                                                        (pa:num#num) IN
                                                        (SND:(num#num->bool)#(num#num->bool)->num#num->bool)
                                                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                                                        (s:form->bool))}}) =
      ((x:num#num) IN
       (UNIONS:((num#num->bool)->bool)->num#num->bool)
       {(functions_form:form->num#num->bool) (f:form) | (f:form) IN
                                                        (s:form->bool)}) [19]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [language]),2;
  !(x:num#num).
      ((x:num#num) IN
       (functions:(form->bool)->num#num->bool)
       ((Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool)))) =
      ((x:num#num) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions; Eqaxioms_DEF; IN_UNION; IN_INSERT; NOT_IN_EMPTY]),19;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EXTENSION]),20;
|miz}));;

let INTERPRETATION_EQAXIOMS = Miz3_inline.prove
 (`interpretation (language s) M =
   interpretation (language (s UNION (Eqaxioms (language s)))) M`,
  ("@binding:Logic/fole.ml:998:4:INTERPRETATION_EQAXIOMS:0", {miz|parameter s be form->bool;
parameter M be (?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool);
(interpretation:(num#num->bool)#(num#num->bool)->(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(s:form->bool))
(M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)) =
(interpretation:(num#num->bool)#(num#num->bool)->(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
((s:form->bool) UNION
 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
 (s:form->bool))))
(M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)) [1]
proof
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) =
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) UNION
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) [2]
    by REWRITE_TAC [UNION_IDEMPOT];
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) =
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) UNION
       (functions:(form->bool)->num#num->bool)
       ((Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((functions:(form->bool)->num#num->bool) (s:form->bool),
        (predicates:(form->bool)->num#num->bool) (s:form->bool))) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM language; FUNCTIONS_EQAXIOM]),2;
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) =
  (!(f:num) (l:(?205479)list).
       (f:num),(LENGTH:(?205479)list->num) (l:(?205479)list) IN
       (functions:(form->bool)->num#num->bool)
       ((s:form->bool) UNION
        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
        ((functions:(form->bool)->num#num->bool) (s:form->bool),
         (predicates:(form->bool)->num#num->bool) (s:form->bool))) /\
       (ALL:(?205479->bool)->(?205479)list->bool)
       (\(x:?205479).
            (x:?205479) IN
            (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
            (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)))
       (l:(?205479)list)
       ==> (Fun:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->num->(?205479)list->?205479)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))
           (f:num)
           (l:(?205479)list) IN
           (Dom:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool)->?205479->bool)
           (M:(?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNCTIONS_UNION]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpretation; language]),4;
|miz}));;

let TERMS_SUBSET = Miz3_inline.prove
 (`!f1 f2. f1 SUBSET f2 ==> terms f1 SUBSET terms f2`,
  ("@binding:Logic/fole.ml:1006:4:TERMS_SUBSET:0", {miz|!(f1:num#num->bool) (f2:num#num->bool).
    (f1:num#num->bool) SUBSET (f2:num#num->bool)
    ==> (terms:(num#num->bool)->term->bool) (f1:num#num->bool) SUBSET
        (terms:(num#num->bool)->term->bool) (f2:num#num->bool) [1]
proof
  let f1 f2 be num#num->bool;
  assume (f1:num#num->bool) SUBSET (f2:num#num->bool) [2];
  !(x:num).
      (?(x':num). (V:num->term) (x:num) = (V:num->term) (x':num)) \/
      (?(f:num) (l:(term)list).
           (V:num->term) (x:num) =
           (Fn:num->(term)list->term) (f:num) (l:(term)list) /\
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (f2:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
           (l:(term)list)) [3] by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),2;
  !(x:num).
      (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
      ((V:num->term) (x:num)) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [terms_CASES]),2,3;
  !(f:num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
           (x:term))
      (l:(term)list)
      ==> (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
          (f1:num#num->bool)
      ==> (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [5]
  proof
    let f be num;
    let l be (term)list;
    assume (ALL:(term->bool)->(term)list->bool)
           (\(x:term).
                (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
                (x:term))
           (l:(term)list) [6];
    assume (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (f1:num#num->bool) [7];
    (ALL:(term->bool)->(term)list->bool)
    ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
    (l:(term)list)
    ==> (?(f':num) (l':(term)list).
             (Fn:num->(term)list->term) (f:num) (l:(term)list) =
             (Fn:num->(term)list->term) (f':num) (l':(term)list) /\
             (f':num),(LENGTH:(term)list->num) (l':(term)list) IN
             (f2:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
             (l':(term)list)) [8]
    proof
      assume (ALL:(term->bool)->(term)list->bool)
             ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
             (l:(term)list) [9];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBSET]),2,7,9;
    ?(f':num) (l':(term)list).
        (Fn:num->(term)list->term) (f:num) (l:(term)list) =
        (Fn:num->(term)list->term) (f':num) (l':(term)list) /\
        (f':num),(LENGTH:(term)list->num) (l':(term)list) IN
        (f2:num#num->bool) /\
        (ALL:(term->bool)->(term)list->bool)
        ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
        (l':(term)list) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV ETA_CONV))),2,7,6,8;
    (?(x:num).
         (Fn:num->(term)list->term) (f:num) (l:(term)list) =
         (V:num->term) (x:num)) \/
    (?(f':num) (l':(term)list).
         (Fn:num->(term)list->term) (f:num) (l:(term)list) =
         (Fn:num->(term)list->term) (f':num) (l':(term)list) /\
         (f':num),(LENGTH:(term)list->num) (l':(term)list) IN
         (f2:num#num->bool) /\
         (ALL:(term->bool)->(term)list->bool)
         ((terms:(num#num->bool)->term->bool) (f2:num#num->bool))
         (l':(term)list)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),2,7,6,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [terms_CASES]),2,7,6,11;
  !(f:num) (l:(term)list).
      (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
      (f1:num#num->bool) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
           (x:term))
      (l:(term)list)
      ==> (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [12]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,5;
  (!(x:num).
       (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
       ((V:num->term) (x:num))) /\
  (!(f:num) (l:(term)list).
       (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
       (f1:num#num->bool) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(x:term).
            (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
            (x:term))
       (l:(term)list)
       ==> (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
           ((Fn:num->(term)list->term) (f:num) (l:(term)list))) [13]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,4,12;
  !(x:term).
      (terms:(num#num->bool)->term->bool) (f1:num#num->bool) (x:term)
      ==> (terms:(num#num->bool)->term->bool) (f2:num#num->bool)
          (x:term) [14]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC terms_INDUCT),2,13;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN]),2,14;
|miz}));;

let EQAXIOMS_UNION = Miz3_inline.prove
 (`Eqaxioms (language (s UNION t)) =
   Eqaxioms (language s) UNION Eqaxioms (language t)`,
  ("@binding:Logic/fole.ml:1015:4:EQAXIOMS_UNION:0", {miz|parameter s t be form->bool;
(Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
((s:form->bool) UNION (t:form->bool))) =
(Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(s:form->bool)) UNION
(Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(t:form->bool)) [1]
proof
  !(x:form).
      ((x:form) =
       (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
       (x:form) =
       (!! :num->form->form) 0
       ((!! :num->form->form) 1
       ((!! :num->form->form) 2
       ((V:num->term) 0 === (V:num->term) 1 -->
        (V:num->term) 2 === (V:num->term) 1 -->
        (V:num->term) 0 === (V:num->term) 2))) \/
       (?(fa:num#num).
            ((fa:num#num) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) \/
             (fa:num#num) IN
             (functions:(form->bool)->num#num->bool) (t:form->bool)) /\
            (x:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
       (?(pa:num#num).
            ((pa:num#num) IN
             (predicates:(form->bool)->num#num->bool) (s:form->bool) \/
             (pa:num#num) IN
             (predicates:(form->bool)->num#num->bool) (t:form->bool)) /\
            (x:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))) =
      (((x:form) =
        (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
        (x:form) =
        (!! :num->form->form) 0
        ((!! :num->form->form) 1
        ((!! :num->form->form) 2
        ((V:num->term) 0 === (V:num->term) 1 -->
         (V:num->term) 2 === (V:num->term) 1 -->
         (V:num->term) 0 === (V:num->term) 2))) \/
        (?(fa:num#num).
             (fa:num#num) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) /\
             (x:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
        (?(pa:num#num).
             (pa:num#num) IN
             (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
             (x:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))) \/
       (x:form) =
       (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
       (x:form) =
       (!! :num->form->form) 0
       ((!! :num->form->form) 1
       ((!! :num->form->form) 2
       ((V:num->term) 0 === (V:num->term) 1 -->
        (V:num->term) 2 === (V:num->term) 1 -->
        (V:num->term) 0 === (V:num->term) 2))) \/
       (?(fa:num#num).
            (fa:num#num) IN
            (functions:(form->bool)->num#num->bool) (t:form->bool) /\
            (x:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
       (?(pa:num#num).
            (pa:num#num) IN
            (predicates:(form->bool)->num#num->bool) (t:form->bool) /\
            (x:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))) [2]
    by MESON_TAC [];
  !(x:form).
      ((x:form) =
       (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
       (x:form) =
       (!! :num->form->form) 0
       ((!! :num->form->form) 1
       ((!! :num->form->form) 2
       ((V:num->term) 0 === (V:num->term) 1 -->
        (V:num->term) 2 === (V:num->term) 1 -->
        (V:num->term) 0 === (V:num->term) 2))) \/
       (x:form) IN
       {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                    (functions:(form->bool)->num#num->bool)
                                                    (s:form->bool) \/
                                                    (fa:num#num) IN
                                                    (functions:(form->bool)->num#num->bool)
                                                    (t:form->bool)} \/
       (x:form) IN
       {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                    (predicates:(form->bool)->num#num->bool)
                                                    (s:form->bool) \/
                                                    (pa:num#num) IN
                                                    (predicates:(form->bool)->num#num->bool)
                                                    (t:form->bool)}) =
      (((x:form) =
        (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
        (x:form) =
        (!! :num->form->form) 0
        ((!! :num->form->form) 1
        ((!! :num->form->form) 2
        ((V:num->term) 0 === (V:num->term) 1 -->
         (V:num->term) 2 === (V:num->term) 1 -->
         (V:num->term) 0 === (V:num->term) 2))) \/
        (x:form) IN
        {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                     (functions:(form->bool)->num#num->bool)
                                                     (s:form->bool)} \/
        (x:form) IN
        {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                     (predicates:(form->bool)->num#num->bool)
                                                     (s:form->bool)}) \/
       (x:form) =
       (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
       (x:form) =
       (!! :num->form->form) 0
       ((!! :num->form->form) 1
       ((!! :num->form->form) 2
       ((V:num->term) 0 === (V:num->term) 1 -->
        (V:num->term) 2 === (V:num->term) 1 -->
        (V:num->term) 0 === (V:num->term) 2))) \/
       (x:form) IN
       {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                    (functions:(form->bool)->num#num->bool)
                                                    (t:form->bool)} \/
       (x:form) IN
       {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                    (predicates:(form->bool)->num#num->bool)
                                                    (t:form->bool)}) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),2;
  {(!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)} UNION
  {(!! :num->form->form) 0
   ((!! :num->form->form) 1
   ((!! :num->form->form) 2
   ((V:num->term) 0 === (V:num->term) 1 -->
    (V:num->term) 2 === (V:num->term) 1 -->
    (V:num->term) 0 === (V:num->term) 2)))} UNION
  {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                               (functions:(form->bool)->num#num->bool)
                                               (s:form->bool) UNION
                                               (functions:(form->bool)->num#num->bool)
                                               (t:form->bool)} UNION
  {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                               (predicates:(form->bool)->num#num->bool)
                                               (s:form->bool) UNION
                                               (predicates:(form->bool)->num#num->bool)
                                               (t:form->bool)} =
  ({(!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)} UNION
   {(!! :num->form->form) 0
    ((!! :num->form->form) 1
    ((!! :num->form->form) 2
    ((V:num->term) 0 === (V:num->term) 1 -->
     (V:num->term) 2 === (V:num->term) 1 -->
     (V:num->term) 0 === (V:num->term) 2)))} UNION
   {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                (functions:(form->bool)->num#num->bool)
                                                (s:form->bool)} UNION
   {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                (predicates:(form->bool)->num#num->bool)
                                                (s:form->bool)}) UNION
  {(!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)} UNION
  {(!! :num->form->form) 0
   ((!! :num->form->form) 1
   ((!! :num->form->form) 2
   ((V:num->term) 0 === (V:num->term) 1 -->
    (V:num->term) 2 === (V:num->term) 1 -->
    (V:num->term) 0 === (V:num->term) 2)))} UNION
  {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                               (functions:(form->bool)->num#num->bool)
                                               (t:form->bool)} UNION
  {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                               (predicates:(form->bool)->num#num->bool)
                                               (t:form->bool)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_UNION; NOT_IN_EMPTY]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Eqaxioms_DEF; language; FUNCTIONS_UNION; PREDICATES_UNION]),4;
|miz}));;

let EQAXIOMS_SUBSET = Miz3_inline.prove
 (`s SUBSET t ==> Eqaxioms (language s) SUBSET Eqaxioms (language t)`,
  ("@binding:Logic/fole.ml:1022:4:EQAXIOMS_SUBSET:0", {miz|parameter s t be form->bool;
(s:form->bool) SUBSET (t:form->bool)
==> (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool)) SUBSET
    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (t:form->bool)) [1]
proof
  (s:form->bool) UNION (t:form->bool) = (t:form->bool)
  ==> (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      ((s:form->bool) UNION (t:form->bool))) =
      (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (t:form->bool)) [2] by SIMP_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET_UNION_ABSORPTION; GSYM EQAXIOMS_UNION]),2;
|miz}));;

let IN_EQAXIOMS = Miz3_inline.prove
 (`p IN Eqaxioms (language s)
   ==> (s = EMPTY) \/ ?q. q IN s /\ p IN Eqaxioms (language {q})`,
  ("@binding:Logic/fole.ml:1026:4:IN_EQAXIOMS:0", {miz|parameter s be form->bool;
parameter p be form;
(p:form) IN
(Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(s:form->bool))
==> (s:form->bool) = {} \/
    (?(q:form).
         (q:form) IN (s:form->bool) /\
         (p:form) IN
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         {(q:form)})) [1]
proof
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (?(fa:num#num).
       (?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (t:num#num->bool) =
                 (functions_form:form->num#num->bool) (f:form)) /\
            (fa:num#num) IN (t:num#num->bool)) /\
       (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
  (?(pa:num#num).
       (?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (t:num#num->bool) =
                 (predicates_form:form->num#num->bool) (f:form)) /\
            (pa:num#num) IN (t:num#num->bool)) /\
       (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))
  ==> (!(x:form). ~((x:form) IN (s:form->bool))) \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (?(fa:num#num).
                 (?(t:num#num->bool).
                      (?(f:form).
                           (f:form) = (q:form) /\
                           (t:num#num->bool) =
                           (functions_form:form->num#num->bool)
                           (f:form)) /\
                      (fa:num#num) IN (t:num#num->bool)) /\
                 (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
            (?(pa:num#num).
                 (?(t:num#num->bool).
                      (?(f:form).
                           (f:form) = (q:form) /\
                           (t:num#num->bool) =
                           (predicates_form:form->num#num->bool)
                           (f:form)) /\
                      (pa:num#num) IN (t:num#num->bool)) /\
                 (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num)))) [2]
    by MESON_TAC [];
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (?(fa:num#num).
       (?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (t:num#num->bool) =
                 (functions_form:form->num#num->bool) (f:form)) /\
            (fa:num#num) IN (t:num#num->bool)) /\
       (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
  (?(pa:num#num).
       (?(t:num#num->bool).
            (?(f:form).
                 (f:form) IN (s:form->bool) /\
                 (t:num#num->bool) =
                 (predicates_form:form->num#num->bool) (f:form)) /\
            (pa:num#num) IN (t:num#num->bool)) /\
       (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))
  ==> (!(x:form). ~((x:form) IN (s:form->bool))) \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (?(fa:num#num).
                 (?(t:num#num->bool).
                      (?(f:form).
                           (f:form) IN {(q:form)} /\
                           (t:num#num->bool) =
                           (functions_form:form->num#num->bool)
                           (f:form)) /\
                      (fa:num#num) IN (t:num#num->bool)) /\
                 (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
            (?(pa:num#num).
                 (?(t:num#num->bool).
                      (?(f:form).
                           (f:form) IN {(q:form)} /\
                           (t:num#num->bool) =
                           (predicates_form:form->num#num->bool)
                           (f:form)) /\
                      (pa:num#num) IN (t:num#num->bool)) /\
                 (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),2;
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (?(fa:num#num).
       (fa:num#num) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
  (?(pa:num#num).
       (pa:num#num) IN
       (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
       (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))
  ==> (!(x:form). ~((x:form) IN (s:form->bool))) \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (?(fa:num#num).
                 (fa:num#num) IN
                 (functions:(form->bool)->num#num->bool) {(q:form)} /\
                 (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
            (?(pa:num#num).
                 (pa:num#num) IN
                 (predicates:(form->bool)->num#num->bool) {(q:form)} /\
                 (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num)))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions; predicates; IN_UNIONS; IN_ELIM_THM]),3;
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (?(fa:num#num).
       (fa:num#num) IN
       (functions:(form->bool)->num#num->bool) (s:form->bool) /\
       (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
  (?(pa:num#num).
       (pa:num#num) IN
       (predicates:(form->bool)->num#num->bool) (s:form->bool) /\
       (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num))
  ==> (!(x:form). ((x:form) IN (s:form->bool)) = ((x:form) IN {})) \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (?(fa:num#num).
                 (fa:num#num) IN
                 (functions:(form->bool)->num#num->bool) {(q:form)} /\
                 (p:form) = (Eqaxiom_Func:num#num->form) (fa:num#num)) \/
            (?(pa:num#num).
                 (pa:num#num) IN
                 (predicates:(form->bool)->num#num->bool) {(q:form)} /\
                 (p:form) = (Eqaxiom_Pred:num#num->form) (pa:num#num)))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY]),4;
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (p:form) IN
  {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                               (functions:(form->bool)->num#num->bool)
                                               (s:form->bool)} \/
  (p:form) IN
  {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                               (predicates:(form->bool)->num#num->bool)
                                               (s:form->bool)}
  ==> (!(x:form). ((x:form) IN (s:form->bool)) = ((x:form) IN {})) \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (p:form) IN
            {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                         (functions:(form->bool)->num#num->bool)
                                                         {(q:form)}} \/
            (p:form) IN
            {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                         (predicates:(form->bool)->num#num->bool)
                                                         {(q:form)}})) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),5;
  (p:form) =
  (!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0) \/
  (p:form) =
  (!! :num->form->form) 0
  ((!! :num->form->form) 1
  ((!! :num->form->form) 2
  ((V:num->term) 0 === (V:num->term) 1 -->
   (V:num->term) 2 === (V:num->term) 1 -->
   (V:num->term) 0 === (V:num->term) 2))) \/
  (p:form) IN
  {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                               (functions:(form->bool)->num#num->bool)
                                               (s:form->bool)} \/
  (p:form) IN
  {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                               (predicates:(form->bool)->num#num->bool)
                                               (s:form->bool)}
  ==> (s:form->bool) = {} \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           ((p:form) =
            (!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0) \/
            (p:form) =
            (!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2))) \/
            (p:form) IN
            {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                         (functions:(form->bool)->num#num->bool)
                                                         {(q:form)}} \/
            (p:form) IN
            {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                         (predicates:(form->bool)->num#num->bool)
                                                         {(q:form)}})) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION]),6;
  (p:form) IN
  {(!! :num->form->form) 0 ((V:num->term) 0 === (V:num->term) 0)} UNION
  {(!! :num->form->form) 0
   ((!! :num->form->form) 1
   ((!! :num->form->form) 2
   ((V:num->term) 0 === (V:num->term) 1 -->
    (V:num->term) 2 === (V:num->term) 1 -->
    (V:num->term) 0 === (V:num->term) 2)))} UNION
  {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                               (functions:(form->bool)->num#num->bool)
                                               (s:form->bool)} UNION
  {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                               (predicates:(form->bool)->num#num->bool)
                                               (s:form->bool)}
  ==> (s:form->bool) = {} \/
      (?(q:form).
           (q:form) IN (s:form->bool) /\
           (p:form) IN
           {(!! :num->form->form) 0
            ((V:num->term) 0 === (V:num->term) 0)} UNION
           {(!! :num->form->form) 0
            ((!! :num->form->form) 1
            ((!! :num->form->form) 2
            ((V:num->term) 0 === (V:num->term) 1 -->
             (V:num->term) 2 === (V:num->term) 1 -->
             (V:num->term) 0 === (V:num->term) 2)))} UNION
           {(Eqaxiom_Func:num#num->form) (fa:num#num) | (fa:num#num) IN
                                                        (functions:(form->bool)->num#num->bool)
                                                        {(q:form)}} UNION
           {(Eqaxiom_Pred:num#num->form) (pa:num#num) | (pa:num#num) IN
                                                        (predicates:(form->bool)->num#num->bool)
                                                        {(q:form)}}) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; IN_UNION; NOT_IN_EMPTY]),7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Eqaxioms_DEF; language]),8;
|miz}));;

let COMPACT_LS_NORM_LEMMA1 = Miz3_inline.prove
 (`(!t. FINITE t /\ t SUBSET s
        ==> ?M. interpretation (language s) M /\
                ~(Dom M :A->bool = EMPTY) /\
                normal (functions s) M /\
                M satisfies t)
   ==> (!t. FINITE t /\ t SUBSET s
            ==> ?M. interpretation (language t) M /\
                    ~(Dom M :A->bool = EMPTY) /\
                    normal (functions t) M /\
                    M satisfies t)`,
  ("@binding:Logic/fole.ml:1036:4:COMPACT_LS_NORM_LEMMA1:0", {miz|parameter s be form->bool;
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
              (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              (t:form->bool)))
==> (!(t:form->bool).
         (FINITE:(form->bool)->bool) (t:form->bool) /\
         (t:form->bool) SUBSET (s:form->bool)
         ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                  (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (t:form->bool))
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                  ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                    {}) /\
                  (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (t:form->bool))
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                  (t:form->bool))) [1]
proof
  !(t:form->bool).
      (FINITE:(form->bool)->bool) (t:form->bool) /\
      (t:form->bool) SUBSET (s:form->bool)
      ==> (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((functions:(form->bool)->num#num->bool) (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool)
               ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (t:form->bool))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((functions:(form->bool)->num#num->bool)
                   (t:form->bool))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [2]
  proof
    let t be form->bool;
    (t:form->bool) SUBSET (s:form->bool)
    ==> (FINITE:(form->bool)->bool) (t:form->bool)
    ==> (!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
               {}) /\
             (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
             (t:form->bool)
             ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (t:form->bool))
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) /\
                 (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (t:form->bool))
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 (t:form->bool)) [3]
    proof
      assume (t:form->bool) SUBSET (s:form->bool) [4];
      assume (FINITE:(form->bool)->bool) (t:form->bool) [5];
      !(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
          ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
            {}) /\
          (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          ((functions:(form->bool)->num#num->bool) (s:form->bool))
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
          (t:form->bool)
          ==> (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (t:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
              ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                {}) /\
              (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((functions:(form->bool)->num#num->bool) (t:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
              (t:form->bool) [6]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
        (t:form->bool)
        ==> (!(s':term) (t:term) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (s':term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool)) /\
                 (t:term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (s:form->bool))
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((s':term) === (t:term)) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (s':term) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (t:term))
        ==> ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {})
        ==> (!(f:num) (l:(A)list).
                 (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (s:form->bool) /\
                 (ALL:(A->bool)->(A)list->bool)
                 (\(x:A).
                      (x:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (l:(A)list)
                 ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (f:num)
                     (l:(A)list) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
        ==> (!(f:num) (l:(A)list).
                 (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (t:form->bool) /\
                 (ALL:(A->bool)->(A)list->bool)
                 (\(x:A).
                      (x:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (l:(A)list)
                 ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (f:num)
                     (l:(A)list) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (!(s:term) (t':term) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (s:term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (t:form->bool)) /\
                 (t':term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (t:form->bool))
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((s:term) === (t':term)) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (s:term) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (t':term)) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (t:form->bool) [7]
        proof
          assume (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 (t:form->bool) [8];
          assume !(s':term) (t:term) (v:num->A).
                     (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A) /\
                     (s':term) IN
                     (terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     (s:form->bool)) /\
                     (t:term) IN
                     (terms:(num#num->bool)->term->bool)
                     ((functions:(form->bool)->num#num->bool)
                     (s:form->bool))
                     ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         ((s':term) === (t:term)) =
                         (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (s':term) =
                         (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (v:num->A)
                         (t:term) [9];
          assume ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) [10];
          assume !(f:num) (l:(A)list).
                     (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                     (functions:(form->bool)->num#num->bool)
                     (s:form->bool) /\
                     (ALL:(A->bool)->(A)list->bool)
                     (\(x:A).
                          (x:A) IN
                          (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                     (l:(A)list)
                     ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         (f:num)
                         (l:(A)list) IN
                         (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                         (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [11];
          !(f:num) (l:(A)list).
              (ALL:(A->bool)->(A)list->bool)
              (\(x:A).
                   (x:A) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
              (l:(A)list)
              ==> (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                  (functions:(form->bool)->num#num->bool)
                  (t:form->bool)
              ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (f:num)
                  (l:(A)list) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) [12]
          proof
            let f be num;
            let l be (A)list;
            assume (ALL:(A->bool)->(A)list->bool)
                   (\(x:A).
                        (x:A) IN
                        (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                   (l:(A)list) [13];
            assume (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                   (functions:(form->bool)->num#num->bool)
                   (t:form->bool) [14];
            (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; FUNCTIONS_SUBSET; TERMS_SUBSET]),5,4,11,10,9,8,14,13;
            (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
            (functions:(form->bool)->num#num->bool) (s:form->bool) /\
            (ALL:(A->bool)->(A)list->bool)
            (\(x:A).
                 (x:A) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
            (l:(A)list) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,11,10,9,8,14,13,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,11,10,9,8,14,13,16;
          !(s':term) (t':term) (v:num->A).
              (t':term) IN
              (terms:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (t:form->bool))
              ==> (s':term) IN
                  (terms:(num#num->bool)->term->bool)
                  ((functions:(form->bool)->num#num->bool)
                  (t:form->bool))
              ==> (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
              ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  ((s':term) === (t':term)) =
                  (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (s':term) =
                  (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                  (v:num->A)
                  (t':term) [17]
          proof
            let s' t' be term;
            let v be num->A;
            assume (t':term) IN
                   (terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   (t:form->bool)) [18];
            assume (s':term) IN
                   (terms:(num#num->bool)->term->bool)
                   ((functions:(form->bool)->num#num->bool)
                   (t:form->bool)) [19];
            assume (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A) [20];
            (s':term) IN
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
            (t':term) IN
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET; FUNCTIONS_SUBSET; TERMS_SUBSET]),5,4,11,10,9,8,20,19,18;
            (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
            (v:num->A) /\
            (s':term) IN
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
            (t':term) IN
            (terms:(num#num->bool)->term->bool)
            ((functions:(form->bool)->num#num->bool) (s:form->bool)) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,11,10,9,8,20,19,18,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,11,10,9,8,20,19,18,22;
          (!(f:num) (l:(A)list).
               (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
               (functions:(form->bool)->num#num->bool) (t:form->bool) /\
               (ALL:(A->bool)->(A)list->bool)
               (\(x:A).
                    (x:A) IN
                    (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
               (l:(A)list)
               ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (f:num)
                   (l:(A)list) IN
                   (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
          (!(s:term) (t':term) (v:num->A).
               (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
               (v:num->A) /\
               (s:term) IN
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (t:form->bool)) /\
               (t':term) IN
               (terms:(num#num->bool)->term->bool)
               ((functions:(form->bool)->num#num->bool) (t:form->bool))
               ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   ((s:term) === (t':term)) =
                   (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (s:term) =
                   (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                   (v:num->A)
                   (t':term)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,11,10,9,8,12,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,11,10,9,8,23;
        (!(f:num) (l:(A)list).
             (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
             (functions:(form->bool)->num#num->bool) (s:form->bool) /\
             (ALL:(A->bool)->(A)list->bool)
             (\(x:A).
                  (x:A) IN
                  (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
             (l:(A)list)
             ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (f:num)
                 (l:(A)list) IN
                 (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
          {}) /\
        (!(s':term) (t:term) (v:num->A).
             (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
             (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
             (v:num->A) /\
             (s':term) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool)) /\
             (t:term) IN
             (terms:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))
             ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 ((s':term) === (t:term)) =
                 (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (s':term) =
                 (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A)
                 (t:term)) /\
        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
        (t:form->bool)
        ==> (!(f:num) (l:(A)list).
                 (f:num),(LENGTH:(A)list->num) (l:(A)list) IN
                 (functions:(form->bool)->num#num->bool) (t:form->bool) /\
                 (ALL:(A->bool)->(A)list->bool)
                 (\(x:A).
                      (x:A) IN
                      (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                 (l:(A)list)
                 ==> (Fun:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->num->(A)list->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (f:num)
                     (l:(A)list) IN
                     (Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
            ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
              {}) /\
            (!(s:term) (t':term) (v:num->A).
                 (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                 (v:num->A) /\
                 (s:term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (t:form->bool)) /\
                 (t':term) IN
                 (terms:(num#num->bool)->term->bool)
                 ((functions:(form->bool)->num#num->bool)
                 (t:form->bool))
                 ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     ((s:term) === (t':term)) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (s:term) =
                     (termval:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->term->A)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     (v:num->A)
                     (t':term)) /\
            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
            (t:form->bool) [24]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,4,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [interpretation; normal; language]),5,4,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_TAC),5,4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(!t. P t ==> !M. Q t M ==> R t M)\\n     ==> (!t. P t ==> ?M. Q t M) ==> (!t. P t ==> ?M. R t M)\"),\n      (MESON_TAC [])) in\nMATCH_MP_TAC lemma"),2;
|miz}));;

let COMPACT_LS_NORM_LEMMA2a = Miz3_inline.prove
 (`FINITE t /\ t SUBSET Eqaxioms (language s)
   ==> ?s0. FINITE s0 /\ s0 SUBSET s /\ t SUBSET Eqaxioms (language s0)`,
  ("@binding:Logic/fole.ml:1058:4:COMPACT_LS_NORM_LEMMA2a:0", {miz|parameter s t be form->bool;
(FINITE:(form->bool)->bool) (t:form->bool) /\
(t:form->bool) SUBSET
(Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
((language:(form->bool)->(num#num->bool)#(num#num->bool))
(s:form->bool))
==> (?(s0:form->bool).
         (FINITE:(form->bool)->bool) (s0:form->bool) /\
         (s0:form->bool) SUBSET (s:form->bool) /\
         (t:form->bool) SUBSET
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s0:form->bool))) [1]
proof
  (FINITE:(form->bool)->bool) {} /\ {} SUBSET (s:form->bool) [2]
    by REWRITE_TAC [EMPTY_SUBSET; FINITE_RULES];
  ?(s0:form->bool).
      (FINITE:(form->bool)->bool) (s0:form->bool) /\
      (s0:form->bool) SUBSET (s:form->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "EMPTY:form->bool")),2;
  !(p:form) (s':form->bool).
      ((s':form->bool) SUBSET
       (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (s':form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool))))
      ==> (p:form) IN
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool)) /\
          (s':form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
      ==> (?(s0:form->bool).
               (FINITE:(form->bool)->bool) (s0:form->bool) /\
               (s0:form->bool) SUBSET (s:form->bool) /\
               (p:form) IN
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool)) /\
               (s':form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool))) [4]
  proof
    let p be form;
    !(t:form->bool).
        ((t:form->bool) SUBSET
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))
         ==> (?(s0:form->bool).
                  (FINITE:(form->bool)->bool) (s0:form->bool) /\
                  (s0:form->bool) SUBSET (s:form->bool) /\
                  (t:form->bool) SUBSET
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s0:form->bool))))
        ==> (p:form) IN
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool)) /\
            (t:form->bool) SUBSET
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
        ==> (?(s0:form->bool).
                 (FINITE:(form->bool)->bool) (s0:form->bool) /\
                 (s0:form->bool) SUBSET (s:form->bool) /\
                 (p:form) IN
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool)) /\
                 (t:form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool))) [5]
    proof
      let t be form->bool;
      ((t:form->bool) SUBSET
       (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (t:form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool))))
      ==> (p:form) IN
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool)) /\
          (t:form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
      ==> (?(s0:form->bool).
               (FINITE:(form->bool)->bool) (s0:form->bool) /\
               (s0:form->bool) SUBSET (s:form->bool) /\
               (p:form) IN
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool)) /\
               (t:form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool))) [6]
      proof
        assume (t:form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               ==> (?(s0:form->bool).
                        (FINITE:(form->bool)->bool) (s0:form->bool) /\
                        (s0:form->bool) SUBSET (s:form->bool) /\
                        (t:form->bool) SUBSET
                        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (s0:form->bool))) [7];
        !(s0:form->bool).
            (t:form->bool) SUBSET
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s0:form->bool))
            ==> (s0:form->bool) SUBSET (s:form->bool)
            ==> (FINITE:(form->bool)->bool) (s0:form->bool)
            ==> (p:form) IN
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s:form->bool))
            ==> (?(s0:form->bool).
                     (FINITE:(form->bool)->bool) (s0:form->bool) /\
                     (s0:form->bool) SUBSET (s:form->bool) /\
                     (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) /\
                     (t:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool))) [8]
        proof
          let s0 be form->bool;
          assume (t:form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool)) [9];
          assume (s0:form->bool) SUBSET (s:form->bool) [10];
          assume (FINITE:(form->bool)->bool) (s0:form->bool) [11];
          (s:form->bool) = {}
          ==> (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
          ==> (?(s0:form->bool).
                   (FINITE:(form->bool)->bool) (s0:form->bool) /\
                   (s0:form->bool) SUBSET (s:form->bool) /\
                   (p:form) IN
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s0:form->bool)) /\
                   (t:form->bool) SUBSET
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s0:form->bool))) [12]
          proof
            assume (s:form->bool) = {} [13];
            (p:form) IN
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            {})
            ==> (?(s0:form->bool).
                     (FINITE:(form->bool)->bool) (s0:form->bool) /\
                     (s0:form->bool) SUBSET {} /\
                     (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) /\
                     (t:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool))) [14]
            proof
              assume (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {}) [15];
              (s0:form->bool) SUBSET {} /\
              (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool)) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [EQAXIOMS_SUBSET; SUBSET; EMPTY_SUBSET]),11,10,9,13,15;
              (FINITE:(form->bool)->bool) (s0:form->bool) /\
              (s0:form->bool) SUBSET {} /\
              (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool)) /\
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,13,15,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s0:form->bool")),11,10,9,13,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,13,14;
          ~((s:form->bool) = {})
          ==> (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
          ==> (?(s0:form->bool).
                   (FINITE:(form->bool)->bool) (s0:form->bool) /\
                   (s0:form->bool) SUBSET (s:form->bool) /\
                   (p:form) IN
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s0:form->bool)) /\
                   (t:form->bool) SUBSET
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s0:form->bool))) [18]
          proof
            assume ~((s:form->bool) = {}) [19];
            !(q:form).
                (p:form) IN
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                {(q:form)})
                ==> (q:form) IN (s:form->bool)
                ==> (?(s0:form->bool).
                         (FINITE:(form->bool)->bool) (s0:form->bool) /\
                         (s0:form->bool) SUBSET (s:form->bool) /\
                         (p:form) IN
                         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         (s0:form->bool)) /\
                         (t:form->bool) SUBSET
                         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         (s0:form->bool))) [20]
            proof
              let q be form;
              assume (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     {(q:form)}) [21];
              assume (q:form) IN (s:form->bool) [22];
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool))
              ==> (t:form->bool) SUBSET
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  {(q:form)}) UNION
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s0:form->bool)) [23]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),11,10,19,22,21;
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              {(q:form)}) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool)) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET Eqaxioms (language s0)")),11,10,9,19,22,21,23;
              (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) /\
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQAXIOMS_UNION; IN_UNION]),11,10,9,19,22,21,24;
              (FINITE:(form->bool)->bool) {} /\
              {} SUBSET (s:form->bool) /\
              (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) /\
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET]),11,10,9,19,22,21,25;
              (FINITE:(form->bool)->bool)
              ({(q:form)} UNION (s0:form->bool)) /\
              {(q:form)} UNION (s0:form->bool) SUBSET (s:form->bool) /\
              (p:form) IN
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) /\
              (t:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ({(q:form)} UNION (s0:form->bool))) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(x INSERT s SUBSET t <=> x IN t /\\\\ s SUBSET t) /\\\\\\n     (u UNION s SUBSET t <=> u SUBSET t /\\\\ s SUBSET t)\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; FINITE_UNION; lemma]"),11,10,9,19,22,21,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{(q:form)} UNION s0")),11,10,9,19,22,21,27;
            (?(q:form).
                 (q:form) IN (s:form->bool) /\
                 (p:form) IN
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(q:form)}))
            ==> (?(s0:form->bool).
                     (FINITE:(form->bool)->bool) (s0:form->bool) /\
                     (s0:form->bool) SUBSET (s:form->bool) /\
                     (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) /\
                     (t:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),11,10,9,19,20;
            (s:form->bool) = {} \/
            (?(q:form).
                 (q:form) IN (s:form->bool) /\
                 (p:form) IN
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 {(q:form)}))
            ==> (?(s0:form->bool).
                     (FINITE:(form->bool)->bool) (s0:form->bool) /\
                     (s0:form->bool) SUBSET (s:form->bool) /\
                     (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) /\
                     (t:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,19,28;
            (p:form) IN
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
            ==> (?(s0:form->bool).
                     (FINITE:(form->bool)->bool) (s0:form->bool) /\
                     (s0:form->bool) SUBSET (s:form->bool) /\
                     (p:form) IN
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) /\
                     (t:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP IN_EQAXIOMS))),11,10,9,19,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,19,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:form->bool = EMPTY")),11,10,9,12,18;
        (?(s0:form->bool).
             (FINITE:(form->bool)->bool) (s0:form->bool) /\
             (s0:form->bool) SUBSET (s:form->bool) /\
             (t:form->bool) SUBSET
             (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s0:form->bool)))
        ==> (p:form) IN
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
        ==> (?(s0:form->bool).
                 (FINITE:(form->bool)->bool) (s0:form->bool) /\
                 (s0:form->bool) SUBSET (s:form->bool) /\
                 (p:form) IN
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool)) /\
                 (t:form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool))) [31]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s0:form->bool") STRIP_ASSUME_TAC)),8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (ANTE_RES_THEN MP_TAC))),7,31;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "t:form->bool")),5;
  !(x:form) (s':form->bool).
      ((s':form->bool) SUBSET
       (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (s':form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool))))
      ==> (x:form) IN
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool)) /\
          (s':form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
      ==> (?(s0:form->bool).
               (FINITE:(form->bool)->bool) (s0:form->bool) /\
               (s0:form->bool) SUBSET (s:form->bool) /\
               (x:form) IN
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool)) /\
               (s':form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:form")),4;
  !(x:form) (s':form->bool).
      ((s':form->bool) SUBSET
       (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (s':form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool))))
      ==> (x:form) INSERT (s':form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
      ==> (?(s0:form->bool).
               (FINITE:(form->bool)->bool) (s0:form->bool) /\
               (s0:form->bool) SUBSET (s:form->bool) /\
               (x:form) INSERT (s':form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(x INSERT s SUBSET t <=> x IN t /\\\\ s SUBSET t) /\\\\\\n     (u UNION s SUBSET t <=> u SUBSET t /\\\\ s SUBSET t)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]"),32;
  (?(s0:form->bool).
       (FINITE:(form->bool)->bool) (s0:form->bool) /\
       (s0:form->bool) SUBSET (s:form->bool)) /\
  (!(x:form) (s':form->bool).
       ((s':form->bool) SUBSET
        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        ==> (?(s0:form->bool).
                 (FINITE:(form->bool)->bool) (s0:form->bool) /\
                 (s0:form->bool) SUBSET (s:form->bool) /\
                 (s':form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool))))
       ==> (x:form) INSERT (s':form->bool) SUBSET
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (x:form) INSERT (s':form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool)))) [34]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,33;
  ({} SUBSET
   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
   (s:form->bool))
   ==> (?(s0:form->bool).
            (FINITE:(form->bool)->bool) (s0:form->bool) /\
            (s0:form->bool) SUBSET (s:form->bool) /\
            {} SUBSET
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s0:form->bool)))) /\
  (!(x:form) (s':form->bool).
       ((s':form->bool) SUBSET
        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        ==> (?(s0:form->bool).
                 (FINITE:(form->bool)->bool) (s0:form->bool) /\
                 (s0:form->bool) SUBSET (s:form->bool) /\
                 (s':form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool))))
       ==> (x:form) INSERT (s':form->bool) SUBSET
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
       ==> (?(s0:form->bool).
                (FINITE:(form->bool)->bool) (s0:form->bool) /\
                (s0:form->bool) SUBSET (s:form->bool) /\
                (x:form) INSERT (s':form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool)))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EMPTY_SUBSET]),34;
  !(t:form->bool).
      (FINITE:(form->bool)->bool) (t:form->bool)
      ==> (t:form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
      ==> (?(s0:form->bool).
               (FINITE:(form->bool)->bool) (s0:form->bool) /\
               (s0:form->bool) SUBSET (s:form->bool) /\
               (t:form->bool) SUBSET
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s0:form->bool))) [36]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),35;
  (FINITE:(form->bool)->bool) (t:form->bool)
  ==> (t:form->bool) SUBSET
      (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
  ==> (?(s0:form->bool).
           (FINITE:(form->bool)->bool) (s0:form->bool) /\
           (s0:form->bool) SUBSET (s:form->bool) /\
           (t:form->bool) SUBSET
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s0:form->bool))) [37]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:form->bool"), (parse_term "t:form->bool"))),36;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),37;
|miz}));;

let COMPACT_LS_NORM_LEMMA2 = Miz3_inline.prove
 (`!t. FINITE t /\ t SUBSET s UNION (Eqaxioms (language s))
       ==> ?u. t SUBSET (u UNION (Eqaxioms (language u))) /\
               FINITE u /\ u SUBSET s`,
  ("@binding:Logic/fole.ml:1088:4:COMPACT_LS_NORM_LEMMA2:0", {miz|parameter s be form->bool;
!(t:form->bool).
    (FINITE:(form->bool)->bool) (t:form->bool) /\
    (t:form->bool) SUBSET
    (s:form->bool) UNION
    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool))
    ==> (?(u:form->bool).
             (t:form->bool) SUBSET
             (u:form->bool) UNION
             (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (u:form->bool)) /\
             (FINITE:(form->bool)->bool) (u:form->bool) /\
             (u:form->bool) SUBSET (s:form->bool)) [1]
proof
  let t be form->bool;
  (FINITE:(form->bool)->bool) (t:form->bool)
  ==> (t:form->bool) SUBSET
      (s:form->bool) UNION
      (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
  ==> (?(u:form->bool).
           (t:form->bool) SUBSET
           (u:form->bool) UNION
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (u:form->bool)) /\
           (FINITE:(form->bool)->bool) (u:form->bool) /\
           (u:form->bool) SUBSET (s:form->bool)) [2]
  proof
    assume (FINITE:(form->bool)->bool) (t:form->bool) [3];
    !(b:form->bool).
        (?(s1:form->bool).
             (t:form->bool) = (b:form->bool) UNION (s1:form->bool) /\
             (b:form->bool) SUBSET (s:form->bool) /\
             (s1:form->bool) SUBSET
             (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool)))
        ==> (?(u:form->bool).
                 (t:form->bool) SUBSET
                 (u:form->bool) UNION
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (u:form->bool)) /\
                 (FINITE:(form->bool)->bool) (u:form->bool) /\
                 (u:form->bool) SUBSET (s:form->bool)) [4]
    proof
      let b be form->bool;
      !(e:form->bool).
          (t:form->bool) = (b:form->bool) UNION (e:form->bool) /\
          (b:form->bool) SUBSET (s:form->bool) /\
          (e:form->bool) SUBSET
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))
          ==> (?(u:form->bool).
                   (t:form->bool) SUBSET
                   (u:form->bool) UNION
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (u:form->bool)) /\
                   (FINITE:(form->bool)->bool) (u:form->bool) /\
                   (u:form->bool) SUBSET (s:form->bool)) [5]
      proof
        let e be form->bool;
        (FINITE:(form->bool)->bool)
        ((b:form->bool) UNION (e:form->bool))
        ==> (b:form->bool) SUBSET (s:form->bool) /\
            (e:form->bool) SUBSET
            (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
        ==> (?(u:form->bool).
                 (b:form->bool) UNION (e:form->bool) SUBSET
                 (u:form->bool) UNION
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (u:form->bool)) /\
                 (FINITE:(form->bool)->bool) (u:form->bool) /\
                 (u:form->bool) SUBSET (s:form->bool)) [6]
        proof
          assume (FINITE:(form->bool)->bool)
                 ((b:form->bool) UNION (e:form->bool)) [7];
          (b:form->bool) SUBSET (s:form->bool)
          ==> (FINITE:(form->bool)->bool) (b:form->bool)
          ==> (FINITE:(form->bool)->bool) (e:form->bool) /\
              (e:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
          ==> (?(u:form->bool).
                   (b:form->bool) UNION (e:form->bool) SUBSET
                   (u:form->bool) UNION
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (u:form->bool)) /\
                   (FINITE:(form->bool)->bool) (u:form->bool) /\
                   (u:form->bool) SUBSET (s:form->bool)) [8]
          proof
            assume (b:form->bool) SUBSET (s:form->bool) [9];
            assume (FINITE:(form->bool)->bool) (b:form->bool) [10];
            !(s0:form->bool).
                (e:form->bool) SUBSET
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s0:form->bool))
                ==> (s0:form->bool) SUBSET (s:form->bool)
                ==> (FINITE:(form->bool)->bool) (s0:form->bool)
                ==> (?(u:form->bool).
                         (b:form->bool) UNION (e:form->bool) SUBSET
                         (u:form->bool) UNION
                         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                         (u:form->bool)) /\
                         (FINITE:(form->bool)->bool) (u:form->bool) /\
                         (u:form->bool) SUBSET (s:form->bool)) [11]
            proof
              let s0 be form->bool;
              assume (e:form->bool) SUBSET
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (s0:form->bool)) [12];
              assume (s0:form->bool) SUBSET (s:form->bool) [13];
              assume (FINITE:(form->bool)->bool) (s0:form->bool) [14];
              (b:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((b:form->bool) UNION (s0:form->bool))) [15]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),10,9,14,13,12;
              (e:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool))
              ==> (e:form->bool) SUBSET
                  ((b:form->bool) UNION (s0:form->bool)) UNION
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (b:form->bool)) UNION
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s0:form->bool)) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),10,9,14,13;
              (e:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (b:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s0:form->bool)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "e SUBSET Eqaxioms (language s0)")),10,9,14,13,12,16;
              (e:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((b:form->bool) UNION (s0:form->bool))) [18]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EQAXIOMS_UNION]),10,9,14,13,12,17;
              (b:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((b:form->bool) UNION (s0:form->bool))) /\
              (e:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((b:form->bool) UNION (s0:form->bool))) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,14,13,12,15,18;
              (b:form->bool) UNION (e:form->bool) SUBSET
              ((b:form->bool) UNION (s0:form->bool)) UNION
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              ((b:form->bool) UNION (s0:form->bool))) /\
              (FINITE:(form->bool)->bool)
              ((b:form->bool) UNION (s0:form->bool)) /\
              (b:form->bool) UNION (s0:form->bool) SUBSET
              (s:form->bool) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (exec_tactic "let slemma1 =\n  prove\n    ((parse_term \"(s UNION t) SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [slemma1; FINITE_UNION]"),10,9,14,13,12,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(b:form->bool) UNION s0")),10,9,14,13,12,20;
            (?(s0:form->bool).
                 (FINITE:(form->bool)->bool) (s0:form->bool) /\
                 (s0:form->bool) SUBSET (s:form->bool) /\
                 (e:form->bool) SUBSET
                 (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s0:form->bool)))
            ==> (?(u:form->bool).
                     (b:form->bool) UNION (e:form->bool) SUBSET
                     (u:form->bool) UNION
                     (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                     ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                     (u:form->bool)) /\
                     (FINITE:(form->bool)->bool) (u:form->bool) /\
                     (u:form->bool) SUBSET (s:form->bool)) [21]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s0:form->bool") STRIP_ASSUME_TAC)),10,9,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA2a))),10,9,21;
          (FINITE:(form->bool)->bool) (b:form->bool) /\
          (FINITE:(form->bool)->bool) (e:form->bool)
          ==> (b:form->bool) SUBSET (s:form->bool) /\
              (e:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
          ==> (?(u:form->bool).
                   (b:form->bool) UNION (e:form->bool) SUBSET
                   (u:form->bool) UNION
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (u:form->bool)) /\
                   (FINITE:(form->bool)->bool) (u:form->bool) /\
                   (u:form->bool) SUBSET (s:form->bool)) [22] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (fun th1 ->
     DISCH_THEN
       (fun th2 ->
          then_
            (then_ (ASSUME_TAC (CONJUNCT1 th1)) (ASSUME_TAC (CONJUNCT1 th2)))
            (MP_TAC (CONJ (CONJUNCT2 th1) (CONJUNCT2 th2)))))),8;
          (FINITE:(form->bool)->bool)
          ((b:form->bool) UNION (e:form->bool))
          ==> (b:form->bool) SUBSET (s:form->bool) /\
              (e:form->bool) SUBSET
              (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))
          ==> (?(u:form->bool).
                   (b:form->bool) UNION (e:form->bool) SUBSET
                   (u:form->bool) UNION
                   (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (u:form->bool)) /\
                   (FINITE:(form->bool)->bool) (u:form->bool) /\
                   (u:form->bool) SUBSET (s:form->bool)) [23]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_UNION]),22;
        qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,23;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC)),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "e:form->bool") MP_TAC)),3,5;
    (?(s0:form->bool) (s1:form->bool).
         (t:form->bool) = (s0:form->bool) UNION (s1:form->bool) /\
         (s0:form->bool) SUBSET (s:form->bool) /\
         (s1:form->bool) SUBSET
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool)))
    ==> (?(u:form->bool).
             (t:form->bool) SUBSET
             (u:form->bool) UNION
             (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (u:form->bool)) /\
             (FINITE:(form->bool)->bool) (u:form->bool) /\
             (u:form->bool) SUBSET (s:form->bool)) [24]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:form->bool") MP_TAC)),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(s:A->bool) SUBSET (t UNION u)\\n     ==> ?s0 s1. (s = s0 UNION s1) /\\\\ s0 SUBSET t /\\\\ s1 SUBSET u\"),\n      (then_\n         (DISCH_THEN\n            (fun th ->\n               then_\n                 (then_ (EXISTS_TAC (parse_term \"(s:A->bool) INTER t\"))\n                    (EXISTS_TAC (parse_term \"(s:A->bool) INTER u\")))\n                 (MP_TAC th))) (SET_TAC []))) in\nDISCH_THEN ((o) MP_TAC (MATCH_MP lemma))"),3,24;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),2;
|miz}));;

let COMPACT_LS_NORM = Miz3_inline.prove
 (`(!t. FINITE t /\ t SUBSET s ==> ?M. interpretation(language s) M /\
                                       ~(Dom(M):A->bool = EMPTY) /\
                                       normal (functions s) M /\
                                       M satisfies t)
   ==> ?C. interpretation (language s) C /\
           ~(Dom(C):term->bool = EMPTY) /\
           normal (functions s) C /\
           C satisfies s`,
  ("@binding:Logic/fole.ml:1121:4:COMPACT_LS_NORM:0", {miz|parameter s be form->bool;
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
              (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool))
              (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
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
         (normal:(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((functions:(form->bool)->num#num->bool) (s:form->bool))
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
                (t:form->bool))
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {}) /\
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                (t:form->bool) UNION
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (t:form->bool))))
  ==> (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             {}) /\
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool) UNION
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))) [2]
  proof
    assume !(t:form->bool).
               (FINITE:(form->bool)->bool) (t:form->bool) /\
               (t:form->bool) SUBSET (s:form->bool)
               ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (t:form->bool))
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                          {}) /\
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                        (t:form->bool) UNION
                        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (t:form->bool))) [3];
    !(t:form->bool).
        (FINITE:(form->bool)->bool) (t:form->bool) /\
        (t:form->bool) SUBSET
        (s:form->bool) UNION
        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool))
        ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 ((s:form->bool) UNION
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s:form->bool))))
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) /\
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 (t:form->bool)) [4]
    proof
      let t be form->bool;
      !(u:form->bool).
          (t:form->bool) SUBSET
          (u:form->bool) UNION
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (u:form->bool))
          ==> (FINITE:(form->bool)->bool) (u:form->bool) /\
              (u:form->bool) SUBSET (s:form->bool)
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [5]
      proof
        let u be form->bool;
        assume (t:form->bool) SUBSET
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)) [6];
        (u:form->bool) SUBSET (s:form->bool)
        ==> (FINITE:(form->bool)->bool) (u:form->bool)
        ==> (FINITE:(form->bool)->bool) (u:form->bool) /\
            (u:form->bool) SUBSET (s:form->bool)
        ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 ((s:form->bool) UNION
                  (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                  ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                  (s:form->bool))))
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                 ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                   {}) /\
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                 (t:form->bool)) [7]
        proof
          assume (u:form->bool) SUBSET (s:form->bool) [8];
          assume (FINITE:(form->bool)->bool) (u:form->bool) [9];
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (!(v:num->A) (p:form).
                    (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                    (v:num->A) /\
                    (p:form) IN
                    (u:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (u:form->bool))
                    ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A)
                        (p:form)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s:form->bool))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (!(v:num->A) (p:form).
                        (valuation:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->bool)
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                        (v:num->A) /\
                        (p:form) IN (t:form->bool)
                        ==> (holds:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->(num->A)->form->bool)
                            (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            (v:num->A)
                            (p:form))) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBSET]),6,9,8;
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   (s:form->bool))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [satisfies]),6,9,8,10;
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (s:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM INTERPRETATION_EQAXIOMS]),6,9,8,11;
          ((u:form->bool) UNION
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (u:form->bool)) SUBSET
           (u:form->bool) UNION
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (u:form->bool))
           ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                    (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                    ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                      (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {}) /\
                    (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                    (u:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (u:form->bool))))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_REFL]),6,9,8,12;
          (!(s':form->bool).
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)) SUBSET
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool))
               ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                        (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (s':form->bool))
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                        ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                          (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                          {}) /\
                        (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                        (u:form->bool) UNION
                        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                        (u:form->bool))))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:form->bool")))),6,9,8,13;
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               ((u:form->bool) UNION
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (u:form->bool))))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] INTERPRETATION_MODIFY_LANGUAGE)))),6,9,8,14;
          (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (u:form->bool) UNION
               (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               (u:form->bool)))
          ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                   ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                   ((s:form->bool) UNION
                    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                    (s:form->bool))))
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                   ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                     (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                     {}) /\
                   (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
                   (t:form->bool)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [INTERPRETATION_EQAXIOMS]),6,9,8,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP th)))),3,6,9,8,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),3,6,7;
      (?(u:form->bool).
           (t:form->bool) SUBSET
           (u:form->bool) UNION
           (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (u:form->bool)) /\
           (FINITE:(form->bool)->bool) (u:form->bool) /\
           (u:form->bool) SUBSET (s:form->bool))
      ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
               ((s:form->bool) UNION
                (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (s:form->bool))))
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
               ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                 (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                 {}) /\
               (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) satisfies
               (t:form->bool)) [17]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),3,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA2))),3,17;
    ?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        ((s:form->bool) UNION
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))))
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
        ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          {}) /\
        (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool) UNION
        (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
        ((language:(form->bool)->(num#num->bool)#(num#num->bool))
        (s:form->bool)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC COMPACT_LS),3,4;
    (s:form->bool) SUBSET
    (s:form->bool) UNION
    (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
    ((language:(form->bool)->(num#num->bool)#(num#num->bool))
    (s:form->bool)) /\
    (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         ((s:form->bool) UNION
          (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
          ((language:(form->bool)->(num#num->bool)#(num#num->bool))
          (s:form->bool))))
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
         ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           {}) /\
         (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool) UNION
         (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET_UNION]),3,18;
    ?(s':form->bool).
        (s:form->bool) SUBSET (s':form->bool) /\
        (?(C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s':form->bool))
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               {}) /\
             (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool) UNION
             (Eqaxioms:(num#num->bool)#(num#num->bool)->form->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s UNION (Eqaxioms (language s))")),3,19;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC INTERPRETATION_RESTRICT_LANGUAGE),3,20;
  (!(t:form->bool).
       (FINITE:(form->bool)->bool) (t:form->bool) /\
       (t:form->bool) SUBSET (s:form->bool)
       ==> (?(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                (interpretation:(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                (t:form->bool))
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                ~((Dom:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->A->bool)
                  (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                  {}) /\
                (normal:(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
                ((functions:(form->bool)->num#num->bool)
                (t:form->bool))
                (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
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
           (normal:(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((functions:(form->bool)->num#num->bool) (s:form->bool))
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           (C:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NORMAL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA1))),21;
|miz}));;

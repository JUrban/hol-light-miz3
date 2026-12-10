(* ========================================================================= *)
(* Refinement of canonical model theorem to consider ground terms only.      *)
(* ========================================================================= *)

let herbase_RULES,herbase_INDUCT,herbase_CASES = new_inductive_definition
  `(~(?c. (c,0) IN fns) ==> herbase fns (V 0)) /\
   (!f l. (f,LENGTH l) IN fns /\ ALL (herbase fns) l
          ==> herbase fns (Fn f l))`;;

(* ------------------------------------------------------------------------- *)
(* Canonical model based on the language of a set of formulas.               *)
(* ------------------------------------------------------------------------- *)

let herbrand = new_definition
  `herbrand (L:(num#num->bool)#(num#num->bool)) M <=>
       (Dom M = herbase (FST L)) /\
       (!f. Fun(M) f = Fn f)`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HERBRAND_INTERPRETATION = Miz3_inline.prove
 (`!L M. herbrand L M ==> interpretation L M`,
  ("@binding:Logic/herbrand.ml:23:4:HERBRAND_INTERPRETATION:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
    (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
        (L:(num#num->bool)#(num#num->bool))
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [1]
proof
  !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) 
      (p1:num#num->bool).
      (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
      (herbase:(num#num->bool)->term->bool) (p1:num#num->bool) /\
      (!(f:num).
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (f:num) =
           (Fn:num->(term)list->term) (f:num))
      ==> (!(f:num) (l:(term)list).
               (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
               (p1:num#num->bool) /\
               (ALL:(term->bool)->(term)list->bool)
               (\(x:term).
                    (x:term) IN
                    (herbase:(num#num->bool)->term->bool)
                    (p1:num#num->bool))
               (l:(term)list)
               ==> (Fn:num->(term)list->term) (f:num) (l:(term)list) IN
                   (herbase:(num#num->bool)->term->bool)
                   (p1:num#num->bool)) [2]
  proof
    let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
    let p1 be num#num->bool;
    (!(f:num).
         (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (f:num) =
         (Fn:num->(term)list->term) (f:num))
    ==> (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
        (herbase:(num#num->bool)->term->bool) (p1:num#num->bool)
    ==> (!(f:num) (l:(term)list).
             (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
             (p1:num#num->bool) /\
             (ALL:(term->bool)->(term)list->bool)
             (\(x:term).
                  (x:term) IN
                  (herbase:(num#num->bool)->term->bool)
                  (p1:num#num->bool))
             (l:(term)list)
             ==> (Fn:num->(term)list->term) (f:num) (l:(term)list) IN
                 (herbase:(num#num->bool)->term->bool)
                 (p1:num#num->bool)) [3]
    proof
      assume !(f:num).
                 (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (f:num) =
                 (Fn:num->(term)list->term) (f:num) [4];
      assume (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             (herbase:(num#num->bool)->term->bool) (p1:num#num->bool) [5];
      !(f:num) (l:(term)list).
          (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
          (p1:num#num->bool) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(x:term).
               (x:term) IN
               (herbase:(num#num->bool)->term->bool) (p1:num#num->bool))
          (l:(term)list)
          ==> (Fn:num->(term)list->term) (f:num) (l:(term)list) IN
              (herbase:(num#num->bool)->term->bool) (p1:num#num->bool) [6]
      proof
        let f be num;
        let l be (term)list;
        (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
        (p1:num#num->bool)
        ==> (ALL:(term->bool)->(term)list->bool)
            (\(x:term).
                 (x:term) IN
                 (herbase:(num#num->bool)->term->bool)
                 (p1:num#num->bool))
            (l:(term)list)
        ==> (Fn:num->(term)list->term) (f:num) (l:(term)list) IN
            (herbase:(num#num->bool)->term->bool) (p1:num#num->bool) [7]
        proof
          assume (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
                 (p1:num#num->bool) [8];
          (ALL:(term->bool)->(term)list->bool)
          ((herbase:(num#num->bool)->term->bool) (p1:num#num->bool))
          (l:(term)list)
          ==> (herbase:(num#num->bool)->term->bool) (p1:num#num->bool)
              ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [herbase_RULES]),5,4,8;
          (ALL:(term->bool)->(term)list->bool)
          (\(x:term).
               (herbase:(num#num->bool)->term->bool) (p1:num#num->bool)
               (x:term))
          (l:(term)list)
          ==> (herbase:(num#num->bool)->term->bool) (p1:num#num->bool)
              ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),5,4,8,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),5,4,8,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5,4,7;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),5,4,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(p1:num#num->bool) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
      (herbase:(num#num->bool)->term->bool) (p1:num#num->bool) /\
      (!(f:num).
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (f:num) =
           (Fn:num->(term)list->term) (f:num))
      ==> (!(f:num) (l:(term)list).
               (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
               (p1:num#num->bool) /\
               (ALL:(term->bool)->(term)list->bool)
               (\(x:term).
                    (x:term) IN
                    (herbase:(num#num->bool)->term->bool)
                    (p1:num#num->bool))
               (l:(term)list)
               ==> (Fn:num->(term)list->term) (f:num) (l:(term)list) IN
                   (herbase:(num#num->bool)->term->bool)
                   (p1:num#num->bool)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(p1:num#num->bool) (p2:num#num->bool) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((p1:num#num->bool),(p2:num#num->bool))
      (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
          ((p1:num#num->bool),(p2:num#num->bool))
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [herbrand; interpretation]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [FORALL_PAIR_THM]),12;
|miz}));;

let HERBASE_FUNCTIONS = Miz3_inline.prove
 (`!fns t. t IN herbase fns ==> (functions_term t) SUBSET fns`,
  ("@binding:Logic/herbrand.ml:32:4:HERBASE_FUNCTIONS:0", {miz|!(fns:num#num->bool) (t:term).
    (t:term) IN
    (herbase:(num#num->bool)->term->bool) (fns:num#num->bool)
    ==> (functions_term:term->num#num->bool) (t:term) SUBSET
        (fns:num#num->bool) [1]
proof
  let fns be num#num->bool;
  !(f:num) (l:(term)list).
      (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
      (fns:num#num->bool) /\
      (!(x:term).
           (MEM:term->(term)list->bool) (x:term) (l:(term)list)
           ==> (!(x':num#num).
                    (x':num#num) IN
                    (functions_term:term->num#num->bool) (x:term)
                    ==> (x':num#num) IN (fns:num#num->bool)))
      ==> (!(x:num#num).
               (x:num#num) =
               (f:num),(LENGTH:(term)list->num) (l:(term)list) \/
               (?(x':num#num->bool).
                    (x:num#num) IN (x':num#num->bool) /\
                    (?(x:term).
                         (MEM:term->(term)list->bool) (x:term)
                         (l:(term)list) /\
                         (x':num#num->bool) =
                         (functions_term:term->num#num->bool) (x:term)))
               ==> (x:num#num) IN (fns:num#num->bool)) [2]
    by MESON_TAC [];
  !(f:num) (l:(term)list).
      (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
      (fns:num#num->bool) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (functions_term:term->num#num->bool) (t:term) SUBSET
           (fns:num#num->bool))
      (l:(term)list)
      ==> ((f:num),(LENGTH:(term)list->num) (l:(term)list)) INSERT
          (LIST_UNION:(num#num->bool)list->num#num->bool)
          ((MAP:(term->num#num->bool)->(term)list->(num#num->bool)list)
           (functions_term:term->num#num->bool)
          (l:(term)list)) SUBSET
          (fns:num#num->bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SUBSET; IN_INSERT; IN_LIST_UNION; GSYM ALL_MEM; GSYM EX_MEM; MEM_MAP]),2;
  (~(?(c:num). (c:num),0 IN (fns:num#num->bool))
   ==> (functions_term:term->num#num->bool) ((V:num->term) 0) SUBSET
       (fns:num#num->bool)) /\
  (!(f:num) (l:(term)list).
       (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
       (fns:num#num->bool) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (functions_term:term->num#num->bool) (t:term) SUBSET
            (fns:num#num->bool))
       (l:(term)list)
       ==> (functions_term:term->num#num->bool)
           ((Fn:num->(term)list->term) (f:num) (l:(term)list)) SUBSET
           (fns:num#num->bool)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_term; EMPTY_SUBSET]),3;
  !(t:term).
      (herbase:(num#num->bool)->term->bool) (fns:num#num->bool)
      (t:term)
      ==> (functions_term:term->num#num->bool) (t:term) SUBSET
          (fns:num#num->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC herbase_INDUCT),4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),5;
|miz}));;

let HERBASE_NONEMPTY = Miz3_inline.prove
 (`!fns. ?t. t IN herbase fns`,
  ("@binding:Logic/herbrand.ml:40:4:HERBASE_NONEMPTY:0", {miz|!(fns:num#num->bool).
    ?(t:term).
        (t:term) IN
        (herbase:(num#num->bool)->term->bool) (fns:num#num->bool) [1]
proof
  let fns be num#num->bool;
  ?(t:term).
      (t:term) = (V:num->term) 0 /\
      ~(?(c:num). (c:num),0 IN (fns:num#num->bool)) \/
      (?(f:num) (l:(term)list).
           (t:term) = (Fn:num->(term)list->term) (f:num) (l:(term)list) /\
           (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
           (fns:num#num->bool) /\
           (ALL:(term->bool)->(term)list->bool)
           ((herbase:(num#num->bool)->term->bool) (fns:num#num->bool))
           (l:(term)list)) [2] by MESON_TAC [ALL; LENGTH];
  ?(t:term).
      (herbase:(num#num->bool)->term->bool) (fns:num#num->bool)
      (t:term) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [herbase_CASES]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),3;
|miz}));;

let HERBRAND_NONEMPTY = Miz3_inline.prove
 (`!L M. herbrand L M ==> ~(Dom M = {})`,
  ("@binding:Logic/herbrand.ml:45:4:HERBRAND_NONEMPTY:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
    (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    ==> ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
          {}) [1]
proof
  !(L:(num#num->bool)#(num#num->bool)) (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
      (!(x:term).
           ((x:term) IN
            (Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))) =
           ((x:term) IN
            (herbase:(num#num->bool)->term->bool)
            ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
            (L:(num#num->bool)#(num#num->bool))))) /\
      (!(f:num).
           (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (f:num) =
           (Fn:num->(term)list->term) (f:num))
      ==> ~(!(x:term).
                ~((x:term) IN
                  (herbase:(num#num->bool)->term->bool)
                  ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                  (L:(num#num->bool)#(num#num->bool))))) [2]
    by REWRITE_TAC [NOT_FORALL_THM; HERBASE_NONEMPTY];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [herbrand; Dom_DEF; EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mappings between models and propositional valuations.                     *)
(* ------------------------------------------------------------------------- *)

let herbrand_of_prop = new_definition
  `herbrand_of_prop (L:((num#num)->bool)#((num#num)->bool)) (d:form->bool) =
   herbase(FST L),Fn,\p l. d(Atom p l)`;;

let PROP_OF_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!p l. prop_of_model (herbrand_of_prop L d) V (Atom p l) = d (Atom p l)`,
  ("@binding:Logic/herbrand.ml:58:4:PROP_OF_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
!(p:num) (l:(term)list).
    (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
    ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
        ((herbase:(num#num->bool)->term->bool)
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
         ((herbase:(num#num->bool)->term->bool)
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
             ((herbase:(num#num->bool)->term->bool)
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
                 ((herbase:(num#num->bool)->term->bool)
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
                  ((herbase:(num#num->bool)->term->bool)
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
               ((herbase:(num#num->bool)->term->bool)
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
                ((herbase:(num#num->bool)->term->bool)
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
                    ((herbase:(num#num->bool)->term->bool)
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
             ((herbase:(num#num->bool)->term->bool)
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
         ((herbase:(num#num->bool)->term->bool)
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
           ((herbase:(num#num->bool)->term->bool)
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
                ((herbase:(num#num->bool)->term->bool)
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
               ((herbase:(num#num->bool)->term->bool)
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
          ((herbase:(num#num->bool)->term->bool)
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
      ((herbase:(num#num->bool)->term->bool)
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
             ((herbase:(num#num->bool)->term->bool)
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
         ((herbase:(num#num->bool)->term->bool)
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
     ((herbase:(num#num->bool)->term->bool)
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
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prop_of_model; herbrand_of_prop; holds; Pred_DEF]),2;
|miz}));;

let HOLDS_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!p. qfree p ==> (holds (herbrand_of_prop L d) V p <=> pholds d p)`,
  ("@binding:Logic/herbrand.ml:71:4:HOLDS_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
!(p:form).
    (qfree:form->bool) (p:form)
    ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a0:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)) /\
      ((qfree:form->bool) (a1:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a1:form) =
           (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
      ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
      ==> ((pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           (a0:form)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (V:num->term))
         (a1:form) =
         (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
    ==> ((qfree:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
             (V:num->term))
             (a0:form) =
             (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form))
    ==> (qfree:form->bool) (a0:form) /\ (qfree:form->bool) (a1:form)
    ==> ((pholds:(form->bool)->form->bool)
         ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (V:num->term))
         (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
                  ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                   (L:(num#num->bool)#(num#num->bool))
                  (d:form->bool))
                 (V:num->term))
                 (a1:form) =
                 (pholds:(form->bool)->form->bool) (d:form->bool)
                 (a1:form) [4];
      assume (qfree:form->bool) (a0:form)
             ==> (pholds:(form->bool)->form->bool)
                 ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                  ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a0:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a0:form)) /\
       ((qfree:form->bool) (a1:form)
        ==> (pholds:(form->bool)->form->bool)
            ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
       ==> (qfree:form->bool) ((a0:form) --> (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (V:num->term))
            (a1:form) =
            (pholds:(form->bool)->form->bool) (d:form->bool) (a1:form))
       ==> (qfree:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (V:num->term))
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((!! :num->form->form) (a0:num) (a1:form))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pholds; qfree; PROP_OF_HERBRAND_OF_PROP]),2;
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (pholds:(form->bool)->form->bool)
          ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
          (V:num->term))
          (p:form) =
          (pholds:(form->bool)->form->bool) (d:form->bool) (p:form) [8]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),7;
  (qfree:form->bool) (p:form)
  ==> (pholds:(form->bool)->form->bool)
      ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
       ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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

let HOLDS_HERBRAND_OF_PROP_GENERAL = Miz3_inline.prove
 (`qfree p ==> (holds (herbrand_of_prop L d) v p <=> pholds d (formsubst v p))`,
  ("@binding:Logic/herbrand.ml:81:4:HOLDS_HERBRAND_OF_PROP_GENERAL:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d be form->bool;
parameter v be num->term;
parameter p be form;
(qfree:form->bool) (p:form)
==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
    ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool))
    (v:num->term)
    (p:form) =
    (pholds:(form->bool)->form->bool) (d:form->bool)
    ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [1]
proof
  !(a0:num) (a1:(term)list).
      (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
      ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
        ((herbase:(num#num->bool)->term->bool)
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
    ((herbase:(num#num->bool)->term->bool)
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
     ((herbase:(num#num->bool)->term->bool)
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
     ((herbase:(num#num->bool)->term->bool)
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
      ((herbase:(num#num->bool)->term->bool)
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
      ((herbase:(num#num->bool)->term->bool)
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
    ((herbase:(num#num->bool)->term->bool)
     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
     (L:(num#num->bool)#(num#num->bool))),
     (Fn:num->(term)list->term),
     (\(p:num) (l:(term)list).
          (d:form->bool)
          ((Atom:num->(term)list->form) (p:num) (l:(term)list))))
    (a0:num)
    ((MAP:(term->term)->(term)list->(term)list)
     ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
      ((herbase:(num#num->bool)->term->bool)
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
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [prop_of_model; herbrand_of_prop; holds]),9;
  !(a0:form) (a1:form).
      ((qfree:form->bool) (a0:form)
       ==> (pholds:(form->bool)->form->bool)
           ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           (a0:form)
           ==> (pholds:(form->bool)->form->bool)
               ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (v:num->term))
         (a1:form) =
         (pholds:(form->bool)->form->bool) (d:form->bool)
         ((formsubst:(num->term)->form->form) (v:num->term) (a1:form)))
    ==> ((qfree:form->bool) (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
         (v:num->term))
         (a0:form)
         ==> (pholds:(form->bool)->form->bool)
             ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
                  ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
                  ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
       ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
              (L:(num#num->bool)#(num#num->bool))
             (d:form->bool))
            (v:num->term))
            (a0:form)
            ==> (pholds:(form->bool)->form->bool)
                ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
                 ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
             ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
           (v:num->term))
           ((!! :num->form->form) (a0:num) (a1:form)) =
           (pholds:(form->bool)->form->bool) (d:form->bool)
           ((formsubst:(num->term)->form->form) (v:num->term)
           ((!! :num->form->form) (a0:num) (a1:form)))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [formsubst; pholds; qfree; PROP_OF_HERBRAND_OF_PROP]),15;
  !(p:form).
      (qfree:form->bool) (p:form)
      ==> (pholds:(form->bool)->form->bool)
          ((prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
       ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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

let HERBRAND_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!d. herbrand L (herbrand_of_prop L d)`,
  ("@binding:Logic/herbrand.ml:98:4:HERBRAND_HERBRAND_OF_PROP:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
!(d:form->bool).
    (herbrand:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool)) [1] by REWRITE_TAC [herbrand; herbrand_of_prop; Dom_DEF; Fun_DEF; FUN_EQ_THM];
|miz}));;

let INTERPRETATION_HERBRAND_OF_PROP = Miz3_inline.prove
 (`!L d. interpretation L (herbrand_of_prop L d)`,
  ("@binding:Logic/herbrand.ml:102:4:INTERPRETATION_HERBRAND_OF_PROP:0", {miz|!(L:(num#num->bool)#(num#num->bool)) (d:form->bool).
    (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
    (L:(num#num->bool)#(num#num->bool))
    ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
     (L:(num#num->bool)#(num#num->bool))
    (d:form->bool)) [1]
proof
  !(p1:num#num->bool) (f:num) (l:(term)list).
      (p1:num#num->bool)
      ((f:num),(LENGTH:(term)list->num) (l:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      ((herbase:(num#num->bool)->term->bool) (p1:num#num->bool))
      (l:(term)list)
      ==> (herbase:(num#num->bool)->term->bool) (p1:num#num->bool)
          ((Fn:num->(term)list->term) (f:num) (l:(term)list)) [2]
    by MESON_TAC [herbase_RULES; IN];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FORALL_PAIR_THM;
  interpretation;
  herbrand_of_prop;
  Fun_DEF;
  Dom_DEF;
  IN;
  ETA_AX]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Same thing for satisfiability.                                            *)
(* ------------------------------------------------------------------------- *)

let PSATISFIES_HERBRAND_INSTANCES = Miz3_inline.prove
 (`(!p. p IN s ==> qfree p) /\
   d psatisfies {formsubst v p | (!x. v x IN herbase(FST L)) /\ p IN s}
   ==> (herbrand_of_prop L d) satisfies s`,
  ("@binding:Logic/herbrand.ml:112:4:PSATISFIES_HERBRAND_INSTANCES:0", {miz|parameter L be (num#num->bool)#(num#num->bool);
parameter d s be form->bool;
(!(p:form). (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
(d:form->bool) psatisfies
{(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
(!(x:num).
     (v':num->term) (x:num) IN
     (herbase:(num#num->bool)->term->bool)
     ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
     (L:(num#num->bool)#(num#num->bool)))) /\
(p:form) IN (s:form->bool)}
==> (herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
    (L:(num#num->bool)#(num#num->bool))
    (d:form->bool) satisfies
    (s:form->bool) [1]
proof
  (!(p:form) (v:num->term) (p':form).
       ((!(x:num).
             (v:num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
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
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (v:num->term) /\
           (p:form) IN (s:form->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (L:(num#num->bool)#(num#num->bool))
               (d:form->bool))
               (v:num->term)
               (p:form)) [2]
  proof
    assume !(p:form) (v:num->term) (p':form).
               ((!(x:num).
                     (v:num->term) (x:num) IN
                     (herbase:(num#num->bool)->term->bool)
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
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         (L:(num#num->bool)#(num#num->bool))
        (d:form->bool))
        (v:num->term) /\
        (p:form) IN (s:form->bool)
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
               (herbase:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               (L:(num#num->bool)#(num#num->bool))))
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [6]
      proof
        assume (p:form) IN (s:form->bool) [7];
        assume !(x:num).
                   (v:num->term) (x:num) IN
                   (herbase:(num#num->bool)->term->bool)
                   ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                   (L:(num#num->bool)#(num#num->bool))) [8];
        (pholds:(form->bool)->form->bool) (d:form->bool)
        ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool))
            (v:num->term)
            (p:form) [9]
        proof
          assume (pholds:(form->bool)->form->bool) (d:form->bool)
                 ((formsubst:(num->term)->form->form) (v:num->term)
                 (p:form)) [10];
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HOLDS_HERBRAND_OF_PROP; QFREE_FORMSUBST]),4,8,7,10;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form)) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HOLDS_FORMSUBST]),4,8,7,10;
          !(x:num).
              (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (V:num->term)
              ((v:num->term) (x:num)) =
              (v:num->term) (x:num) [13]
          proof
            let x be num;
            (Fun:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->num->(term)list->term)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
             (L:(num#num->bool)#(num#num->bool))
            (d:form->bool)) =
            (Fn:num->(term)list->term) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [herbrand_of_prop; Fun_DEF]),4,8,7,10;
            !(t:term).
                (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
                ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                 (L:(num#num->bool)#(num#num->bool))
                (d:form->bool))
                (V:num->term)
                (t:term) =
                (t:term) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TERMVAL_TRIV),4,8,7,10,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(v:num->term) x"), (parse_term "t:term"))),4,8,7,10,15;
          (termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term) o
          (v:num->term) =
          (v:num->term) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; o_THM]),4,8,7,10,13;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term)) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,8,7,10,16;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form) =
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),4,8,7,10,17;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          ((termval:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->term->term)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (V:num->term) o
           (v:num->term))
          (p:form)
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (v:num->term)
              (p:form) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,8,7,10,18;
          (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (V:num->term)
          ((formsubst:(num->term)->form->form) (v:num->term) (p:form))
          ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
              ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (L:(num#num->bool)#(num#num->bool))
              (d:form->bool))
              (v:num->term)
              (p:form) [20] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "holds (herbrand_of_prop L d) V (formsubst v p) <=>\n                holds (herbrand_of_prop L d)\n                      (termval (herbrand_of_prop L d) V o v)\n                      p")
  SUBST1_TAC),4,8,7,10,12,19;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "holds (herbrand_of_prop L d) V (formsubst v p)")
  MP_TAC),4,8,7,10,11,20;
        (((!(x:num).
               (v:num->term) (x:num) IN
               (herbase:(num#num->bool)->term->bool)
               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
               (L:(num#num->bool)#(num#num->bool)))) /\
          (p:form) IN (s:form->bool)) /\
         (formsubst:(num->term)->form->form) (v:num->term) (p:form) =
         (formsubst:(num->term)->form->form) (v:num->term) (p:form)
         ==> (pholds:(form->bool)->form->bool) (d:form->bool)
             ((formsubst:(num->term)->form->form) (v:num->term)
             (p:form)))
        ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
            ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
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
           (herbase:(num#num->bool)->term->bool)
           ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
           (L:(num#num->bool)#(num#num->bool)))) /\
      (p:form) IN (s:form->bool)
      ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
          ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
           (L:(num#num->bool)#(num#num->bool))
          (d:form->bool))
          (v:num->term)
          (p:form) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [herbrand_of_prop; Dom_DEF; valuation]),4,3,22;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),4,3,5;
  (!(p:form).
       (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form)) /\
  (!(p:form) (v:num->term) (p':form).
       ((!(x:num).
             (v:num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             (L:(num#num->bool)#(num#num->bool)))) /\
        (p':form) IN (s:form->bool)) /\
       (p:form) =
       (formsubst:(num->term)->form->form) (v:num->term) (p':form)
       ==> (pholds:(form->bool)->form->bool) (d:form->bool) (p:form))
  ==> (!(v:num->term) (p:form).
           (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
           ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
            (L:(num#num->bool)#(num#num->bool))
           (d:form->bool))
           (v:num->term) /\
           (p:form) IN (s:form->bool)
           ==> (holds:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
               ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
                (L:(num#num->bool)#(num#num->bool))
               (d:form->bool))
               (v:num->term)
               (p:form)) [23] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; psatisfies; IN_ELIM_THM; LEFT_IMP_EXISTS_THM]),23;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the Herbrand theorem.                                               *)
(* ------------------------------------------------------------------------- *)

let SATISFIES_SUBSET = Miz3_inline.prove
 (`!M s t. s SUBSET t /\ M satisfies t ==> M satisfies s`,
  ("@binding:Logic/herbrand.ml:141:4:SATISFIES_SUBSET:0", {miz|!(M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) 
    (s:form->bool) (t:form->bool).
    (s:form->bool) SUBSET (t:form->bool) /\
    (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) satisfies
    (t:form->bool)
    ==> (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) satisfies
        (s:form->bool) [1]
proof
  !(M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)) 
      (s:form->bool) (t:form->bool).
      (!(x:form).
           (x:form) IN (s:form->bool) ==> (x:form) IN (t:form->bool)) /\
      (!(v:num->?202026) (p:form).
           (valuation:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->bool)
           (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
           (v:num->?202026) /\
           (p:form) IN (t:form->bool)
           ==> (holds:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->form->bool)
               (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
               (v:num->?202026)
               (p:form))
      ==> (!(v:num->?202026) (p:form).
               (valuation:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->bool)
               (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
               (v:num->?202026) /\
               (p:form) IN (s:form->bool)
               ==> (holds:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool)->(num->?202026)->form->bool)
                   (M:(?202026->bool)#(num->(?202026)list->?202026)#(num->(?202026)list->bool))
                   (v:num->?202026)
                   (p:form)) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; SUBSET]),2;
|miz}));;

let HERBASE_SUBSET_TERMS = Miz3_inline.prove
 (`!t. t IN herbase fns ==> t IN terms fns`,
  ("@binding:Logic/herbrand.ml:145:4:HERBASE_SUBSET_TERMS:0", {miz|parameter fns be num#num->bool;
!(t:term).
    (t:term) IN
    (herbase:(num#num->bool)->term->bool) (fns:num#num->bool)
    ==> (t:term) IN
        (terms:(num#num->bool)->term->bool) (fns:num#num->bool) [1]
proof
  (~(?(c:num). (c:num),0 IN (fns:num#num->bool))
   ==> (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
       ((V:num->term) 0)) /\
  (!(f:num) (l:(term)list).
       (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
       (fns:num#num->bool) /\
       (ALL:(term->bool)->(term)list->bool)
       ((terms:(num#num->bool)->term->bool) (fns:num#num->bool))
       (l:(term)list)
       ==> (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
           ((Fn:num->(term)list->term) (f:num) (l:(term)list))) [2]
    by REWRITE_TAC [terms_RULES];
  (~(?(c:num). (c:num),0 IN (fns:num#num->bool))
   ==> (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
       ((V:num->term) 0)) /\
  (!(f:num) (l:(term)list).
       (f:num),(LENGTH:(term)list->num) (l:(term)list) IN
       (fns:num#num->bool) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
            (t:term))
       (l:(term)list)
       ==> (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
           ((Fn:num->(term)list->term) (f:num) (l:(term)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2;
  !(t:term).
      (herbase:(num#num->bool)->term->bool) (fns:num#num->bool)
      (t:term)
      ==> (terms:(num#num->bool)->term->bool) (fns:num#num->bool)
          (t:term) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC herbase_INDUCT),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),4;
|miz}));;

let HERBRAND_THEOREM = Miz3_inline.prove
 (`!s. (!p. p IN s ==> qfree p)
       ==> ((?M:(term->bool)#(num->term list->term)#(num->term list->bool).
                 interpretation (language s) M /\ ~(Dom M = {}) /\
                 M satisfies s) <=>
            (?d. d psatisfies
                 {formsubst v p | (!x. v x IN herbase(functions s)) /\
                                  p IN s}))`,
  ("@binding:Logic/herbrand.ml:150:4:HERBRAND_THEOREM:0", {miz|!(s:form->bool).
    (!(p:form).
         (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form))
    ==> (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               {}) /\
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)) =
        (?(d:form->bool).
             (d:form->bool) psatisfies
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              (s:form->bool))) /\
                         (p:form) IN (s:form->bool)}) [1]
proof
  let s be form->bool;
  (!(p:form).
       (p:form) IN (s:form->bool) ==> (qfree:form->bool) (p:form))
  ==> (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
           (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
           ((language:(form->bool)->(num#num->bool)#(num#num->bool))
           (s:form->bool))
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
           ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
             {}) /\
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
           (s:form->bool)) =
      (?(d:form->bool).
           (d:form->bool) psatisfies
           {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
           (!(x:num).
                (v':num->term) (x:num) IN
                (herbase:(num#num->bool)->term->bool)
                ((functions:(form->bool)->num#num->bool)
                (s:form->bool))) /\
           (p:form) IN (s:form->bool)}) [2]
  proof
    assume !(p:form).
               (p:form) IN (s:form->bool)
               ==> (qfree:form->bool) (p:form) [3];
    !(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        (s:form->bool)
        ==> ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
              (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
              {})
        ==> (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
            ((language:(form->bool)->(num#num->bool)#(num#num->bool))
            (s:form->bool))
            (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        ==> (?(d:form->bool).
                 (d:form->bool) psatisfies
                 {(formsubst:(num->term)->form->form) (v':num->term)
                  (p:form) | (!(x:num).
                                  (v':num->term) (x:num) IN
                                  (herbase:(num#num->bool)->term->bool)
                                  ((functions:(form->bool)->num#num->bool)
                                  (s:form->bool))) /\
                             (p:form) IN (s:form->bool)}) [4]
    proof
      let M be (term->bool)#(num->(term)list->term)#(num->(term)list->bool);
      assume (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool) [5];
      assume ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               {}) [6];
      assume (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) [7];
      !(v:num->term).
          (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
          (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
          (v:num->term)
          ==> (?(d:form->bool).
                   (d:form->bool) psatisfies
                   {(formsubst:(num->term)->form->form) (v':num->term)
                    (p:form) | (!(x:num).
                                    (v':num->term) (x:num) IN
                                    (herbase:(num#num->bool)->term->bool)
                                    ((functions:(form->bool)->num#num->bool)
                                    (s:form->bool))) /\
                               (p:form) IN (s:form->bool)}) [8]
      proof
        let v be num->term;
        assume (valuation:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
               (v:num->term) [9];
        !(p:form).
            (p:form) IN
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             (s:form->bool))) /\
                        (p:form) IN (s:form->bool)}
            ==> (qfree:form->bool) (p:form) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; LEFT_IMP_EXISTS_THM; QFREE_FORMSUBST]),3,7,6,5,9;
        !(x:form).
            (?(v:num->term) (p:form).
                 ((!(x:num).
                       (v:num->term) (x:num) IN
                       (herbase:(num#num->bool)->term->bool)
                       ((functions:(form->bool)->num#num->bool)
                       (s:form->bool))) /\
                  (p:form) IN (s:form->bool)) /\
                 (x:form) =
                 (formsubst:(num->term)->form->form) (v:num->term)
                 (p:form))
            ==> (?(i:num->term) (p:form).
                     ((p:form) IN (s:form->bool) /\
                      (!(x:num).
                           (i:num->term) (x:num) IN
                           (terms:(num#num->bool)->term->bool)
                           ((functions:(form->bool)->num#num->bool)
                           (s:form->bool)))) /\
                     (x:form) =
                     (formsubst:(num->term)->form->form) (i:num->term)
                     (p:form)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [HERBASE_SUBSET_TERMS; SUBSET]),3,7,6,5,9;
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))) /\
        (p:form) IN (s:form->bool)} SUBSET
        {(formsubst:(num->term)->form->form) (i:num->term) (p:form) | 
        (p:form) IN (s:form->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))))} [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; language]),3,7,6,5,9,11;
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        {(formsubst:(num->term)->form->form) (i:num->term) (p:form) | 
        (p:form) IN (s:form->bool) /\
        (!(x:num).
             (i:num->term) (x:num) IN
             (terms:(num#num->bool)->term->bool)
             ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))))}
        ==> (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             (s:form->bool))) /\
                        (p:form) IN (s:form->bool)} [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] SATISFIES_SUBSET)),3,7,6,5,9,12;
        ((M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         {(formsubst:(num->term)->form->form) (i:num->term) (p:form) | 
         (p:form) IN (s:form->bool) /\
         (!(x:num).
              (i:num->term) (x:num) IN
              (terms:(num#num->bool)->term->bool)
              ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
              ((language:(form->bool)->(num#num->bool)#(num#num->bool))
              (s:form->bool))))}) =
        ((M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool))
        ==> (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             (s:form->bool))) /\
                        (p:form) IN (s:form->bool)} [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,9,13;
        (!(s':form->bool).
             ((M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
              {(formsubst:(num->term)->form->form) (i:num->term)
               (p:form) | (p:form) IN (s':form->bool) /\
                          (!(x:num).
                               (i:num->term) (x:num) IN
                               (terms:(num#num->bool)->term->bool)
                               ((FST:(num#num->bool)#(num#num->bool)->num#num->bool)
                               ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                               (s:form->bool))))}) =
             ((M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
              (s':form->bool)))
        ==> (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
            {(formsubst:(num->term)->form->form) (v':num->term)
             (p:form) | (!(x:num).
                             (v':num->term) (x:num) IN
                             (herbase:(num#num->bool)->term->bool)
                             ((functions:(form->bool)->num#num->bool)
                             (s:form->bool))) /\
                        (p:form) IN (s:form->bool)} [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:form->bool")))),3,7,6,5,9,14;
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))) /\
        (p:form) IN (s:form->bool)} [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SATISFIES_INSTANCES))),3,7,6,5,9,15;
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
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((IN) :term->(term->bool)->bool)
                             ((v' :num->term) (x :num)))
                            ((herbase :(num#num->bool)->term->bool)
                             ((functions :(form->bool)->num#num->bool)
                              (s :form->bool)))))))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((qfree :form->bool) (p :form))))))
         ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
           (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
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
                       ((herbase :(num#num->bool)->term->bool)
                        ((functions :(form->bool)->num#num->bool)
                         (s :form->bool)))))))
                   ((((IN) :form->(form->bool)->bool) (p :form))
                    (s :form->bool))))
                 (((formsubst :(num->term)->form->form)
                   (v' :num->term)) (p :form))))))))))) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,6,5,9,10,16;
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
                     ((((SETSPEC :form->bool->form->bool) (v :form))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((IN) :term->(term->bool)->bool)
                             ((v' :num->term) (x :num)))
                            ((herbase :(num#num->bool)->term->bool)
                             ((functions :(form->bool)->num#num->bool)
                              (s :form->bool)))))))
                        ((((IN) :form->(form->bool)->bool) (p :form))
                         (s :form->bool))))
                      (((formsubst :(num->term)->form->form)
                        (v' :num->term)) (p :form)))))))))))
             ((qfree :form->bool) (p :form))))))
         ((((/\) :bool->bool->bool)
           ((((satisfies) :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(form->bool)->bool)
             (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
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
                         ((herbase :(num#num->bool)->term->bool)
                          ((functions :(form->bool)->num#num->bool)
                           (s :form->bool)))))))
                     ((((IN) :form->(form->bool)->bool) (p :form))
                      (s :form->bool))))
                   (((formsubst :(num->term)->form->form)
                     (v' :num->term)) (p :form)))))))))))
          (((valuation :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->bool)
            (M :(term->bool)#(num->(term)list->term)#(num->(term)list->bool)))
           (v :num->term)))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,5,9,17;
        (prop_of_model:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->(num->term)->form->bool)
        (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
        (v:num->term) psatisfies
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))) /\
        (p:form) IN (s:form->bool)} [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SATISFIES_PSATISFIES),3,7,6,5,9,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "prop_of_model M (v:num->term)")),3,7,6,5,9,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "v:num->term")) (MATCH_MP VALUATION_EXISTS))),3,7,6,5,8;
    (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
         (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
         ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
           (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
           {}) /\
         (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
         (s:form->bool))
    ==> (?(d:form->bool).
             (d:form->bool) psatisfies
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              (s:form->bool))) /\
                         (p:form) IN (s:form->bool)}) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,4;
    !(d:form->bool).
        (d:form->bool) psatisfies
        {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
        (!(x:num).
             (v':num->term) (x:num) IN
             (herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))) /\
        (p:form) IN (s:form->bool)}
        ==> (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
                 (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
                 ((language:(form->bool)->(num#num->bool)#(num#num->bool))
                 (s:form->bool))
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
                 ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
                   (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
                   {}) /\
                 (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
                 (s:form->bool)) [21]
    proof
      let d be form->bool;
      assume (d:form->bool) psatisfies
             {(formsubst:(num->term)->form->form) (v':num->term)
              (p:form) | (!(x:num).
                              (v':num->term) (x:num) IN
                              (herbase:(num#num->bool)->term->bool)
                              ((functions:(form->bool)->num#num->bool)
                              (s:form->bool))) /\
                         (p:form) IN (s:form->bool)} [22];
      (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
      ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
      (d:form->bool)) [23]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [INTERPRETATION_HERBRAND_OF_PROP]),3,22;
      ~(!(x:term).
            ~(herbase:(num#num->bool)->term->bool)
             ((functions:(form->bool)->num#num->bool) (s:form->bool))
             (x:term)) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [herbase_RULES; ALL; LENGTH]),3,22;
      ~(!(x:term).
            ~((x:term) IN
              (herbase:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool)))) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN]),3,22,24;
      ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))
        (d:form->bool)) =
        {}) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [herbrand_of_prop; Dom_DEF; language; EXTENSION; NOT_IN_EMPTY]),3,22,25;
      (herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
      (d:form->bool) satisfies
      (s:form->bool) [27]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [PSATISFIES_HERBRAND_INSTANCES; language]),3,22;
      (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
      ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
       ((language:(form->bool)->(num#num->bool)#(num#num->bool))
       (s:form->bool))
      (d:form->bool)) /\
      ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
        ((herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
         ((language:(form->bool)->(num#num->bool)#(num#num->bool))
         (s:form->bool))
        (d:form->bool)) =
        {}) /\
      (herbrand_of_prop:(num#num->bool)#(num#num->bool)->(form->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool))
      ((language:(form->bool)->(num#num->bool)#(num#num->bool))
      (s:form->bool))
      (d:form->bool) satisfies
      (s:form->bool) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT CONJ_TAC),3,22,23,26,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "herbrand_of_prop (language s) d")),3,22,28;
    (?(d:form->bool).
         (d:form->bool) psatisfies
         {(formsubst:(num->term)->form->form) (v':num->term) (p:form) | 
         (!(x:num).
              (v':num->term) (x:num) IN
              (herbase:(num#num->bool)->term->bool)
              ((functions:(form->bool)->num#num->bool) (s:form->bool))) /\
         (p:form) IN (s:form->bool)})
    ==> (?(M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)).
             (interpretation:(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             ((language:(form->bool)->(num#num->bool)#(num#num->bool))
             (s:form->bool))
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) /\
             ~((Dom:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->term->bool)
               (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) =
               {}) /\
             (M:(term->bool)#(num->(term)list->term)#(num->(term)list->bool)) satisfies
             (s:form->bool)) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,21;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,20,29;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

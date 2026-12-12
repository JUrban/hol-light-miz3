(* ========================================================================= *)
(* Conversion to Skolem normal form.                                         *)
(* ========================================================================= *)

let HOLDS_EXISTS_LEMMA = Miz3_inline.prove
 (`!p t x M v preds:num#num->bool.
        interpretation (functions_term t,preds) M /\
        valuation(M) (v:num->A) /\
        holds M v (formsubst (valmod (x,t) V) p)
        ==> holds M v (??x p)`,
  ("@binding:Logic/skolem.ml:5:4:HOLDS_EXISTS_LEMMA:0", {miz|!p t x (M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) v preds. (interpretation (functions_term t,preds) M /\
valuation M v /\
holds M v (formsubst (valmod (x,t) V) p)
==> holds M v (?? x p))
proof
  let p be form;
  let t be term;
  let x be num;
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let v be num->A;
  let preds be num#num->bool;
  interpretation (functions_term t,preds) M /\
  valuation M v /\
  holds M (valmod (x,termval M v t) v) p
  ==> (exists a. a IN Dom M /\ holds M (valmod (x,a) v) p) [sufficient2]
  proof
    assume interpretation (functions_term t,preds) M /\
    valuation M v /\
    holds M (valmod (x,termval M v t) v) p [hyp];
    take termval M v t;
    exists any. interpretation (functions_term t,any) M /\ valuation M v [sufficient4]
    proof
      take preds;
    qed by ASM_REWRITE_TAC [], hyp;
    termval M v t IN Dom M [sufficient3] by MATCH_MP_TAC INTERPRETATION_TERMVAL, sufficient4;
  qed by ASM_REWRITE_TAC [], hyp, sufficient3;
  interpretation (functions_term t,preds) M /\
  valuation M v /\
  holds M (valmod (x,termval M v t) v) p
  ==> holds M v (?? x p) [sufficient] by REWRITE_TAC [HOLDS], sufficient2;
qed by REWRITE_TAC [HOLDS_FORMSUBST1], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* One-step Skolemization of ??x p using new function f.                     *)
(* ------------------------------------------------------------------------- *)

let Skolem1_DEF = new_definition
  `Skolem1 f x p =
     formsubst (valmod (x,Fn f (MAP V (list_of_set(FV(??x p))))) V) p`;;

let HOLDS_SKOLEM1 = Miz3_inline.prove
 (`!f x p.
     prenex(??x p) /\
     ~((f,CARD(FV(??x p))) IN functions_form(??x p))
     ==> prenex(Skolem1 f x p) /\
         (FV(Skolem1 f x p) = FV(??x p)) /\
         size(Skolem1 f x p) < size(??x p) /\
         (predicates_form (Skolem1 f x p) = predicates_form(??x p)) /\
         (functions_form(??x p) SUBSET functions_form (Skolem1 f x p)) /\
         (functions_form (Skolem1 f x p) SUBSET ((f,CARD(FV(??x p))) INSERT
                                  functions_form(??x p))) /\
         (!M. interpretation (language {p}) M /\
              ~(Dom(M) = EMPTY) /\
              (!v:num->A. valuation(M) v ==> holds M v (??x p))
              ==> ?M'. (Dom(M') = Dom(M)) /\
                       (Pred(M') = Pred(M)) /\
                       (!g zs. ~(g = f) \/ ~(LENGTH zs = CARD(FV(??x p)))
                               ==> (Fun(M') g zs = Fun(M) g zs)) /\
                       interpretation (language {(Skolem1 f x p)}) M' /\
                       (!v. valuation(M') v ==> holds M' v (Skolem1 f x p))) /\
         (!N. interpretation (language {(Skolem1 f x p)}) N /\
              ~(Dom(N) = EMPTY)
              ==> !v:num->A. valuation(N) (v:num->A) /\
                             holds N v (Skolem1 f x p) ==> holds N v (??x p))`,
  ("@binding:Logic/skolem.ml:25:4:HOLDS_SKOLEM1:0", {miz|!f x p.
    prenex (?? x p) /\
    ~(f,CARD (FV (?? x p)) IN functions_form (?? x p))
    ==> prenex (Skolem1 f x p) /\
        FV (Skolem1 f x p) = FV (?? x p) /\
        size (Skolem1 f x p) < size (?? x p) /\
        predicates_form (Skolem1 f x p) = predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET functions_form (Skolem1 f x p) /\
        functions_form (Skolem1 f x p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation (language {Skolem1 f x p}) M' /\
                      (!(v :num->A).
                       valuation M' v ==> holds M' v (Skolem1 f x p)))) /\
        (!N.
             interpretation (language {Skolem1 f x p}) N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\ holds N v (Skolem1 f x p)
                  ==> holds N v (?? x p))) [1]
proof
  let f x be num;
  let p be form;
  ~(f,CARD (FV (?? x p)) IN functions_form (?? x p))
  ==> prenex (?? x p)
  ==> prenex (Skolem1 f x p) /\
      FV (Skolem1 f x p) = FV (?? x p) /\
      size (Skolem1 f x p) < size (?? x p) /\
      predicates_form (Skolem1 f x p) = predicates_form (?? x p) /\
      functions_form (?? x p) SUBSET functions_form (Skolem1 f x p) /\
      functions_form (Skolem1 f x p) SUBSET
      (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
      (!M.
           interpretation (language {p}) M /\
           ~(Dom M = {}) /\
           (!(v :num->A). valuation M v ==> holds M v (?? x p))
           ==> (?M'.
                    Dom M' = Dom M /\
                    Pred M' = Pred M /\
                    (!g zs.
                         ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                         ==> Fun M' g zs = Fun M g zs) /\
                    interpretation (language {Skolem1 f x p}) M' /\
                    (!(v :num->A).
                     valuation M' v ==> holds M' v (Skolem1 f x p)))) /\
      (!N.
           interpretation (language {Skolem1 f x p}) N /\ ~(Dom N = {})
           ==> (!(v :num->A).
                valuation N v /\ holds N v (Skolem1 f x p)
                ==> holds N v (?? x p))) [2]
  proof
    assume ~(f,CARD (FV (?? x p)) IN functions_form (?? x p)) [3];
    assume prenex (?? x p) [4];
    x IN FV p
    ==> prenex (Skolem1 f x p) /\
    FV (Skolem1 f x p) = FV (?? x p) /\
    size (Skolem1 f x p) < size (?? x p) /\
    predicates_form (Skolem1 f x p) = predicates_form (?? x p) /\
    functions_form (?? x p) SUBSET functions_form (Skolem1 f x p) /\
    functions_form (Skolem1 f x p) SUBSET
    (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
    (!M.
    interpretation (language {p}) M /\
    ~(Dom M = {}) /\
    (!(v :num->A). valuation M v ==> holds M v (?? x p))
    ==> (?M'.
            Dom M' = Dom M /\
            Pred M' = Pred M /\
            (!g zs.
                 ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                 ==> Fun M' g zs = Fun M g zs) /\
            interpretation (language {Skolem1 f x p}) M' /\
            (!(v :num->A).
             valuation M' v ==> holds M' v (Skolem1 f x p)))) /\
    (!N.
    interpretation (language {Skolem1 f x p}) N /\ ~(Dom N = {})
    ==> (!(v :num->A).
        valuation N v /\ holds N v (Skolem1 f x p)
        ==> holds N v (?? x p))) [5]
    proof
      assume x IN FV p [6];
      x IN FV p
      ==> ~(f,CARD (FV (?? x p)) IN functions_form (?? x p))
      ==> prenex p
      ==> prenex (Skolem1 f x p) /\
          FV (Skolem1 f x p) = FV (?? x p) /\
          size (Skolem1 f x p) < size (?? x p) /\
          predicates_form (Skolem1 f x p) = predicates_form (?? x p) /\
          functions_form (?? x p) SUBSET functions_form (Skolem1 f x p) /\
          functions_form (Skolem1 f x p) SUBSET
          (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
          (!M.
               interpretation (language {p}) M /\
               ~(Dom M = {}) /\
               (!(v :num->A). valuation M v ==> holds M v (?? x p))
               ==> (?M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (!g zs.
                             ~(g = f) \/
                             ~(LENGTH zs = CARD (FV (?? x p)))
                             ==> Fun M' g zs = Fun M g zs) /\
                        interpretation (language {Skolem1 f x p}) M' /\
                        (!(v :num->A).
                         valuation M' v ==> holds M' v (Skolem1 f x p)))) /\
          (!N.
               interpretation (language {Skolem1 f x p}) N /\
               ~(Dom N = {})
               ==> (!(v :num->A).
                    valuation N v /\ holds N v (Skolem1 f x p)
                    ==> holds N v (?? x p))) [7]
      proof
        assume x IN FV p [8];
        assume ~(f,CARD (FV (?? x p)) IN functions_form (?? x p)) [9];
        assume prenex p [10];
        x IN FV p
        ==> (!x'.
                 (?y.
                      (y = x ==> y IN FV p /\ x' IN FV p /\ ~(x' = x)) /\
                      (~(y = x) ==> y IN FV p /\ x' = y)) =
                 (x' IN FV p /\ ~(x' = x))) [11]
          by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),10,9;
        x IN FV p
        ==> (!x'.
                 (?y.
                      (y = x ==> y IN FV p /\ x' IN FV (?? x p)) /\
                      (~(y = x) ==> y IN FV p /\ x' = y)) =
                 (x' IN FV (?? x p))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FV; Exists_DEF; Not_DEF; UNION_EMPTY; IN_DELETE]),10,9,11;
        !x'.
            (?y.
                 (y = x ==> y IN FV p /\ x' IN FV (?? x p)) /\
                 (~(y = x) ==> y IN FV p /\ x' = y)) =
            (x' IN FV (?? x p)) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "x IN FV p")),10,9,8,12;
        {x' | ?y.
                  (y = x ==> y IN FV p /\ x' IN FV (?? x p)) /\
                  (~(y = x) ==> y IN FV p /\ x' = y)} =
        FV (?? x p) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),10,9,8,13;
        {x' | ?y.
                  (y = x
                   ==> y IN FV p /\
                       x' IN
                       LIST_UNION
                       (MAP (\x. {x}) (list_of_set (FV (?? x p))))) /\
                  (~(y = x) ==> y IN FV p /\ x' = y)} =
        FV (?? x p) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"!l. LIST_UNION (MAP (\\\\x. {x}) l) = set_of_list l\"),\n      (then_\n         (then_ LIST_INDUCT_TAC\n            (ASM_REWRITE_TAC [set_of_list; LIST_UNION; MAP])) (SET_TAC []))) in\nlet lemma2 =\n  prove\n    ((parse_term\n        \"!s. FINITE(s) ==> (LIST_UNION (MAP (\\\\x. {x}) (list_of_set s)) = s)\"),\n      (then_ GEN_TAC (REWRITE_TAC [lemma1; SET_OF_LIST_OF_SET]))) in\nREWRITE_TAC [MATCH_MP lemma2 (SPEC (parse_term \"??x p\") FV_FINITE)]"),10,9,8,14;
        {x' | ?y.
                  (y = x
                   ==> y IN FV p /\
                       x' IN
                       LIST_UNION
                       (MAP (\x. FVT (V x))
                       (list_of_set (FV (?? x p))))) /\
                  (~(y = x) ==> y IN FV p /\ x' = y)} =
        FV (?? x p) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FVT]),10,9,8,15;
        {x' | ?y.
                  (y = x
                   ==> y IN FV p /\
                       x' IN
                       LIST_UNION
                       (MAP FVT (MAP V (list_of_set (FV (?? x p)))))) /\
                  (~(y = x) ==> y IN FV p /\ x' = y)} =
        FV (?? x p) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o; o_DEF]),10,9,8,16;
        {x' | ?y.
                  (y = x
                   ==> y IN FV p /\
                       x' IN
                       FVT (Fn f (MAP V (list_of_set (FV (?? x p)))))) /\
                  (~(y = x) ==> y IN FV p /\ x' IN FVT (V y))} =
        FV (?? x p) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FVT; NOT_IN_EMPTY; IN_INSERT]),10,9,8,17;
        {x' | ?y.
                  y IN FV p /\
                  x' IN
                  FVT
                  (if y = x
                   then Fn f (MAP V (list_of_set (FV (?? x p))))
                   else V y)} =
        FV (?? x p) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),10,9,8,18;
        {x' | ?y.
                  y IN FV p /\
                  x' IN
                  FVT
                  (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V
                  y)} =
        FV (?? x p) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),10,9,8,19;
        FV
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        FV (?? x p) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_FV]),10,9,8,20;
        predicates_form p = predicates_form (?? x p) [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [predicates_form; Exists_DEF; Not_DEF; UNION_EMPTY]),10,9,8;
        functions_form (?? x p) SUBSET
        functions_form p UNION
        functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [Exists_DEF; Not_DEF; functions_form; UNION_EMPTY; SUBSET_UNION]),10,9,8;
        LIST_UNION (MAP functions_term (MAP V [])) = {} [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LIST_UNION; MAP; functions_term]),10,9,8;
        !h t.
            LIST_UNION (MAP functions_term (MAP V t)) = {}
            ==> LIST_UNION (MAP functions_term (MAP V (CONS h t))) = {} [25]
        proof
          let h be num;
          let t be (num)list;
          assume LIST_UNION (MAP functions_term (MAP V t)) = {} [26];
          ({} :num#num->bool) UNION ({} :num#num->bool) =
          ({} :num#num->bool) [27]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),10,9,8,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LIST_UNION; MAP; functions_term]),10,9,8,26,27;
        !l. LIST_UNION (MAP functions_term (MAP V l)) = {} [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (LIST_INDUCT_TAC),10,9,8,24,25;
        FINITE (FV (?? x p)) [29]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FV_FINITE]),10,9,8;
        LENGTH (list_of_set (FV (?? x p))) = CARD (FV (?? x p)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LENGTH_LIST_OF_SET),10,9,8,29;
        functions_form p UNION
        {(f,CARD (FV (!! x (p --> False) --> False)))} SUBSET
        (f,CARD (FV (!! x (p --> False) --> False))) INSERT
        ((functions_form p UNION {}) UNION {}) [31]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [SUBSET; IN_INSERT; IN_UNION; NOT_IN_EMPTY; DISJ_ACI]),10,9,8;
        functions_form p UNION {(f,CARD (FV (?? x p)))} SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; functions_form]),10,9,8,31;
        functions_form p UNION {(f,LENGTH (list_of_set (FV (?? x p))))} SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [33] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "LENGTH(list_of_set(FV(??x p))) = CARD(FV(??x p))")
  SUBST1_TAC),10,9,8,30,32;
        functions_form p UNION
        {(f,LENGTH (MAP V (list_of_set (FV (?? x p)))))} SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH_MAP]),10,9,8,33;
        functions_form p UNION
        (f,LENGTH (MAP V (list_of_set (FV (?? x p))))) INSERT
        LIST_UNION
        (MAP functions_term (MAP V (list_of_set (FV (?? x p))))) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [35] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!l. LIST_UNION (MAP functions_term (MAP V l)) = EMPTY")
  (fun th -> REWRITE_TAC [th])),10,9,8,28,34;
        functions_form p UNION
        functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [functions_term]),10,9,8,35;
        (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         (!v. valuation M v ==> holds M v (?? x p))
         ==> ~(Dom M = {})
         ==> interpretation (language {p}) M
         ==> (?M'.
                  Dom M' = Dom M /\
                  Pred M' = Pred M /\
                  (!g zs.
                       ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                       ==> Fun M' g zs = Fun M g zs) /\
                  interpretation
                  (language
                  {formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                   p})
                  M' /\
                  (!v.
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) [37]
        proof
          let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
          assume !v. valuation M v ==> holds M v (?? x p) [38];
          assume ~(Dom M = {}) [39];
          assume interpretation (language {p}) M [40];
          !g zs.
              ~(g = f)
              ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             zs)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M g zs) =
                  Fun M g zs [41]
          proof
            let g be num;
            let zs be (A)list;
            assume ~(g = f) [42];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,38,42;
          !g zs.
              ~(LENGTH zs = CARD (FV (?? x p)))
              ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             zs)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M g zs) =
                  Fun M g zs [43]
          proof
            let g be num;
            let zs be (A)list;
            assume ~(LENGTH zs = CARD (FV (?? x p))) [44];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,38,44;
          !g zs.
              ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
              ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             zs)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M g zs) =
                  Fun M g zs [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),10,9,8,40,39,38,41,43;
          set_of_list (list_of_set (FV (?? x p))) = FV (?? x p) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SET_OF_LIST_OF_SET),10,9,8,40,39,38,29;
          FV (?? x p) = set_of_list (list_of_set (FV (?? x p))) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),10,9,8,40,39,38,46;
          (LIST_UNION (MAP FVT (MAP V [])) = set_of_list []) [48]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LIST_UNION; MAP; FVT; set_of_list]),10,9,8,40,39,38;
          !h t.
              LIST_UNION (MAP FVT (MAP V t)) = set_of_list t
              ==> LIST_UNION (MAP FVT (MAP V (CONS h t))) =
                  set_of_list (CONS h t) [49]
          proof
            let h be num;
            let t be (num)list;
            assume LIST_UNION (MAP FVT (MAP V t)) = set_of_list t [50];
            {h} UNION set_of_list t = h INSERT set_of_list t [51]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SET_TAC []),10,9,8,40,39,38,50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LIST_UNION; MAP; FVT; set_of_list]),10,9,8,40,39,38,50,51;
          !l. LIST_UNION (MAP FVT (MAP V l)) = set_of_list l [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),10,9,8,40,39,38,48,49;
          LIST_UNION (MAP FVT (MAP V (list_of_set (FV (?? x p))))) =
          set_of_list (list_of_set (FV (?? x p))) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "list_of_set(FV(??x p))"), (parse_term "l:num list"))),10,9,8,40,39,38,52;
          LIST_UNION (MAP FVT (MAP V (list_of_set (FV (?? x p))))) =
          FV (?? x p) [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FV(??x p) = set_of_list(list_of_set(FV(??x p)))")
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th])),10,9,8,40,39,38,47,53;
          !p'. UNIONS {functions_form q | q = p'} = functions_form p' [55]
          proof
            let p' be form;
            !x.
                (?t. (?q. q = p' /\ t = functions_form q) /\ x IN t) =
                (x IN functions_form p') [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),10,9,8,40,39,38;
            !x.
                (?t.
                     (?q.
                          q = p' /\
                          (!x. (x IN t) = (x IN functions_form q))) /\
                     x IN t) =
                (x IN functions_form p') [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXTENSION]),10,9,8,40,39,38,56;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNIONS; IN_ELIM_THM]),10,9,8,40,39,38,57;
          !p. UNIONS {functions_form q | q = p} = functions_form p [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),10,9,8,40,39,38,55;
          !fa.
              (fa IN functions_form p \/
               fa IN
               functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p)))))) =
              (fa = f,CARD (FV (?? x p)) \/ fa IN functions_form p) [59]
          proof
            let fa be num#num;
            LENGTH (MAP V (list_of_set (FV (?? x p)))) =
            CARD (FV (?? x p)) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH_MAP]),10,9,8,40,39,38,30;
            f,LENGTH (MAP V (list_of_set (FV (?? x p)))) =
            f,CARD (FV (?? x p)) [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),10,9,8,40,39,38,60;
            (fa = f,LENGTH (MAP V (list_of_set (FV (?? x p))))) =
            fa =
            f,CARD (FV (?? x p)) [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),10,9,8,40,39,38,61;
            (fa IN {(f,LENGTH (MAP V (list_of_set (FV (?? x p)))))}) =
            fa =
            f,CARD (FV (?? x p)) [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),10,9,8,40,39,38,62;
            (fa IN
             (f,LENGTH (MAP V (list_of_set (FV (?? x p))))) INSERT
             LIST_UNION
             (MAP functions_term (MAP V (list_of_set (FV (?? x p)))))) =
            fa =
            f,CARD (FV (?? x p)) [64] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!l. LIST_UNION (MAP functions_term (MAP V l)) = EMPTY")
  (fun th -> REWRITE_TAC [th])),10,9,8,40,39,38,28,63;
            (fa IN
             functions_term (Fn f (MAP V (list_of_set (FV (?? x p)))))) =
            fa =
            f,CARD (FV (?? x p)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions_term]),10,9,8,40,39,38,64;
            (fa IN functions_form p \/
             fa IN
             functions_term (Fn f (MAP V (list_of_set (FV (?? x p)))))) =
            (fa IN functions_form p \/ fa = f,CARD (FV (?? x p))) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),10,9,8,40,39,38,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [DISJ_SYM]),10,9,8,40,39,38,66;
          !x'.
              (x' IN functions_form p \/
               x' IN
               functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p)))))) =
              (x' = f,CARD (FV (?? x p)) \/ x' IN functions_form p) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "fa:num#num")),10,9,8,40,39,38,59;
          functions_form p UNION
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) =
          (f,CARD (FV (?? x p))) INSERT functions_form p [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; IN_UNION]),10,9,8,40,39,38,67;
          functions_form
          (formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
          p) =
          functions_form p UNION
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p)))))
          ==> functions_form
              (formsubst
               (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p) =
              (f,CARD (FV (?? x p))) INSERT functions_form p [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),10,9,8,40,39,38,68;
          functions_form
          (formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
          p) =
          functions_form p UNION
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p)))))
          ==> UNIONS
              {functions_form f' | f' =
                                   formsubst
                                   (valmod
                                    (x,
                                     Fn f
                                     (MAP V
                                     (list_of_set (FV (?? x p)))))
                                   V)
                                   p} =
              (f,CARD (FV (?? x p))) INSERT functions_form p [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. UNIONS {functions_form q | q = p } =\n                           functions_form p")
  (fun th -> REWRITE_TAC [th])),10,9,8,40,39,38,58,69;
          functions_form
          (formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
          p) =
          functions_form p UNION
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p)))))
          ==> functions
              {formsubst
               (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p} =
              (f,CARD (FV (?? x p))) INSERT functions_form p [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; IN_INSERT; NOT_IN_EMPTY]),10,9,8,40,39,38,70;
          (x IN FV p
           ==> functions_form
               (formsubst
                (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p) =
               functions_form p UNION
               functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p))))))
          ==> functions
              {formsubst
               (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p} =
              (f,CARD (FV (?? x p))) INSERT functions_form p [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FVT]),10,9,8,40,39,38,71;
          functions
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p} =
          (f,CARD (FV (?? x p))) INSERT functions_form p [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "x:num";
     parse_term "Fn f (MAP V (list_of_set(FV(??x p))))";
     parse_term "p:form"] FORMSUBST_FUNCTIONS_FORM_1)),10,9,8,40,39,38,72;
          !g l.
              g,LENGTH l IN
              (f,CARD (FV (?? x p))) INSERT functions_form p /\
              ALL (\x. x IN Dom M) l
              ==> (if g = f /\ LENGTH l = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             l)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M g l) IN
                  Dom M [74]
          proof
            let g be num;
            !zs.
                g,LENGTH zs IN
                (f,CARD (FV (?? x p))) INSERT functions_form p /\
                ALL (\x. x IN Dom M) zs
                ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                     then @a.
                              a IN Dom M /\
                              holds M
                              (valmod (x,a)
                              (ITLIST valmod
                               (MAP2 (\x a. x,a)
                                (list_of_set (FV (?? x p)))
                               zs)
                              (\z. @c. c IN Dom M)))
                              p
                     else Fun M g zs) IN
                    Dom M [75]
            proof
              let zs be (A)list;
              g = f /\ LENGTH zs = CARD (FV (?? x p))
              ==> (T \/ g,LENGTH zs IN functions_form p) /\
                  ALL (\x. x IN Dom M) zs
              ==> (@a.
                       a IN Dom M /\
                       holds M
                       (valmod (x,a)
                       (ITLIST valmod
                        (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                        zs)
                       (\z. @c. c IN Dom M)))
                       p) IN
                  Dom M [76]
              proof
                assume g = f /\ LENGTH zs = CARD (FV (?? x p)) [77];
                ALL (\x. x IN Dom M) zs
                ==> (@a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p) IN
                    Dom M [78]
                proof
                  assume ALL (\x. x IN Dom M) zs [79];
                  LENGTH (list_of_set (FV (?? x p))) = LENGTH zs [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,77,30;
                  !xs.
                      LENGTH xs = 0
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\(x :num) a. (x :num),a) xs [])
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [81]
                  proof
                    let xs be (num)list;
                    ?c. c IN Dom M [82]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),10,9,8,40,39,77;
                    (@c. c IN Dom M) IN Dom M [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),10,9,8,40,39,77,82;
                    !x'.
                        ITLIST valmod
                        (MAP2 (\x a. x,a) ([] :(num)list) [])
                        (\z. @c. c IN Dom M)
                        x' IN
                        Dom M [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP2; ITLIST]),10,9,8,40,39,77,83;
                    xs = []
                    ==> (!x'.
                             ITLIST valmod (MAP2 (\x a. x,a) xs [])
                             (\z. @c. c IN Dom M)
                             x' IN
                             Dom M) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),10,9,8,40,39,77,84;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH_EQ_NIL]),10,9,8,40,39,77,85;
                  !xs.
                      LENGTH xs = LENGTH ([] :(A)list)
                      ==> ALL (\x. x IN Dom M) ([] :(A)list)
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\(x :num). \a. x,a) xs
                               ([] :(A)list))
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [86]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; ITLIST; MAP2; LENGTH]),10,9,8,40,39,77,81;
                  !h t.
                      (!xs.
                           LENGTH xs = LENGTH t
                           ==> ALL (\x. x IN Dom M) t
                           ==> (!x'.
                                    ITLIST valmod
                                    (MAP2 (\(x :num) a. (x :num),a) xs
                                    t)
                                    (\z. @c. c IN Dom M)
                                    x' IN
                                    Dom M))
                      ==> (!xs.
                               LENGTH xs = LENGTH (CONS h t)
                               ==> ALL (\x. x IN Dom M) (CONS h t)
                               ==> (!x'.
                                        ITLIST valmod
                                        (MAP2 (\(x :num) a. (x :num),a)
                                         xs
                                        (CONS h t))
                                        (\z. @c. c IN Dom M)
                                        x' IN
                                        Dom M)) [87]
                  proof
                    let h be A;
                    let t be (A)list;
                    assume !xs.
                               LENGTH xs = LENGTH t
                               ==> ALL (\x. x IN Dom M) t
                               ==> (!x'.
                                        ITLIST valmod
                                        (MAP2 (\(x :num) a. (x :num),a)
                                         xs
                                        t)
                                        (\z. @c. c IN Dom M)
                                        x' IN
                                        Dom M) [88];
                    LENGTH ([] :(num)list) = SUC (LENGTH t)
                    ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                    ==> (!x'.
                             ITLIST valmod
                             (MAP2 (\x a. x,a) ([] :(num)list)
                             (CONS h t))
                             (\z. @c. c IN Dom M)
                             x' IN
                             Dom M) [89]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [LENGTH; NOT_SUC]),10,9,8,40,39,77,88;
                    !h' t'.
                        (LENGTH t' = SUC (LENGTH t)
                         ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                         ==> (!x'.
                                  ITLIST valmod
                                  (MAP2 (\(x :num) a. (x :num),a) t'
                                  (CONS h t))
                                  (\z. @c. c IN Dom M)
                                  x' IN
                                  Dom M))
                        ==> LENGTH (CONS h' t') = SUC (LENGTH t)
                        ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                        ==> (!x'.
                                 ITLIST valmod
                                 (MAP2 (\(x :num) a. (x :num),a)
                                  (CONS h' t')
                                 (CONS h t))
                                 (\z. @c. c IN Dom M)
                                 x' IN
                                 Dom M) [90]
                    proof
                      let h' be num;
                      let t' be (num)list;
                      assume LENGTH t' = SUC (LENGTH t)
                             ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                             ==> (!x'.
                                      ITLIST valmod
                                      (MAP2 (\x a. x,a) t' (CONS h t))
                                      (\z. @c. c IN Dom M)
                                      x' IN
                                      Dom M) [91];
                      h IN Dom M /\ ALL (\x. x IN Dom M) t
                      ==> (ALL (\x. x IN Dom M) t
                           ==> (!x'.
                                    ITLIST valmod
                                    (MAP2 (\x a. x,a) t' t)
                                    (\z. @c. c IN Dom M)
                                    x' IN
                                    Dom M))
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\x a. x,a) (CONS h' t')
                               (CONS h t))
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [92]
                      proof
                        assume h IN Dom M /\ ALL (\x. x IN Dom M) t [93];
                        (!x'.
                             ITLIST valmod (MAP2 (\x a. x,a) t' t)
                             (\z. @c. c IN Dom M)
                             x' IN
                             Dom M)
                        ==> (!x'.
                                 ITLIST valmod
                                 (MAP2 (\x a. x,a) (CONS h' t')
                                 (CONS h t))
                                 (\z. @c. c IN Dom M)
                                 x' IN
                                 Dom M) [94]
                        proof
                          assume !x'.
                                     ITLIST valmod
                                     (MAP2 (\x a. x,a) t' t)
                                     (\z. @c. c IN Dom M)
                                     x' IN
                                     Dom M [95];
                          !x'.
                              valmod (h',h)
                              (ITLIST valmod (MAP2 (\x a. x,a) t' t)
                              (\z. @c. c IN Dom M))
                              x' IN
                              Dom M [96]
                          proof
                            let x' be num;
                            x' = h' ==> h IN Dom M [97]
                            proof
                              assume x' = h' [98];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,77,88,91,93,95,98;
                            ~(x' = h')
                            ==> ITLIST valmod (MAP2 (\x a. x,a) t' t)
                                (\z. @c. c IN Dom M)
                                x' IN
                                Dom M [99]
                            proof
                              assume ~(x' = h') [100];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,77,88,91,93,95,100;
                            (if x' = h'
                             then h
                             else ITLIST valmod (MAP2 (\x a. x,a) t' t)
                                  (\z. @c. c IN Dom M)
                                  x') IN
                            Dom M [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,9,8,40,39,77,88,91,93,95,97,99;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),10,9,8,40,39,77,88,91,93,95,101;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP2; ITLIST]),10,9,8,40,39,77,88,91,93,95,96;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,77,88,91,93,94;
                      LENGTH t' = LENGTH t
                      ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\x a. x,a) (CONS h' t')
                               (CONS h t))
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [102]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (ANTE_RES_THEN MP_TAC th))),10,9,8,40,39,77,88,91,92;
                      SUC (LENGTH t') = SUC (LENGTH t)
                      ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\x a. x,a) (CONS h' t')
                               (CONS h t))
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [103]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUC_INJ]),10,9,8,40,39,77,88,91,102;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LENGTH; NOT_SUC]),10,9,8,40,39,77,88,91,103;
                    !xs.
                        LENGTH xs = SUC (LENGTH t)
                        ==> h IN Dom M /\ ALL (\x. x IN Dom M) t
                        ==> (!x'.
                                 ITLIST valmod
                                 (MAP2 (\(x :num) a. (x :num),a) xs
                                 (CONS h t))
                                 (\z. @c. c IN Dom M)
                                 x' IN
                                 Dom M) [104]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),10,9,8,40,39,77,88,89,90;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; ITLIST; MAP2; LENGTH]),10,9,8,40,39,77,88,104;
                  !zs xs.
                      LENGTH xs = LENGTH zs
                      ==> ALL (\x. x IN Dom M) zs
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\(x :num) a. (x :num),a) xs zs)
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),10,9,8,40,39,77,86,87;
                  !xs.
                      LENGTH xs = LENGTH zs
                      ==> ALL (\x. x IN Dom M) zs
                      ==> (!x'.
                               ITLIST valmod
                               (MAP2 (\(x :num) a. (x :num),a) xs zs)
                               (\z. @c. c IN Dom M)
                               x' IN
                               Dom M) [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "zs:A list"), (parse_term "zs:A list"))),10,9,8,40,39,77,105;
                  LENGTH (list_of_set (FV (?? x p))) = LENGTH zs
                  ==> ALL (\x. x IN Dom M) zs
                  ==> (!x'.
                           ITLIST valmod
                           (MAP2 (\x a. x,a)
                            (list_of_set (FV (?? x p)))
                           zs)
                           (\z. @c. c IN Dom M)
                           x' IN
                           Dom M) [107]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "list_of_set(FV(??x p))"), (parse_term "xs:num list"))),10,9,8,40,39,77,106;
                  ALL (\x. x IN Dom M) zs
                  ==> (!x'.
                           ITLIST valmod
                           (MAP2 (\x a. x,a)
                            (list_of_set (FV (?? x p)))
                           zs)
                           (\z. @c. c IN Dom M)
                           x' IN
                           Dom M) [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "LENGTH(list_of_set(FV(??x p))) = LENGTH (zs:A list)") MP_TAC),10,9,8,40,39,77,80,107;
                  !x'.
                      ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p))) zs)
                      (\z. @c. c IN Dom M)
                      x' IN
                      Dom M [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (\\x:A. x IN Dom M) zs")),10,9,8,40,39,77,79,108;
                  valuation M
                  (ITLIST valmod
                   (MAP2 (\x a. x,a) (list_of_set (FV (?? x p))) zs)
                  (\z. @c. c IN Dom M)) [110]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),10,9,8,40,39,77,79,109;
                  (!v.
                       valuation M v
                       ==> (?a.
                                a IN Dom M /\
                                holds M (valmod (x,a) v) p))
                  ==> (?a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [111]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),10,9,8,40,39,77,79,110;
                  (!v. valuation M v ==> holds M v (?? x p))
                  ==> (?a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [112]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),10,9,8,40,39,77,79,111;
                  ?a.
                      a IN Dom M /\
                      holds M
                      (valmod (x,a)
                      (ITLIST valmod
                       (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                       zs)
                      (\z. @c. c IN Dom M)))
                      p [113]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!v. valuation M v ==> holds M (v:num->A) (??x p)")),10,9,8,40,39,38,77,79,112;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "?a:A. a IN Dom M /\\\n                            holds M (valmod (x,a)\n                             (ITLIST valmod (MAP2 (\\x a. x,a)\n                               (list_of_set (FV (?? x p))) zs)\n                                  (\\z. @c. c IN Dom(M)))) p")
  (fun th -> REWRITE_TAC [SELECT_RULE th])),10,9,8,40,39,38,77,79,113;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,38,77,78;
              ~(g = f /\ LENGTH zs = CARD (FV (?? x p)))
              ==> (F \/ g,LENGTH zs IN functions_form p) /\
                  ALL (\x. x IN Dom M) zs
              ==> Fun M g zs IN Dom M [114]
              proof
                assume ~(g = f /\ LENGTH zs = CARD (FV (?? x p))) [115];
                ~(g = f /\ LENGTH zs = CARD (FV (?? x p)))
                ==> (!v. valuation M v ==> holds M v (?? x p))
                ==> ~(Dom M = {})
                ==> (!f l.
                         f,LENGTH l IN functions {p} /\
                         ALL (\x. x IN Dom M) l
                         ==> Fun M f l IN Dom M)
                ==> g,LENGTH zs IN functions_form p /\
                    ALL (\x. x IN Dom M) zs
                ==> Fun M g zs IN Dom M [116]
                proof
                  assume ~(g = f /\ LENGTH zs = CARD (FV (?? x p))) [117];
                  assume !v. valuation M v ==> holds M v (?? x p) [118];
                  assume ~(Dom M = {}) [119];
                  assume !f l.
                             f,LENGTH l IN functions {p} /\
                             ALL (\x. x IN Dom M) l
                             ==> Fun M f l IN Dom M [120];
                  ALL (\x. x IN Dom M) zs
                  ==> g,LENGTH zs IN functions_form p
                  ==> Fun M g zs IN Dom M [121]
                  proof
                    assume ALL (\x. x IN Dom M) zs [122];
                    assume g,LENGTH zs IN functions_form p [123];
                    !p'.
                        UNIONS {functions_form q | q = p'} =
                        functions_form p' [124]
                    proof
                      let p' be form;
                      !x.
                          (?t.
                               (?q. q = p' /\ t = functions_form q) /\
                               x IN t) =
                          (x IN functions_form p') [125]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),10,9,8,120,119,118,117,123,122;
                      !x.
                          (?t.
                               (?q.
                                    q = p' /\
                                    (!x.
                                         (x IN t) =
                                         (x IN functions_form q))) /\
                               x IN t) =
                          (x IN functions_form p') [126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXTENSION]),10,9,8,120,119,118,117,123,122,125;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNIONS; IN_ELIM_THM]),10,9,8,120,119,118,117,123,122,126;
                    !p.
                        UNIONS {functions_form q | q = p} =
                        functions_form p [127]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),10,9,8,120,119,118,117,123,122,124;
                    g,LENGTH zs IN UNIONS {functions_form f | f = p} [128] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!p. UNIONS {functions_form q | q = p } =\n                           functions_form p")
  (fun th -> ASM_REWRITE_TAC [th])),10,9,8,120,119,118,117,123,122,127;
                    g,LENGTH zs IN functions {p} [129]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; IN_INSERT; NOT_IN_EMPTY]),10,9,8,120,119,118,117,123,122,128;
                    g,LENGTH zs IN functions {p} /\
                    ALL (\x. x IN Dom M) zs [130]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,120,119,118,117,123,122,129;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),10,9,8,120,119,118,117,123,122,130;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),10,9,8,120,119,118,117,121;
                g,LENGTH zs IN functions_form p /\
                ALL (\x. x IN Dom M) zs
                ==> Fun M g zs IN Dom M [131]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [interpretation; language])),10,9,8,40,39,38,115,116;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,38,115,131;
              (g = f /\ LENGTH zs = CARD (FV (?? x p)) \/
               g,LENGTH zs IN functions_form p) /\
              ALL (\x. x IN Dom M) zs
              ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             zs)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M g zs) IN
                  Dom M [132]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,9,8,40,39,38,76,114;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; PAIR_EQ]),10,9,8,40,39,38,132;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "zs:A list")),10,9,8,40,39,38,75;
          !f' l.
              f',LENGTH l IN
              (f,CARD (FV (?? x p))) INSERT functions_form p /\
              ALL (\x. x IN Dom M) l
              ==> (if f' = f /\ LENGTH l = CARD (FV (?? x p))
                   then @a.
                            a IN Dom M /\
                            holds M
                            (valmod (x,a)
                            (ITLIST valmod
                             (MAP2 (\x a. x,a)
                              (list_of_set (FV (?? x p)))
                             l)
                            (\z. @c. c IN Dom M)))
                            p
                   else Fun M f' l) IN
                  Dom M [133]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "g:num")),10,9,8,40,39,38,74;
          !f' l.
              f',LENGTH l IN
              (f,CARD (FV (?? x p))) INSERT functions_form p /\
              ALL
              (\x'.
                   x' IN
                   Dom
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M))
              l
              ==> Fun
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  f'
                  l IN
                  Dom
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M) [134]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF]),10,9,8,40,39,38,133;
          !f' l.
              f',LENGTH l IN
              functions
              {formsubst
               (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p} /\
              ALL
              (\x'.
                   x' IN
                   Dom
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M))
              l
              ==> Fun
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  f'
                  l IN
                  Dom
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M) [135] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "functions\n         {(formsubst(valmod (x,Fn f (MAP V (list_of_set(FV(??x p))))) V) p)}\n        = ((f,CARD(FV(??x p))) INSERT functions_form p)")
  SUBST1_TAC),10,9,8,40,39,38,73,134;
          interpretation
          (language
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p})
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) [136]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language; interpretation]),10,9,8,40,39,38,135;
          !v.
              valuation
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              v
              ==> holds
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  (valmod
                   (x,
                    termval
                    (Dom M,
                     (\g zs.
                          if g = f /\ LENGTH zs = CARD (FV (?? x p))
                          then @a.
                                   a IN Dom M /\
                                   holds M
                                   (valmod (x,a)
                                   (ITLIST valmod
                                    (MAP2 (\x a. x,a)
                                     (list_of_set (FV (?? x p)))
                                    zs)
                                   (\z. @c. c IN Dom M)))
                                   p
                          else Fun M g zs),
                     Pred M)
                    v
                    (Fn f (MAP V (list_of_set (FV (?? x p))))))
                  v)
                  p [137]
          proof
            let v be num->A;
            valuation
            (Dom M,
             (\g zs.
                  if g = f /\ LENGTH zs = CARD (FV (?? x p))
                  then @a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p
                  else Fun M g zs),
             Pred M)
            v
            ==> holds
                (Dom M,
                 (\g zs.
                      if g = f /\ LENGTH zs = CARD (FV (?? x p))
                      then @a.
                               a IN Dom M /\
                               holds M
                               (valmod (x,a)
                               (ITLIST valmod
                                (MAP2 (\x a. x,a)
                                 (list_of_set (FV (?? x p)))
                                zs)
                               (\z. @c. c IN Dom M)))
                               p
                      else Fun M g zs),
                 Pred M)
                (valmod
                 (x,
                  termval
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  v
                  (Fn f (MAP V (list_of_set (FV (?? x p))))))
                v)
                p [138]
            proof
              assume valuation
                     (Dom M,
                      (\g zs.
                           if g = f /\ LENGTH zs = CARD (FV (?? x p))
                           then @a.
                                    a IN Dom M /\
                                    holds M
                                    (valmod (x,a)
                                    (ITLIST valmod
                                     (MAP2 (\x a. x,a)
                                      (list_of_set (FV (?? x p)))
                                     zs)
                                    (\z. @c. c IN Dom M)))
                                    p
                           else Fun M g zs),
                      Pred M)
                     v [139];
              !a.
                  holds M
                  (valmod (x,a)
                  (ITLIST valmod
                   (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                   (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                  (\z. @c. c IN Dom M)))
                  p =
                  holds M (valmod (x,a) v) p [140]
              proof
                let a be A;
                !z.
                    z IN FV p
                    ==> valmod (x,a)
                        (ITLIST valmod
                         (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                         (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                        (\z. @c. c IN Dom M))
                        z =
                        valmod (x,a) v z [141]
                proof
                  let z be num;
                  z IN FV p
                  ==> valmod (x,a)
                      (ITLIST valmod
                       (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                       (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                      (\z. @c. c IN Dom M))
                      z =
                      valmod (x,a) v z [142]
                  proof
                    assume z IN FV p [143];
                    z = x
                    ==> (if z = x
                         then a
                         else ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              (MAP (\y. v y)
                              (list_of_set (FV (?? x p)))))
                              (\z. @c. c IN Dom M)
                              z) =
                        (if z = x then a else v z) [144]
                    proof
                      assume z = x [145];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,38,139,143,145;
                    ~(z = x)
                    ==> (if z = x
                         then a
                         else ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              (MAP (\y. v y)
                              (list_of_set (FV (?? x p)))))
                              (\z. @c. c IN Dom M)
                              z) =
                        (if z = x then a else v z) [146]
                    proof
                      assume ~(z = x) [147];
                      z IN FV (?? x p) [148]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [Exists_DEF; Not_DEF; FV; IN_DELETE; IN_UNION; NOT_IN_EMPTY]),10,9,8,40,39,38,139,143,147;
                      MEM z (list_of_set (FV (?? x p))) [149]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "z IN FV(??x p)")
  (fun th -> MESON_TAC [th; MEM_LIST_OF_SET; FV_FINITE])),10,9,8,40,39,38,139,143,147,148;
                      MEM z []
                      ==> ITLIST valmod
                          (MAP2 (\x a. x,a) [] (MAP (\y. v y) []))
                          (\z. @c. c IN Dom M)
                          z =
                          v z [150]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MEM]),10,9,8,40,39,38,139,143,147;
                      !h t.
                          (MEM z t
                           ==> ITLIST valmod
                               (MAP2 (\x a. x,a) t (MAP (\y. v y) t))
                               (\z. @c. c IN Dom M)
                               z =
                               v z)
                          ==> MEM z (CONS h t)
                          ==> ITLIST valmod
                              (MAP2 (\x a. x,a) (CONS h t)
                              (MAP (\y. v y) (CONS h t)))
                              (\z. @c. c IN Dom M)
                              z =
                              v z [151]
                      proof
                        let h be num;
                        let t be (num)list;
                        assume MEM z t
                               ==> ITLIST valmod
                                   (MAP2 (\x a. x,a) t
                                   (MAP (\y. v y) t))
                                   (\z. @c. c IN Dom M)
                                   z =
                                   v z [152];
                        z = h ==> T \/ MEM z t ==> v h = v z [153]
                        proof
                          assume z = h [154];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,38,139,143,147,152,154;
                        ~(z = h)
                        ==> F \/ MEM z t
                        ==> ITLIST valmod
                            (MAP2 (\x a. x,a) t (MAP (\y. v y) t))
                            (\z. @c. c IN Dom M)
                            z =
                            v z [155]
                        proof
                          assume ~(z = h) [156];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),10,9,8,40,39,38,139,143,147,152,156;
                        z = h \/ MEM z t
                        ==> (if z = h
                             then v h
                             else ITLIST valmod
                                  (MAP2 (\x a. x,a) t
                                  (MAP (\y. v y) t))
                                  (\z. @c. c IN Dom M)
                                  z) =
                            v z [157]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,9,8,40,39,38,139,143,147,152,153,155;
                        z = h \/ MEM z t
                        ==> ITLIST valmod
                            (MAP2 (\x a. x,a) (CONS h t)
                            (MAP (\y. v y) (CONS h t)))
                            (\z. @c. c IN Dom M)
                            z =
                            v z [158]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ITLIST; MAP2; MAP; valmod]),10,9,8,40,39,38,139,143,147,152,157;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEM]),10,9,8,40,39,38,139,143,147,152,158;
                      !l.
                          MEM z l
                          ==> ITLIST valmod
                              (MAP2 (\x a. x,a) l (MAP (\y. v y) l))
                              (\z. @c. c IN Dom M)
                              z =
                              v z [159]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),10,9,8,40,39,38,139,143,147,150,151;
                      MEM z (list_of_set (FV (?? x p)))
                      ==> ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                          (\z. @c. c IN Dom M)
                          z =
                          v z [160]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "list_of_set(FV(??x p))"), (parse_term "l:num list"))),10,9,8,40,39,38,139,143,147,159;
                      ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                      (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                      (\z. @c. c IN Dom M)
                      z =
                      v z [161]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MEM z (list_of_set (FV (??x p)))") MP_TAC),10,9,8,40,39,38,139,143,147,149,160;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,38,139,143,147,161;
                    (if z = x
                     then a
                     else ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                          (\z. @c. c IN Dom M)
                          z) =
                    (if z = x then a else v z) [162]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "z:num = x")),10,9,8,40,39,38,139,143,144,146;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),10,9,8,40,39,38,139,143,162;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,40,39,38,139,142;
                !x'.
                    x' IN FV p
                    ==> valmod (x,a)
                        (ITLIST valmod
                         (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                         (MAP (\y. v y) (list_of_set (FV (?? x p)))))
                        (\z. @c. c IN Dom M))
                        x' =
                        valmod (x,a) v x' [163]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:num")),10,9,8,40,39,38,139,141;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),10,9,8,40,39,38,139,163;
              (!x'. v x' IN Dom M)
              ==> (!v. (!x. v x IN Dom M) ==> holds M v (?? x p))
              ==> valuation M v [164]
              proof
                assume !x'. v x' IN Dom M [165];
                assume !v. (!x. v x IN Dom M) ==> holds M v (?? x p) [166];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [valuation]),10,9,8,40,39,166,165;
              valuation M v [167]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation; Dom_DEF])),10,9,8,40,39,38,139,164;
              ?a. a IN Dom M /\ holds M (valmod (x,a) v) p [168]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [HOLDS]))),10,9,8,40,39,38,139,167;
              (@a. a IN Dom M /\ holds M (valmod (x,a) v) p) IN Dom M /\
              holds M
              (valmod
               (x,(@a. a IN Dom M /\ holds M (valmod (x,a) v) p))
              v)
              p [169]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),10,9,8,40,39,38,139,168;
              holds M
              (valmod
               (x,(@a. a IN Dom M /\ holds M (valmod (x,a) v) p))
              v)
              p [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "(@a:A. a IN Dom M /\\ holds M (valmod (x,a) v) p) IN Dom(M) /\\\n        holds M (valmod (x,(@a. a IN Dom M /\\ holds M (valmod (x,a) v) p)) v) p")
  ((o) ACCEPT_TAC CONJUNCT2)),10,9,8,40,39,38,139,169;
              holds M
              (valmod
               (x,
                (@a.
                     a IN Dom M /\
                     holds M
                     (valmod (x,a)
                     (ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                      (MAP (\x'. v x') (list_of_set (FV (?? x p)))))
                     (\z. @c. c IN Dom M)))
                     p))
              v)
              p [171] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!a. holds M (valmod (x,a)\n                         (ITLIST valmod\n                            (MAP2 (\\x a. x,a) (list_of_set (FV (??x p)))\n                                     (MAP (\\y. v y) (list_of_set(FV(??x p)))))\n                  (\\z. @c. c IN Dom(M)))) p = holds M (valmod (x,a:A) v) p")
  (fun th -> REWRITE_TAC [th])),10,9,8,40,39,38,139,140,170;
              !f' zs.
                  f',LENGTH zs IN functions_form p
                  ==> Fun M f' zs =
                      (if f' = f /\ LENGTH zs = CARD (FV (?? x p))
                       then @a.
                                a IN Dom M /\
                                holds M
                                (valmod (x,a)
                                (ITLIST valmod
                                 (MAP2 (\x a. x,a)
                                  (list_of_set (FV (?? x p)))
                                 zs)
                                (\z. @c. c IN Dom M)))
                                p
                       else Fun M f' zs) [172]
              proof
                let f' be num;
                let zs be (A)list;
                assume f',LENGTH zs IN functions_form p [173];
                f' = f /\ LENGTH zs = CARD (FV (?? x p))
                ==> Fun M f' zs =
                    (@a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p) [174]
                proof
                  assume f' = f /\ LENGTH zs = CARD (FV (?? x p)) [175];
                  ~(f,CARD (FV (!! x (p --> False) --> False)) IN
                    functions_form p)
                  ==> f,CARD (FV (!! x (p --> False) --> False)) IN
                      functions_form p
                  ==> Fun M f zs =
                      (@a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set
                             (FV (!! x (p --> False) --> False)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [176]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (DISCH_THEN (fun th -> REWRITE_TAC [th])),10,8,40,39,38,139,175;
                  ~(f,CARD (FV (?? x p)) IN functions_form (?? x p))
                  ==> f,CARD (FV (?? x p)) IN functions_form p
                  ==> Fun M f zs =
                      (@a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [177]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Exists_DEF; functions_form; Not_DEF; UNION_EMPTY]),10,8,40,39,38,139,175,176;
                  f,CARD (FV (?? x p)) IN functions_form p
                  ==> Fun M f zs =
                      (@a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [178]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(f,CARD (FV (?? x p)) IN functions_form (?? x p))")),10,9,8,40,39,38,139,175,177;
                  f',LENGTH zs IN functions_form p
                  ==> Fun M f' zs =
                      (@a.
                           a IN Dom M /\
                           holds M
                           (valmod (x,a)
                           (ITLIST valmod
                            (MAP2 (\x a. x,a)
                             (list_of_set (FV (?? x p)))
                            zs)
                           (\z. @c. c IN Dom M)))
                           p) [179]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,40,39,38,139,175,178;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(f',LENGTH (zs:A list)) IN functions_form p")),10,9,8,40,39,38,139,173,175,179;
                ~(f' = f /\ LENGTH zs = CARD (FV (?? x p)))
                ==> Fun M f' zs = Fun M f' zs [180]
                proof
                  assume ~(f' = f /\ LENGTH zs = CARD (FV (?? x p))) [181];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),10,9,8,40,39,38,139,173,181;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),10,9,8,40,39,38,139,173,174,180;
              holds M
              (valmod
               (x,
                (@a.
                     a IN Dom M /\
                     holds M
                     (valmod (x,a)
                     (ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                      (MAP (\x'. v x') (list_of_set (FV (?? x p)))))
                     (\z. @c. c IN Dom M)))
                     p))
              v)
              p /\
              (!f' zs.
                   f',LENGTH zs IN functions_form p
                   ==> Fun M f' zs =
                       (if f' = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M f' zs)) [182]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,40,39,38,139,171,172;
              holds M
              (valmod
               (x,
                (@a.
                     a IN Dom M /\
                     holds M
                     (valmod (x,a)
                     (ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                      (MAP (\x'. v x') (list_of_set (FV (?? x p)))))
                     (\z. @c. c IN Dom M)))
                     p))
              v)
              p /\
              Dom M =
              Dom
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M) /\
              (!P zs.
                   Pred M P zs =
                   Pred
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M)
                   P
                   zs) /\
              (!f' zs.
                   f',LENGTH zs IN functions_form p
                   ==> Fun M f' zs =
                       Fun
                       (Dom M,
                        (\g zs.
                             if g = f /\ LENGTH zs = CARD (FV (?? x p))
                             then @a.
                                      a IN Dom M /\
                                      holds M
                                      (valmod (x,a)
                                      (ITLIST valmod
                                       (MAP2 (\x a. x,a)
                                        (list_of_set (FV (?? x p)))
                                       zs)
                                      (\z. @c. c IN Dom M)))
                                      p
                             else Fun M g zs),
                        Pred M)
                       f'
                       zs) [183]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Pred_DEF; Fun_DEF]),10,9,8,40,39,38,139,182;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                (@a.
                     a IN Dom M /\
                     holds M
                     (valmod (x,a)
                     (ITLIST valmod
                      (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                      (MAP (\x'. v x') (list_of_set (FV (?? x p)))))
                     (\z. @c. c IN Dom M)))
                     p))
              v)
              p [184]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma3 =\n  prove\n    ((parse_term\n        \"holds M v p /\\\\\\n     (Dom M = Dom M') /\\\\\\n     (!P zs. Pred M P zs = Pred M' P zs) /\\\\\\n     (!f zs.\\n          f,LENGTH zs IN functions_form p ==> (Fun M f zs = Fun M' f zs))\\n     ==> holds M' v p\"),\n      (then_\n         (then_ (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))\n            (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLDS_FUNCTIONS))))\n         (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma3"),10,9,8,40,39,38,139,183;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                (if CARD (FV (?? x p)) = CARD (FV (?? x p))
                 then @a.
                          a IN Dom M /\
                          holds M
                          (valmod (x,a)
                          (ITLIST valmod
                           (MAP2 (\x a. x,a)
                            (list_of_set (FV (?? x p)))
                           (MAP (\x'. v x')
                           (list_of_set (FV (?? x p)))))
                          (\z. @c. c IN Dom M)))
                          p
                 else Fun M f
                      (MAP (\x'. v x') (list_of_set (FV (?? x p))))))
              v)
              p [185]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),10,9,8,40,39,38,139,184;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                (if LENGTH (list_of_set (FV (?? x p))) =
                    CARD (FV (?? x p))
                 then @a.
                          a IN Dom M /\
                          holds M
                          (valmod (x,a)
                          (ITLIST valmod
                           (MAP2 (\x a. x,a)
                            (list_of_set (FV (?? x p)))
                           (MAP (\x'. v x')
                           (list_of_set (FV (?? x p)))))
                          (\z. @c. c IN Dom M)))
                          p
                 else Fun M f
                      (MAP (\x'. v x') (list_of_set (FV (?? x p))))))
              v)
              p [186] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "LENGTH(list_of_set(FV(??x p))) = CARD(FV (??x p))")
  SUBST1_TAC),10,9,8,40,39,38,139,30,185;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                Fun
                (Dom M,
                 (\g zs.
                      if g = f /\ LENGTH zs = CARD (FV (?? x p))
                      then @a.
                               a IN Dom M /\
                               holds M
                               (valmod (x,a)
                               (ITLIST valmod
                                (MAP2 (\x a. x,a)
                                 (list_of_set (FV (?? x p)))
                                zs)
                               (\z. @c. c IN Dom M)))
                               p
                      else Fun M g zs),
                 Pred M)
                f
                (MAP (\x'. v x') (list_of_set (FV (?? x p)))))
              v)
              p [187]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF; LENGTH_MAP]),10,9,8,40,39,38,139,186;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                Fun
                (Dom M,
                 (\g zs.
                      if g = f /\ LENGTH zs = CARD (FV (?? x p))
                      then @a.
                               a IN Dom M /\
                               holds M
                               (valmod (x,a)
                               (ITLIST valmod
                                (MAP2 (\x a. x,a)
                                 (list_of_set (FV (?? x p)))
                                zs)
                               (\z. @c. c IN Dom M)))
                               p
                      else Fun M g zs),
                 Pred M)
                f
                (MAP
                 (termval
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  v o
                  V)
                (list_of_set (FV (?? x p)))))
              v)
              p [188]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; termval]),10,9,8,40,39,38,139,187;
              holds
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              (valmod
               (x,
                Fun
                (Dom M,
                 (\g zs.
                      if g = f /\ LENGTH zs = CARD (FV (?? x p))
                      then @a.
                               a IN Dom M /\
                               holds M
                               (valmod (x,a)
                               (ITLIST valmod
                                (MAP2 (\x a. x,a)
                                 (list_of_set (FV (?? x p)))
                                zs)
                               (\z. @c. c IN Dom M)))
                               p
                      else Fun M g zs),
                 Pred M)
                f
                (MAP
                 (termval
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                 v)
                (MAP V (list_of_set (FV (?? x p))))))
              v)
              p [189]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),10,9,8,40,39,38,139,188;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),10,9,8,40,39,38,139,189;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),10,9,8,40,39,38,138;
          !v.
              valuation
              (Dom M,
               (\g zs.
                    if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs),
               Pred M)
              v
              ==> holds
                  (Dom M,
                   (\g zs.
                        if g = f /\ LENGTH zs = CARD (FV (?? x p))
                        then @a.
                                 a IN Dom M /\
                                 holds M
                                 (valmod (x,a)
                                 (ITLIST valmod
                                  (MAP2 (\x a. x,a)
                                   (list_of_set (FV (?? x p)))
                                  zs)
                                 (\z. @c. c IN Dom M)))
                                 p
                        else Fun M g zs),
                   Pred M)
                  v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p) [190]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_FORMSUBST1]),10,9,8,40,39,38,137;
          interpretation
          (language
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p})
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) /\
          (!v.
               valuation
               (Dom M,
                (\g zs.
                     if g = f /\ LENGTH zs = CARD (FV (?? x p))
                     then @a.
                              a IN Dom M /\
                              holds M
                              (valmod (x,a)
                              (ITLIST valmod
                               (MAP2 (\x a. x,a)
                                (list_of_set (FV (?? x p)))
                               zs)
                              (\z. @c. c IN Dom M)))
                              p
                     else Fun M g zs),
                Pred M)
               v
               ==> holds
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M)
                   v
                   (formsubst
                    (valmod
                     (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                    V)
                   p)) [191]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,40,39,38,136,190;
          (!g zs.
               ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
               ==> (if g = f /\ LENGTH zs = CARD (FV (?? x p))
                    then @a.
                             a IN Dom M /\
                             holds M
                             (valmod (x,a)
                             (ITLIST valmod
                              (MAP2 (\x a. x,a)
                               (list_of_set (FV (?? x p)))
                              zs)
                             (\z. @c. c IN Dom M)))
                             p
                    else Fun M g zs) =
                   Fun M g zs) /\
          interpretation
          (language
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p})
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) /\
          (!v.
               valuation
               (Dom M,
                (\g zs.
                     if g = f /\ LENGTH zs = CARD (FV (?? x p))
                     then @a.
                              a IN Dom M /\
                              holds M
                              (valmod (x,a)
                              (ITLIST valmod
                               (MAP2 (\x a. x,a)
                                (list_of_set (FV (?? x p)))
                               zs)
                              (\z. @c. c IN Dom M)))
                              p
                     else Fun M g zs),
                Pred M)
               v
               ==> holds
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M)
                   v
                   (formsubst
                    (valmod
                     (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                    V)
                   p)) [192]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),10,9,8,40,39,38,45,191;
          Dom
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) =
          Dom M /\
          Pred
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) =
          Pred M /\
          (!g zs.
               ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
               ==> Fun
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M)
                   g
                   zs =
                   Fun M g zs) /\
          interpretation
          (language
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p})
          (Dom M,
           (\g zs.
                if g = f /\ LENGTH zs = CARD (FV (?? x p))
                then @a.
                         a IN Dom M /\
                         holds M
                         (valmod (x,a)
                         (ITLIST valmod
                          (MAP2 (\x a. x,a) (list_of_set (FV (?? x p)))
                          zs)
                         (\z. @c. c IN Dom M)))
                         p
                else Fun M g zs),
           Pred M) /\
          (!v.
               valuation
               (Dom M,
                (\g zs.
                     if g = f /\ LENGTH zs = CARD (FV (?? x p))
                     then @a.
                              a IN Dom M /\
                              holds M
                              (valmod (x,a)
                              (ITLIST valmod
                               (MAP2 (\x a. x,a)
                                (list_of_set (FV (?? x p)))
                               zs)
                              (\z. @c. c IN Dom M)))
                              p
                     else Fun M g zs),
                Pred M)
               v
               ==> holds
                   (Dom M,
                    (\g zs.
                         if g = f /\ LENGTH zs = CARD (FV (?? x p))
                         then @a.
                                  a IN Dom M /\
                                  holds M
                                  (valmod (x,a)
                                  (ITLIST valmod
                                   (MAP2 (\x a. x,a)
                                    (list_of_set (FV (?? x p)))
                                   zs)
                                  (\z. @c. c IN Dom M)))
                                  p
                         else Fun M g zs),
                    Pred M)
                   v
                   (formsubst
                    (valmod
                     (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                    V)
                   p)) [193]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [Dom_DEF; Pred_DEF; Fun_DEF]),10,9,8,40,39,38,192;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "Dom(M):A->bool,\n                 (\\g zs. if (g = f) /\\ (LENGTH zs = CARD(FV(??x p)))\n                         then @a. a IN Dom(M) /\\\n                                  holds M\n                                   (valmod (x,a)\n                                      (ITLIST valmod\n                                              (MAP2 (\\x a. (x,a))\n                                                    (list_of_set(FV(??x p)))\n                                                    zs)\n                                              (\\z. @c. c IN Dom(M)))) p\n                         else Fun(M) g zs),\n                Pred(M)")),10,9,8,40,39,38,193;
        (!(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         !v.
             holds N v
             (formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
             p)
             ==> valuation N v
             ==> ~(Dom N = {})
             ==> interpretation
                 (language
                 {formsubst
                  (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                  V)
                  p})
                 N
             ==> holds N v (?? x p)) [194]
        proof
          let N be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
          let v be num->A;
          assume holds N v
                 (formsubst
                  (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                  V)
                 p) [195];
          assume valuation N v [196];
          assume ~(Dom N = {}) [197];
          assume interpretation
                 (language
                 {formsubst
                  (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                  V)
                  p})
                 N [198];
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) SUBSET
          functions_form p UNION
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) [199]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUBSET_UNION]),10,9,8,197,196,195;
          functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) SUBSET
          functions_form
          (formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
          p) [200]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FORMSUBST_FUNCTIONS_FORM_1 th])),10,9,8,197,196,195,199;
          interpretation
          (functions_form
           (formsubst
            (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p),
           predicates_form
           (formsubst
            (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p))
          N
          ==> interpretation
              (functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p))))),
               predicates_form
               (formsubst
                (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p))
              N [201]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),10,9,8,197,196,195,200;
          interpretation
          (language
          {formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p})
          N
          ==> interpretation
              (functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p))))),
               predicates_form
               (formsubst
                (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
               p))
              N [202]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LANGUAGE_1]),10,9,8,197,196,195,201;
          interpretation
          (functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))),
           predicates_form
           (formsubst
            (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p))
          N [203]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation\n       (language\n       (formsubst (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)\n        p INSERT\n        EMPTY))\n       (N:(A->bool)#((num->((A)list->A))#(num->((A)list->bool))))")),10,9,8,198,197,196,195,202;
          interpretation
          (functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))),
           predicates_form
           (formsubst
            (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
           p))
          N /\
          valuation N v /\
          holds N v
          (formsubst
           (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
          p) [204]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,8,198,197,196,195,203;
          ?preds.
              interpretation
              (functions_term
               (Fn f (MAP V (list_of_set (FV (?? x p))))),
               preds)
              N /\
              valuation N v /\
              holds N v
              (formsubst
               (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p) [205]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "predicates_form (formsubst\n           (valmod (x,Fn f (MAP V (list_of_set(FV(??x p))))) V) p)")),10,9,8,198,197,196,195,204;
          ?t preds.
              interpretation (functions_term t,preds) N /\
              valuation N v /\
              holds N v (formsubst (valmod (x,t) V) p) [206]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn f (MAP V (list_of_set (FV (?? x p))))")),10,9,8,198,197,196,195,205;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_EXISTS_LEMMA),10,9,8,198,197,196,195,206;
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [207]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),10,9,8,37,194;
        functions_form p UNION
        functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [208]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,36,207;
        functions_form (?? x p) SUBSET
        functions_form p UNION
        functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) /\
        functions_form p UNION
        functions_term (Fn f (MAP V (list_of_set (FV (?? x p))))) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [209]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,23,208;
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [210]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FORMSUBST_FUNCTIONS_FORM_1 th])),10,9,8,209;
        predicates_form p = predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [211]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,22,210;
        predicates_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [212]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORMSUBST_PREDICATES]),10,9,8,211;
        FV
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        FV (?? x p) /\
        predicates_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [213]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,9,8,21,212;
        FV
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        FV (?? x p) /\
        size
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) <
        size (?? x p) /\
        predicates_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [214]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [SIZE_FORMSUBST; SIZE; ARITH_RULE (parse_term "x < 3 + x")]),10,9,8,213;
        prenex
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        FV
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        FV (?? x p) /\
        size
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) <
        size (?? x p) /\
        predicates_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) =
        predicates_form (?? x p) /\
        functions_form (?? x p) SUBSET
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) /\
        functions_form
        (formsubst
         (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
        p) SUBSET
        (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v (?? x p))
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(g = f) \/
                           ~(LENGTH zs = CARD (FV (?? x p)))
                           ==> Fun M' g zs = Fun M g zs) /\
                      interpretation
                      (language
                      {formsubst
                       (valmod
                        (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                       V)
                       p})
                      M' /\
                      (!(v :num->A).
                       valuation M' v
                       ==> holds M' v
                           (formsubst
                            (valmod
                             (x,
                              Fn f (MAP V (list_of_set (FV (?? x p)))))
                            V)
                           p)))) /\
        (!N.
             interpretation
             (language
             {formsubst
              (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
              p})
             N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\
                  holds N v
                  (formsubst
                   (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p)))))
                   V)
                  p)
                  ==> holds N v (?? x p))) [215]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX_FORMSUBST]),10,9,8,214;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Skolem1_DEF]),10,9,8,215;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [PRENEX])),4,3,6,7;
    ~(x IN FV p)
    ==> prenex (Skolem1 f x p) /\
    FV (Skolem1 f x p) = FV (?? x p) /\
    size (Skolem1 f x p) < size (?? x p) /\
    predicates_form (Skolem1 f x p) = predicates_form (?? x p) /\
    functions_form (?? x p) SUBSET functions_form (Skolem1 f x p) /\
    functions_form (Skolem1 f x p) SUBSET
    (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
    (!M.
    interpretation (language {p}) M /\
    ~(Dom M = {}) /\
    (!(v :num->A). valuation M v ==> holds M v (?? x p))
    ==> (?M'.
            Dom M' = Dom M /\
            Pred M' = Pred M /\
            (!g zs.
                 ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                 ==> Fun M' g zs = Fun M g zs) /\
            interpretation (language {Skolem1 f x p}) M' /\
            (!(v :num->A).
             valuation M' v ==> holds M' v (Skolem1 f x p)))) /\
    (!N.
    interpretation (language {Skolem1 f x p}) N /\ ~(Dom N = {})
    ==> (!(v :num->A).
        valuation N v /\ holds N v (Skolem1 f x p)
        ==> holds N v (?? x p))) [216]
    proof
      assume ~(x IN FV p) [217];
      !x'.
          x' IN FV p
          ==> valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V x' =
              V x' [218]
      proof
        let x' be num;
        x' = x
        ==> x' IN FV p
        ==> Fn f (MAP V (list_of_set (FV (?? x p)))) = V x' [219]
        proof
          assume x' = x [220];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,217,220;
        ~(x' = x) ==> x' IN FV p ==> V x' = V x' [221]
        proof
          assume ~(x' = x) [222];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,217,222;
        x' IN FV p
        ==> (if x' = x
             then Fn f (MAP V (list_of_set (FV (?? x p))))
             else V x') =
            V x' [223]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,3,217,219,221;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valmod]),4,3,217,223;
      formsubst (valmod (x,Fn f (MAP V (list_of_set (FV (?? x p))))) V)
      p =
      formsubst V p [224]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FORMSUBST_VALUATION),4,3,217,218;
      Skolem1 f x p = formsubst V p [225]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Skolem1_DEF]),4,3,217,224;
      Skolem1 f x p = p [226]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM FORMSUBST_TRIV]),4,3,217,225;
      ~(x IN FV p)
      ==> ~(f,CARD (FV (?? x p)) IN functions_form (?? x p))
      ==> prenex p
      ==> prenex p [227]
      proof
        assume ~(x IN FV p) [228];
        assume ~(f,CARD (FV (?? x p)) IN functions_form (?? x p)) [229];
        assume prenex p [230];
      qed by ACCEPT_TAC,230;
      prenex p [231]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [PRENEX])),4,3,217,227;
      ~(x IN FV p) ==> (!x'. (x' IN FV p) = (x' IN FV p /\ ~(x' = x))) [232]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
      ~(x IN FV p) ==> FV p = FV (?? x p) [233]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [FV; Exists_DEF; Not_DEF; EXTENSION; IN_UNION; IN_DELETE; NOT_IN_EMPTY]),4,3,232;
      FV p = FV (?? x p) [234]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FV(p))")),4,3,217,233;
      size p < 3 + size p [235]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,217;
      size p < size (?? x p) [236]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SIZE]),4,3,217,235;
      predicates_form p = predicates_form (?? x p) [237]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [Exists_DEF; Not_DEF; predicates_form; UNION_EMPTY]),4,3,217;
      functions_form (?? x p) SUBSET functions_form p [238]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [Exists_DEF; Not_DEF; functions_form; UNION_EMPTY; SUBSET_REFL]),4,3,217;
      functions_form p SUBSET
      (f,CARD (FV (!! x (p --> False) --> False))) INSERT
      functions_form p [239]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),4,3,217;
      functions_form p SUBSET
      (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) [240]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Exists_DEF; Not_DEF; functions_form; UNION_EMPTY]),4,3,217,239;
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       (!v. valuation M v ==> holds M v (?? x p))
       ==> ~(Dom M = {})
       ==> interpretation (language {p}) M
       ==> (?M'.
                Dom M' = Dom M /\
                Pred M' = Pred M /\
                (!g zs.
                     ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                     ==> Fun M' g zs = Fun M g zs) /\
                interpretation (language {p}) M' /\
                (!v. valuation M' v ==> holds M' v p))) [241]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        assume !v. valuation M v ==> holds M v (?? x p) [242];
        assume ~(Dom M = {}) [243];
        assume interpretation (language {p}) M [244];
        !v. valuation M v ==> holds M v p [245]
        proof
          let v be num->A;
          !a. holds M (valmod (x,a) v) p ==> holds M v p [246]
          proof
            let a be A;
            ~(x IN FV p)
            ==> (!x'.
                     (x' = x ==> x' IN FV p ==> a = v x') /\
                     (~(x' = x) ==> x' IN FV p ==> v x' = v x')) [247]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),4,3,244,243,242;
            ~(x IN FV p)
            ==> (!x'.
                     x' IN FV p ==> (if x' = x then a else v x') = v x') [248]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),4,3,244,243,242,247;
            !x'. x' IN FV p ==> (if x' = x then a else v x') = v x' [249]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FV(p))")),4,3,217,244,243,242,248;
            !x'. x' IN FV p ==> valmod (x,a) v x' = v x' [250]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,3,217,244,243,242,249;
            holds M (valmod (x,a) v) p = holds M v p [251]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),4,3,217,244,243,242,250;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,217,244,243,242,251;
          (?a. a IN Dom M /\ holds M (valmod (x,a) v) p)
          ==> holds M v p [252]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN ((o) MP_TAC CONJUNCT2))),4,3,217,244,243,242,246;
          holds M v (?? x p) ==> holds M v p [253]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),4,3,217,244,243,242,252;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,217,244,243,242,253;
        Dom M = Dom M /\
        Pred M = Pred M /\
        (!g zs.
             ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
             ==> Fun M g zs = Fun M g zs) /\
        interpretation (language {p}) M /\
        (!v. valuation M v ==> holds M v p) [254]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,217,244,243,242,245;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) ((o) ((o) ((o) ((o) EXISTS_TAC rand) rand) lhand) snd) dest_exists)
     snd)),4,3,217,244,243,242,254;
      (!(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       !v.
           holds N v p
           ==> valuation N v
           ==> ~(Dom N = {})
           ==> interpretation (language {p}) N
           ==> holds N v (?? x p)) [255]
      proof
        let N be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        let v be num->A;
        assume holds N v p [256];
        assume valuation N v [257];
        assume ~(Dom N = {}) [258];
        assume interpretation (language {p}) N [259];
        !a. a IN Dom N ==> holds N v (?? x p) [260]
        proof
          let a be A;
          assume a IN Dom N [261];
          ~(x IN FV p)
          ==> (!x'.
                   (x' = x ==> x' IN FV p ==> v x' = a) /\
                   (~(x' = x) ==> x' IN FV p ==> v x' = v x')) [262]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,259,258,257,261;
          ~(x IN FV p)
          ==> (!x'. x' IN FV p ==> v x' = (if x' = x then a else v x')) [263]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV)),4,3,259,258,257,261,262;
          !x'. x' IN FV p ==> v x' = (if x' = x then a else v x') [264]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(x IN FV(p))")),4,3,217,259,258,257,261,263;
          !x'. x' IN FV p ==> v x' = valmod (x,a) v x' [265]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valmod]),4,3,217,259,258,257,261,264;
          holds N v p = holds N (valmod (x,a) v) p [266]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_VALUATION),4,3,217,259,258,257,261,265;
          holds N v p ==> holds N (valmod (x,a) v) p [267]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,217,259,258,257,261,266;
          holds N (valmod (x,a) v) p [268]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds N (v:num->A) p")),4,3,217,259,258,257,256,261,267;
          a IN Dom N /\ holds N (valmod (x,a) v) p [269]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,217,259,258,257,256,261,268;
          ?a. a IN Dom N /\ holds N (valmod (x,a) v) p [270]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),4,3,217,259,258,257,256,261,269;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),4,3,217,259,258,257,256,261,270;
        (?x. x IN Dom N) ==> holds N v (?? x p) [271]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),4,3,217,259,258,257,256,260;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),4,3,217,259,258,257,256,271;
      prenex p /\
      FV p = FV (?? x p) /\
      size p < size (?? x p) /\
      predicates_form p = predicates_form (?? x p) /\
      functions_form (?? x p) SUBSET functions_form p /\
      functions_form p SUBSET
      (f,CARD (FV (?? x p))) INSERT functions_form (?? x p) /\
      (!M.
           interpretation (language {p}) M /\
           ~(Dom M = {}) /\
           (!(v :num->A). valuation M v ==> holds M v (?? x p))
           ==> (?M'.
                    Dom M' = Dom M /\
                    Pred M' = Pred M /\
                    (!g zs.
                         ~(g = f) \/ ~(LENGTH zs = CARD (FV (?? x p)))
                         ==> Fun M' g zs = Fun M g zs) /\
                    interpretation (language {p}) M' /\
                    (!(v :num->A). valuation M' v ==> holds M' v p))) /\
      (!N.
           interpretation (language {p}) N /\ ~(Dom N = {})
           ==> (!(v :num->A).
                valuation N v /\ holds N v p ==> holds N v (?? x p))) [272]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 8 (REPEAT STRIP_TAC),4,3,217,231,234,236,237,238,240,241,255;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "Skolem1 f x p = p") SUBST1_TAC),4,3,217,226,272;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "x IN FV(p)")),4,3,5,216;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Multiple Skolemization of a prenex formula.                               *)
(* ------------------------------------------------------------------------- *)

let Skolems_EXISTENCE = Miz3_inline.prove
 (`!J. ?Skolems. !r.
    Skolems r = \k. PPAT (\x q. !!x (Skolems q k))
                         (\x q. Skolems (Skolem1 (NUMPAIR J k) x q) (SUC k))
                         (\p. p) r`,
  ("@binding:Logic/skolem.ml:300:4:Skolems_EXISTENCE:0", {miz|!J.
    ?Skolems.
        !r.
            Skolems r =
            (\k.
                 PPAT (\x q. !! x (Skolems q k))
                 (\x q. Skolems (Skolem1 (NUMPAIR J k) x q) (SUC k))
                 (\p. p)
                 r) [1]
proof
  let J be num;
  !Skolems' g r.
      (!z. size z < size r ==> Skolems' z = g z)
      ==> (\k.
               PPAT (\x q. !! x (Skolems' q k))
               (\x q. Skolems' (Skolem1 (NUMPAIR J k) x q) (SUC k))
               (\p. p)
               r) =
          (\k.
               PPAT (\x q. !! x (g q k))
               (\x q. g (Skolem1 (NUMPAIR J k) x q) (SUC k))
               (\p. p)
               r) [2]
  proof
    let Skolems' g be form->num->form;
    let r be form;
    assume !z. size z < size r ==> Skolems' z = g z [3];
    !k.
    (if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p)
    (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) k)
     else if ?x p. r = ?? x p
     then Skolems'
         (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC k)
     else r) =
    (if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p) (g (@p. r = !! (@x. ?p. r = !! x p) p) k)
     else if ?x p. r = ?? x p
     then g
         (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC k)
     else r) [4]
    proof
      let k be num;
      (?x p. r = !! x p)
      ==> (if ?x p. r = !! x p
           then !! (@x. ?p. r = !! x p)
                (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) k)
           else if ?x p. r = ?? x p
                then Skolems'
                     (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                     (@p. r = ?? (@x. ?p. r = ?? x p) p))
                     (SUC k)
                else r) =
          (if ?x p. r = !! x p
           then !! (@x. ?p. r = !! x p)
                (g (@p. r = !! (@x. ?p. r = !! x p) p) k)
           else if ?x p. r = ?? x p
                then g
                     (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                     (@p. r = ?? (@x. ?p. r = ?? x p) p))
                     (SUC k)
                else r) [5]
      proof
        assume ?x p. r = !! x p [6];
        !x p.
            (!z. size z < size (!! x p) ==> Skolems' z = g z)
            ==> !! (@x'. ?p'. !! x p = !! x' p')
                (Skolems'
                 (@p'. !! x p = !! (@x'. ?p'. !! x p = !! x' p') p')
                k) =
                !! (@x'. ?p'. !! x p = !! x' p')
                (g (@p'. !! x p = !! (@x'. ?p'. !! x p = !! x' p') p')
                k) [7]
        proof
          let x be num;
          let p be form;
          assume !z. size z < size (!! x p) ==> Skolems' z = g z [8];
          size p < 1 + size p [9] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),8;
          size p < size (!! x p) [10]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [size]),8,9;
          Skolems' p = g p [11]
            by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MATCH_MP_TAC),8,10;
          Skolems' p k = g p k [12]
            by MIZ3_HOL_BRANCHES [""] 1 (AP_THM_TAC),8,11;
          Skolems' (@p'. x = (@x'. ?p'. x = x' /\ p = p') /\ p = p') k =
          g (@p'. x = (@x'. ?p'. x = x' /\ p = p') /\ p = p') k [13]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),8,12;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [form_DISTINCT; form_INJ]),8,13;
        !! (@x. ?p. r = !! x p)
        (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) k) =
        !! (@x. ?p. r = !! x p)
        (g (@p. r = !! (@x. ?p. r = !! x p) p) k) [14]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),3,6,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,14;
      ~(?x p. r = !! x p)
      ==> (if ?x p. r = !! x p
           then !! (@x. ?p. r = !! x p)
                (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) k)
           else if ?x p. r = ?? x p
                then Skolems'
                     (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                     (@p. r = ?? (@x. ?p. r = ?? x p) p))
                     (SUC k)
                else r) =
          (if ?x p. r = !! x p
           then !! (@x. ?p. r = !! x p)
                (g (@p. r = !! (@x. ?p. r = !! x p) p) k)
           else if ?x p. r = ?? x p
                then g
                     (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                     (@p. r = ?? (@x. ?p. r = ?? x p) p))
                     (SUC k)
                else r) [15]
      proof
        assume ~(?x p. r = !! x p) [16];
        (?x p. r = ?? x p)
        ==> Skolems'
            (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
            (@p. r = ?? (@x. ?p. r = ?? x p) p))
            (SUC k) =
            (if T
             then g
                  (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                  (@p. r = ?? (@x. ?p. r = ?? x p) p))
                  (SUC k)
             else r) [17]
        proof
          assume ?x p. r = ?? x p [18];
          !x p.
              ~(?x' p'. ?? x p = !! x' p')
              ==> (!z. size z < size (?? x p) ==> Skolems' z = g z)
              ==> Skolems'
                  (Skolem1 (NUMPAIR J k) (@x'. ?p'. ?? x p = ?? x' p')
                  (@p'. ?? x p = ?? (@x'. ?p'. ?? x p = ?? x' p') p'))
                  (SUC k) =
                  g
                  (Skolem1 (NUMPAIR J k) (@x'. ?p'. ?? x p = ?? x' p')
                  (@p'. ?? x p = ?? (@x'. ?p'. ?? x p = ?? x' p') p'))
                  (SUC k) [19]
          proof
            let x be num;
            let p be form;
            assume ~(?x' p'. ?? x p = !! x' p') [20];
            assume !z. size z < size (?? x p) ==> Skolems' z = g z [21];
            size p < 3 + size p [22]
              by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),21,20;
            size p < size (?? x p) [23]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SIZE]),21,20,22;
            size (Skolem1 (NUMPAIR J k) x p) < size (?? x p) [24]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [Skolem1_DEF; SIZE_FORMSUBST]),21,20,23;
            Skolems' (Skolem1 (NUMPAIR J k) x p) =
            g (Skolem1 (NUMPAIR J k) x p) [25]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),21,20,24;
            Skolems' (Skolem1 (NUMPAIR J k) x p) (SUC k) =
            g (Skolem1 (NUMPAIR J k) x p) (SUC k) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),21,20,25;
            Skolems'
            (Skolem1 (NUMPAIR J k) (@x'. ?p'. x = x' /\ p = p')
            (@p'. x = (@x'. ?p'. x = x' /\ p = p') /\ p = p'))
            (SUC k) =
            g
            (Skolem1 (NUMPAIR J k) (@x'. ?p'. x = x' /\ p = p')
            (@p'. x = (@x'. ?p'. x = x' /\ p = p') /\ p = p'))
            (SUC k) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [RIGHT_EXISTS_AND_THM;
  EXISTS_REFL;
  GSYM EXISTS_REFL;
  SELECT_REFL;
  CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)) (SPEC_ALL SELECT_REFL)]),21,20,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PRENEX_DISTINCT]),21,20,27;
          Skolems'
          (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
          (@p. r = ?? (@x. ?p. r = ?? x p) p))
          (SUC k) =
          g
          (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
          (@p. r = ?? (@x. ?p. r = ?? x p) p))
          (SUC k) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC))),3,16,18,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,16,18,28;
        ~(?x p. r = ?? x p)
        ==> r =
            (if F
             then g
                  (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
                  (@p. r = ?? (@x. ?p. r = ?? x p) p))
                  (SUC k)
             else r) [29]
        proof
          assume ~(?x p. r = ?? x p) [30];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),3,16,30;
        (if ?x p. r = ?? x p
         then Skolems'
              (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
              (@p. r = ?? (@x. ?p. r = ?? x p) p))
              (SUC k)
         else r) =
        (if ?x p. r = ?? x p
         then g
              (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
              (@p. r = ?? (@x. ?p. r = ?? x p) p))
              (SUC k)
         else r) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),3,16,17,29;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,16,31;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?x p. r = !!x p")),3,5,15;
    !x.
    (if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p)
    (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) x)
     else if ?x p. r = ?? x p
     then Skolems'
         (Skolem1 (NUMPAIR J x) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC x)
     else r) =
    (if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p) (g (@p. r = !! (@x. ?p. r = !! x p) p) x)
     else if ?x p. r = ?? x p
     then g
         (Skolem1 (NUMPAIR J x) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC x)
     else r) [32]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "k:num")),3,4;
    (\k.
    if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p)
    (Skolems' (@p. r = !! (@x. ?p. r = !! x p) p) k)
     else if ?x p. r = ?? x p
     then Skolems'
         (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC k)
     else r) =
    (\k.
    if ?x p. r = !! x p
     then !! (@x. ?p. r = !! x p) (g (@p. r = !! (@x. ?p. r = !! x p) p) k)
     else if ?x p. r = ?? x p
     then g
         (Skolem1 (NUMPAIR J k) (@x. ?p. r = ?? x p)
         (@p. r = ?? (@x. ?p. r = ?? x p) p))
         (SUC k)
     else r) [33]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),3,32;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PPAT_DEF]),3,33;
  !Skolems g r.
      (!z. size z < size r ==> Skolems z = g z)
      ==> (\k.
               PPAT (\x q. !! x (Skolems q k))
               (\x q. Skolems (Skolem1 (NUMPAIR J k) x q) (SUC k))
               (\p. p)
               r) =
          (\k.
               PPAT (\x q. !! x (g q k))
               (\x q. g (Skolem1 (NUMPAIR J k) x q) (SUC k))
               (\p. p)
               r) [34] by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SIZE_REC),34;
|miz}));;

let Skolems_SPECIFICATION = Miz3_inline.prove
 (`?Skolems. !J r k.
        Skolems J r k =
          PPAT (\x q. !!x (Skolems J q k))
               (\x q. Skolems J (Skolem1 (NUMPAIR J k) x q) (SUC k))
               (\p. p) r`,
  ("@binding:Logic/skolem.ml:326:4:Skolems_SPECIFICATION:0", {miz|exists Skolems.
    forall J r k.
        Skolems J r k =
        PPAT (\x q. !! x (Skolems J q k))
        (\x q. Skolems J (Skolem1 (NUMPAIR J k) x q) (SUC k))
        (\p. p)
        r by REWRITE_TAC [REWRITE_RULE [SKOLEM_THM; FUN_EQ_THM] Skolems_EXISTENCE];
|miz}));;

let Skolems_DEF = new_specification ["Skolems"] Skolems_SPECIFICATION;;

let HOLDS_SKOLEMS_INDUCTION = Miz3_inline.prove
 (`!n J k p.
           (size(p) = n) /\
           prenex(p) /\
           (!l m. (NUMPAIR J l,m) IN functions_form p ==> l < k)
           ==> universal((Skolems J p k)) /\
               (FV((Skolems J p k)) = FV(p)) /\
               (predicates_form (Skolems J p k) = predicates_form p) /\
                functions_form p SUBSET functions_form (Skolems J p k) /\
                functions_form (Skolems J p k) SUBSET
                 {NUMPAIR j l,m | j,l,m | (j = J) /\ k <= l} UNION
                 functions_form p /\
                (!M. interpretation (language {p}) M /\
                     ~(Dom M = EMPTY) /\
                     (!v:num->A. valuation M v ==> holds M v p)
                     ==> ?M'. (Dom M' = Dom M) /\
                              (Pred M' = Pred M) /\
                              (!g zs. ~(Fun(M') g zs = Fun(M) g zs)
                                    ==> ?l. k <= l /\ (g = NUMPAIR J l)) /\
                              interpretation (language {(Skolems J p k)}) M' /\
                              (!v. valuation M' v
                                   ==> holds M' v (Skolems J p k))) /\
               (!N. interpretation (language {(Skolems J p k)}) N /\
                ~(Dom(N) = EMPTY)
                ==> !v:num->A. valuation(N) v /\ holds N v (Skolems J p k)
                               ==> holds N v p)`,
  ("@binding:Logic/skolem.ml:336:4:HOLDS_SKOLEMS_INDUCTION:0", {miz|!n J k p.
    size p = n /\
    prenex p /\
    (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
    ==> universal (Skolems J p k) /\
        FV (Skolems J p k) = FV p /\
        predicates_form (Skolems J p k) = predicates_form p /\
        functions_form p SUBSET functions_form (Skolems J p k) /\
        functions_form (Skolems J p k) SUBSET
        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
        functions_form p /\
        (!M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A).
                  valuation M (v :num->A) ==> holds M (v :num->A) p)
             ==> (?M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (!g zs.
                           ~(Fun M' g zs = Fun M g zs)
                           ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                      interpretation (language {Skolems J p k}) M' /\
                      (!(v :num->A).
                           valuation M' (v :num->A)
                           ==> holds M' (v :num->A) (Skolems J p k)))) /\
        (!N.
             interpretation (language {Skolems J p k}) N /\
             ~(Dom N = {})
             ==> (!(v :num->A).
                      valuation N (v :num->A) /\
                      holds N (v :num->A) (Skolems J p k)
                      ==> holds N (v :num->A) p)) [1]
proof
  !n.
      (!m.
           m < n
           ==> (!J k p.
                    size p = m /\
                    prenex p /\
                    (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
                    ==> universal (Skolems J p k) /\
                        FV (Skolems J p k) = FV p /\
                        predicates_form (Skolems J p k) =
                        predicates_form p /\
                        functions_form p SUBSET
                        functions_form (Skolems J p k) /\
                        functions_form (Skolems J p k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form p /\
                        (!M.
                             interpretation (language {p}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) p)
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J p k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J p k)))) /\
                        (!N.
                             interpretation (language {Skolems J p k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J p k)
                                      ==> holds N (v :num->A) p))))
      ==> (!J k p.
               size p = n /\
               prenex p /\
               (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
               ==> universal (Skolems J p k) /\
                   FV (Skolems J p k) = FV p /\
                   predicates_form (Skolems J p k) = predicates_form p /\
                   functions_form p SUBSET
                   functions_form (Skolems J p k) /\
                   functions_form (Skolems J p k) SUBSET
                   {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                   functions_form p /\
                   (!M.
                        interpretation (language {p}) M /\
                        ~(Dom M = {}) /\
                        (!(v :num->A).
                             valuation M (v :num->A)
                             ==> holds M (v :num->A) p)
                        ==> (?M'.
                                 Dom M' = Dom M /\
                                 Pred M' = Pred M /\
                                 (!g zs.
                                      ~(Fun M' g zs = Fun M g zs)
                                      ==> (?l.
                                               k <= l /\
                                               g = NUMPAIR J l)) /\
                                 interpretation
                                 (language {Skolems J p k})
                                 M' /\
                                 (!(v :num->A).
                                      valuation M' (v :num->A)
                                      ==> holds M' (v :num->A)
                                          (Skolems J p k)))) /\
                   (!N.
                        interpretation (language {Skolems J p k}) N /\
                        ~(Dom N = {})
                        ==> (!(v :num->A).
                                 valuation N (v :num->A) /\
                                 holds N (v :num->A) (Skolems J p k)
                                 ==> holds N (v :num->A) p))) [2]
  proof
    let n be num;
    (!m.
    m < n
    ==> (!J k p.
        size p = m /\
        prenex p /\
        (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
        ==> universal (Skolems J p k) /\
            FV (Skolems J p k) = FV p /\
            predicates_form (Skolems J p k) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems J p k) /\
            functions_form (Skolems J p k) SUBSET
            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
            functions_form p /\
            (!M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A).
                      valuation M (v :num->A) ==> holds M (v :num->A) p)
                 ==> (?M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (!g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                          interpretation (language {Skolems J p k}) M' /\
                          (!(v :num->A).
                               valuation M' (v :num->A)
                               ==> holds M' (v :num->A) (Skolems J p k)))) /\
            (!N.
                 interpretation (language {Skolems J p k}) N /\
                 ~(Dom N = {})
                 ==> (!(v :num->A).
                          valuation N (v :num->A) /\
                          holds N (v :num->A) (Skolems J p k)
                          ==> holds N (v :num->A) p))))
    ==> (!J k p.
    size p = n /\
    prenex p /\
    (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
    ==> universal (Skolems J p k) /\
       FV (Skolems J p k) = FV p /\
       predicates_form (Skolems J p k) = predicates_form p /\
       functions_form p SUBSET functions_form (Skolems J p k) /\
       functions_form (Skolems J p k) SUBSET
       {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION functions_form p /\
       (!M.
            interpretation (language {p}) M /\
            ~(Dom M = {}) /\
            (!(v :num->A).
                 valuation M (v :num->A) ==> holds M (v :num->A) p)
            ==> (?M'.
                     Dom M' = Dom M /\
                     Pred M' = Pred M /\
                     (!g zs.
                          ~(Fun M' g zs = Fun M g zs)
                          ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                     interpretation (language {Skolems J p k}) M' /\
                     (!(v :num->A).
                          valuation M' (v :num->A)
                          ==> holds M' (v :num->A) (Skolems J p k)))) /\
       (!N.
            interpretation (language {Skolems J p k}) N /\
            ~(Dom N = {})
            ==> (!(v :num->A).
                     valuation N (v :num->A) /\
                     holds N (v :num->A) (Skolems J p k)
                     ==> holds N (v :num->A) p))) [3]
    proof
      assume !m.
                 m < n
                 ==> (!J k p.
                          size p = m /\
                          prenex p /\
                          (!l m.
                               NUMPAIR J l,m IN functions_form p
                               ==> l < k)
                          ==> universal (Skolems J p k) /\
                              FV (Skolems J p k) = FV p /\
                              predicates_form (Skolems J p k) =
                              predicates_form p /\
                              functions_form p SUBSET
                              functions_form (Skolems J p k) /\
                              functions_form (Skolems J p k) SUBSET
                              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                              functions_form p /\
                              (!M.
                                   interpretation (language {p}) M /\
                                   ~(Dom M = {}) /\
                                   (!(v :num->A).
                                        valuation M (v :num->A)
                                        ==> holds M (v :num->A) p)
                                   ==> (?M'.
                                            Dom M' = Dom M /\
                                            Pred M' = Pred M /\
                                            (!g zs.
                                                 ~(Fun M' g zs =
                                                   Fun M g zs)
                                                 ==> (?l.
                                                          k <= l /\
                                                          g =
                                                          NUMPAIR J l)) /\
                                            interpretation
                                            (language {Skolems J p k})
                                            M' /\
                                            (!(v :num->A).
                                                 valuation M'
                                                 (v :num->A)
                                                 ==> holds M'
                                                     (v :num->A)
                                                     (Skolems J p k)))) /\
                              (!N.
                                   interpretation
                                   (language {Skolems J p k})
                                   N /\
                                   ~(Dom N = {})
                                   ==> (!(v :num->A).
                                            valuation N (v :num->A) /\
                                            holds N (v :num->A)
                                            (Skolems J p k)
                                            ==> holds N (v :num->A) p))) [4];
      !J k p.
          size p = n /\
          prenex p /\
          (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
          ==> universal (Skolems J p k) /\
              FV (Skolems J p k) = FV p /\
              predicates_form (Skolems J p k) = predicates_form p /\
              functions_form p SUBSET functions_form (Skolems J p k) /\
              functions_form (Skolems J p k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form p /\
              (!M.
                   interpretation (language {p}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) p)
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {Skolems J p k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J p k)))) /\
              (!N.
                   interpretation (language {Skolems J p k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J p k)
                            ==> holds N (v :num->A) p)) [5]
      proof
        let J k be num;
        let p be form;
        (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
        ==> prenex p
        ==> size p = n
        ==> universal (Skolems J p k) /\
            FV (Skolems J p k) = FV p /\
            predicates_form (Skolems J p k) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems J p k) /\
            functions_form (Skolems J p k) SUBSET
            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
            functions_form p /\
            (!M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A).
                      valuation M (v :num->A) ==> holds M (v :num->A) p)
                 ==> (?M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (!g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                          interpretation (language {Skolems J p k}) M' /\
                          (!(v :num->A).
                               valuation M' (v :num->A)
                               ==> holds M' (v :num->A) (Skolems J p k)))) /\
            (!N.
                 interpretation (language {Skolems J p k}) N /\
                 ~(Dom N = {})
                 ==> (!(v :num->A).
                          valuation N (v :num->A) /\
                          holds N (v :num->A) (Skolems J p k)
                          ==> holds N (v :num->A) p)) [6]
        proof
          assume !l m. NUMPAIR J l,m IN functions_form p ==> l < k [7];
          qfree p
          ==> size p = n
          ==> universal (Skolems J p k) /\
              FV (Skolems J p k) = FV p /\
              predicates_form (Skolems J p k) = predicates_form p /\
              functions_form p SUBSET functions_form (Skolems J p k) /\
              functions_form (Skolems J p k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form p /\
              (!M.
                   interpretation (language {p}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) p)
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {Skolems J p k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J p k)))) /\
              (!N.
                   interpretation (language {Skolems J p k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J p k)
                            ==> holds N (v :num->A) p)) [8]
          proof
            assume qfree p [9];
            !x q. p = !! x q ==> F [10]
            proof
              let x be num;
              let q be form;
              assume p = !! x q [11];
              qfree p ==> F [12] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [QFREE]),4,7,11;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "qfree p")),4,7,9,11,12;
            !x q. p = ?? x q ==> F [13]
            proof
              let x be num;
              let q be form;
              assume p = ?? x q [14];
              qfree p ==> F [15] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [QFREE]),4,7,14;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "qfree p")),4,7,9,14,15;
            ~(?x q. p = !! x q) /\ ~(?x q. p = ?? x q) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),4,7,9,10,13;
            ~(?x q. p = !! x q) /\ ~(?x q. p = ?? x q)
            ==> PPAT (\x q. !! x (Skolems J q k))
                (\x q. Skolems J (Skolem1 (NUMPAIR J k) x q) (SUC k))
                (\p. p)
                p =
                p [17] by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [PPAT]),4,7,9;
            PPAT (\x q. !! x (Skolems J q k))
            (\x q. Skolems J (Skolem1 (NUMPAIR J k) x q) (SUC k))
            (\p. p)
            p =
            p [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(?x q. p = !!x q) /\\ ~(?x q. p = ??x q)") MP_TAC),4,7,9,16,17;
            Skolems J p k = p [19] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [Skolems_DEF]),4,7,9,18;
            !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                (!v.
                     valuation
                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                     v
                     ==> holds
                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                         v
                         p)
                ==> ~(Dom
                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                      {})
                ==> interpretation (language {p})
                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                ==> size p = n
                ==> (?M'.
                         Dom M' =
                         Dom
                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                         Pred M' =
                         Pred
                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                         (!g zs.
                              ~(Fun M' g zs =
                                Fun
                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                g
                                zs)
                              ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                         interpretation (language {p}) M' /\
                         (!v. valuation M' v ==> holds M' v p)) [20]
            proof
              let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
              assume !v. valuation M v ==> holds M v p [21];
              assume ~(Dom M = {}) [22];
              assume interpretation (language {p}) M [23];
              assume size p = n [24];
              Dom M = Dom M /\
              Pred M = Pred M /\
              (!g zs.
                   ~(Fun M g zs = Fun M g zs)
                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
              interpretation (language {p}) M /\
              (!v. valuation M v ==> holds M v p) [25] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,7,9,24,23,22,21;
              ?M'.
                  Dom M' = Dom M /\
                  Pred M' = Pred M /\
                  (!g zs.
                       ~(Fun M' g zs = Fun M g zs)
                       ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                  interpretation (language {p}) M' /\
                  (!v. valuation M' v ==> holds M' v p) [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) ((o) ((o) ((o) EXISTS_TAC rand) rand) lhand) body) rand) snd)),4,7,9,24,23,22,21,25;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,24,23,22,21,26;
            size p = n
            ==> (!M.
                     interpretation (language {p}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) p)
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation (language {p}) M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A) p))) /\
                (!N.
                     interpretation (language {p}) N /\ ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A) p
                              ==> holds N (v :num->A) p)) [27] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,7,9,20;
            size p = n
            ==> (qfree p \/ (?x p'. p = !! x p' /\ universal p')) /\
                (!M.
                     interpretation (language {p}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) p)
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation (language {p}) M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A) p))) /\
                (!N.
                     interpretation (language {p}) N /\ ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A) p
                              ==> holds N (v :num->A) p)) [28] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,27;
            size p = n
            ==> universal p /\
                (!M.
                     interpretation (language {p}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) p)
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation (language {p}) M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A) p))) /\
                (!N.
                     interpretation (language {p}) N /\ ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A) p
                              ==> holds N (v :num->A) p)) [29] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [universal_CASES]),4,7,9,28;
            size p = n
            ==> universal p /\
                FV p = FV p /\
                predicates_form p = predicates_form p /\
                functions_form p SUBSET functions_form p /\
                functions_form p SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form p /\
                (!M.
                     interpretation (language {p}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) p)
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation (language {p}) M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A) p))) /\
                (!N.
                     interpretation (language {p}) N /\ ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A) p
                              ==> holds N (v :num->A) p)) [30] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET_UNION; SUBSET_REFL]),4,7,9,29;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "Skolems J p k = p") SUBST1_TAC),4,7,9,19,30;
          !x r.
              prenex r
              ==> (!l m.
                       NUMPAIR J l,m IN functions_form (!! x r)
                       ==> l < k)
              ==> size (!! x r) = n
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [31]
          proof
            let x be num;
            let r be form;
            assume prenex r [32];
            assume !l m.
                       NUMPAIR J l,m IN functions_form (!! x r)
                       ==> l < k [33];
            prenex r
            ==> (!l m.
                     NUMPAIR J l,m IN functions_form (!! x r) ==> l < k)
            ==> (!m.
                     m < 1 + size r
                     ==> (!J k p.
                              size p = m /\
                              prenex p /\
                              (!l m.
                                   NUMPAIR J l,m IN functions_form p
                                   ==> l < k)
                              ==> universal (Skolems J p k) /\
                                  FV (Skolems J p k) = FV p /\
                                  predicates_form (Skolems J p k) =
                                  predicates_form p /\
                                  functions_form p SUBSET
                                  functions_form (Skolems J p k) /\
                                  functions_form (Skolems J p k) SUBSET
                                  {NUMPAIR j l,m | j,l,m | j = J /\
                                                           k <= l} UNION
                                  functions_form p /\
                                  (!M.
                                       interpretation (language {p}) M /\
                                       ~(Dom M = {}) /\
                                       (!(v :num->A).
                                            valuation M (v :num->A)
                                            ==> holds M (v :num->A) p)
                                       ==> (?M'.
                                                Dom M' = Dom M /\
                                                Pred M' = Pred M /\
                                                (!g zs.
                                                     ~(Fun M' g zs =
                                                       Fun M g zs)
                                                     ==> (?l.
                                                              k <= l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                interpretation
                                                (language
                                                {Skolems J p k})
                                                M' /\
                                                (!(v :num->A).
                                                     valuation M'
                                                     (v :num->A)
                                                     ==> holds M'
                                                         (v :num->A)
                                                         (Skolems J p
                                                         k)))) /\
                                  (!N.
                                       interpretation
                                       (language {Skolems J p k})
                                       N /\
                                       ~(Dom N = {})
                                       ==> (!(v :num->A).
                                                valuation N (v :num->A) /\
                                                holds N (v :num->A)
                                                (Skolems J p k)
                                                ==> holds N (v :num->A)
                                                    p))))
            ==> universal (Skolems J (!! x r) k) /\
                FV (Skolems J (!! x r) k) = FV (!! x r) /\
                predicates_form (Skolems J (!! x r) k) =
                predicates_form (!! x r) /\
                functions_form (!! x r) SUBSET
                functions_form (Skolems J (!! x r) k) /\
                functions_form (Skolems J (!! x r) k) SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form (!! x r) /\
                (!M.
                     interpretation (language {!! x r}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) (!! x r))
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation
                              (language {Skolems J (!! x r) k})
                              M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A)
                                       (Skolems J (!! x r) k)))) /\
                (!N.
                     interpretation (language {Skolems J (!! x r) k}) N /\
                     ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A)
                              (Skolems J (!! x r) k)
                              ==> holds N (v :num->A) (!! x r))) [34]
            proof
              assume prenex r [35];
              assume !l m.
                         NUMPAIR J l,m IN functions_form (!! x r)
                         ==> l < k [36];
              assume !m.
                         m < 1 + size r
                         ==> (!J k p.
                                  size p = m /\
                                  prenex p /\
                                  (!l m.
                                       NUMPAIR J l,m IN
                                       functions_form p
                                       ==> l < k)
                                  ==> universal (Skolems J p k) /\
                                      FV (Skolems J p k) = FV p /\
                                      predicates_form (Skolems J p k) =
                                      predicates_form p /\
                                      functions_form p SUBSET
                                      functions_form (Skolems J p k) /\
                                      functions_form (Skolems J p k) SUBSET
                                      {NUMPAIR j l,m | j,l,m | 
                                      j = J /\
                                      k <= l} UNION
                                      functions_form p /\
                                      (!M.
                                           interpretation
                                           (language {p})
                                           M /\
                                           ~(Dom M = {}) /\
                                           (!(v :num->A).
                                                valuation M (v :num->A)
                                                ==> holds M (v :num->A)
                                                    p)
                                           ==> (?M'.
                                                    Dom M' = Dom M /\
                                                    Pred M' = Pred M /\
                                                    (!g zs.
                                                         ~(Fun M' g zs =
                                                           Fun M g zs)
                                                         ==> (?l.
                                                              k <= l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                    interpretation
                                                    (language
                                                    {Skolems J p k})
                                                    M' /\
                                                    (!(v :num->A).
                                                         valuation M'
                                                         (v :num->A)
                                                         ==> holds M'
                                                             (v :num->A)
                                                             (Skolems J
                                                              p
                                                             k)))) /\
                                      (!N.
                                           interpretation
                                           (language {Skolems J p k})
                                           N /\
                                           ~(Dom N = {})
                                           ==> (!(v :num->A).
                                                    valuation N
                                                    (v :num->A) /\
                                                    holds N (v :num->A)
                                                    (Skolems J p k)
                                                    ==> holds N
                                                        (v :num->A)
                                                        p))) [37];
              !m l. NUMPAIR J l,m IN functions_form r ==> l < k [38]
              proof
                let m l be num;
                prenex r
                ==> (!l m. NUMPAIR J l,m IN functions_form r ==> l < k)
                ==> NUMPAIR J l,m IN functions_form r
                ==> l < k [39]
                proof
                  assume prenex r [40];
                  assume !l m.
                             NUMPAIR J l,m IN functions_form r
                             ==> l < k [41];
                  l < k ==> l < k [42] by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),41,40;
                  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),41,40,42;
                qed by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [functions_form])),36,35,39;
              !l m. NUMPAIR J l,m IN functions_form r ==> l < k [43] by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT GEN_TAC),36,35,38;
              size r = size r /\
              prenex r /\
              (!l m. NUMPAIR J l,m IN functions_form r ==> l < k) [44] by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),36,35,43;
              (!N.
                   interpretation (language {Skolems J r k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J r k)
                            ==> holds N (v :num->A) r))
              ==> (!M.
                       interpretation (language {r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) r)
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J r k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J r k))))
              ==> functions_form (Skolems J r k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form r
              ==> functions_form r SUBSET
                  functions_form (Skolems J r k)
              ==> predicates_form (Skolems J r k) = predicates_form r
              ==> FV (Skolems J r k) = FV r
              ==> universal (Skolems J r k)
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [45]
              proof
                assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           interpretation (language {Skolems J r k})
                           (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                           ~(Dom
                             (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (!v.
                                    valuation
                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v /\
                                    holds
                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v
                                    (Skolems J r k)
                                    ==> holds
                                        (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        r) [46];
                assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           interpretation (language {r})
                           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                           ~(Dom
                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {}) /\
                           (!v.
                                valuation
                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                v
                                ==> holds
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v
                                    r)
                           ==> (?M'.
                                    Dom M' =
                                    Dom
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                    Pred M' =
                                    Pred
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                    (!g zs.
                                         ~(Fun M' g zs =
                                           Fun
                                           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                           g
                                           zs)
                                         ==> (?l.
                                                  k <= l /\
                                                  g = NUMPAIR J l)) /\
                                    interpretation
                                    (language {Skolems J r k})
                                    M' /\
                                    (!v.
                                         valuation M' v
                                         ==> holds M' v (Skolems J r k))) [47];
                assume functions_form (Skolems J r k) SUBSET
                       {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                       functions_form r [48];
                assume functions_form r SUBSET
                       functions_form (Skolems J r k) [49];
                assume predicates_form (Skolems J r k) =
                       predicates_form r [50];
                assume FV (Skolems J r k) = FV r [51];
                assume universal (Skolems J r k) [52];
                ?z s. !! x r = !! z s [53] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),36,35,52,51,50,49,48,47,46;
                PPAT (\x q. !! x (Skolems J q k))
                (\x q. Skolems J (Skolem1 (NUMPAIR J k) x q) (SUC k))
                (\p. p)
                (!! x r) =
                !! x (Skolems J r k) [54] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "?z s. !!x r = !!z s")
  (fun th -> SIMP_TAC [th; PPAT])),36,35,52,51,50,49,48,47,46,53;
                Skolems J (!! x r) k = !! x (Skolems J r k) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [Skolems_DEF]),36,35,52,51,50,49,48,47,46,54;
                !q.
                    Skolems J r k = q
                    ==> (!N.
                             interpretation (language {q}) N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A) q
                                      ==> holds N (v :num->A) r))
                    ==> (!M.
                             interpretation (language {r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) r)
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation (language {q}) M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A) q)))
                    ==> functions_form q SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form r
                    ==> functions_form r SUBSET functions_form q
                    ==> predicates_form q = predicates_form r
                    ==> FV q = FV r
                    ==> universal q
                    ==> universal (!! x q) /\
                        FV (!! x q) = FV (!! x r) /\
                        predicates_form (!! x q) =
                        predicates_form (!! x r) /\
                        functions_form (!! x r) SUBSET
                        functions_form (!! x q) /\
                        functions_form (!! x q) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (!! x r) /\
                        (!M.
                             interpretation (language {!! x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (!! x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {!! x q})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (!! x q)))) /\
                        (!N.
                             interpretation (language {!! x q}) N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A) (!! x q)
                                      ==> holds N (v :num->A) (!! x r))) [56]
                proof
                  let q be form;
                  assume Skolems J r k = q [57];
                  assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             interpretation (language {q})
                             (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                             ~(Dom
                               (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                               {})
                             ==> (!v.
                                      valuation
                                      (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v /\
                                      holds
                                      (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v
                                      q
                                      ==> holds
                                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          v
                                          r) [58];
                  assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             interpretation (language {r})
                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                             ~(Dom
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                               {}) /\
                             (!v.
                                  valuation
                                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                  v
                                  ==> holds
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v
                                      r)
                             ==> (?M'.
                                      Dom M' =
                                      Dom
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                      Pred M' =
                                      Pred
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                      (!g zs.
                                           ~(Fun M' g zs =
                                             Fun
                                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                             g
                                             zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation (language {q}) M' /\
                                      (!v.
                                           valuation M' v
                                           ==> holds M' v q)) [59];
                  assume functions_form q SUBSET
                         {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                         functions_form r [60];
                  assume functions_form r SUBSET functions_form q [61];
                  assume predicates_form q = predicates_form r [62];
                  assume FV q = FV r [63];
                  assume universal q [64];
                  universal (!! x q) [65] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [universal_CASES]),36,35,64,63,62,61,60,59,58,57;
                  !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                      (!v.
                           valuation
                           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                           v
                           ==> holds
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                               v
                               (!! x r))
                      ==> ~(Dom
                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                            {})
                      ==> interpretation (language {r})
                          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      ==> (?M'.
                               Dom M' =
                               Dom
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                               Pred M' =
                               Pred
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                               (!g zs.
                                    ~(Fun M' g zs =
                                      Fun
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      g
                                      zs)
                                    ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                               interpretation (language {q}) M' /\
                               (!v.
                                    valuation M' v
                                    ==> holds M' v (!! x q))) [66]
                  proof
                    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                    assume !v. valuation M v ==> holds M v (!! x r) [67];
                    assume ~(Dom M = {}) [68];
                    assume interpretation (language {r}) M [69];
                    !v. valuation M v ==> holds M v r [70]
                    proof
                      let v be num->A;
                      valuation M v
                      ==> holds M v (!! x r)
                      ==> holds M v r [71]
                      proof
                        assume valuation M v [72];
                        (!x. (v :num->A) x IN Dom M)
                        ==> (!(v :num->A).
                                 (!x. (v :num->A) x IN Dom M)
                                 ==> holds M (v :num->A) (!! x r))
                        ==> ~(Dom M = {})
                        ==> interpretation (language {r}) M
                        ==> Skolems J r k = q
                        ==> (!N.
                                 interpretation (language {q}) N /\
                                 ~(Dom N = {})
                                 ==> (!(v :num->A).
                                          (!x. (v :num->A) x IN Dom N) /\
                                          holds N (v :num->A) q
                                          ==> holds N (v :num->A) r))
                        ==> (!M.
                                 interpretation (language {r}) M /\
                                 ~(Dom M = {}) /\
                                 (!(v :num->A).
                                      (!x. (v :num->A) x IN Dom M)
                                      ==> holds M (v :num->A) r)
                                 ==> (?M'.
                                          Dom M' = Dom M /\
                                          Pred M' = Pred M /\
                                          (!g zs.
                                               ~(Fun M' g zs =
                                                 Fun M g zs)
                                               ==> (?l.
                                                        k <= l /\
                                                        g = NUMPAIR J l)) /\
                                          interpretation (language {q})
                                          M' /\
                                          (!(v :num->A).
                                               (!x.
                                                    (v :num->A) x IN
                                                    Dom M')
                                               ==> holds M' (v :num->A)
                                                   q)))
                        ==> (v :num->A) x IN Dom M [73]
                        proof
                          assume !x. v x IN Dom M [74];
                          assume !v.
                                     (!x. v x IN Dom M)
                                     ==> holds M v (!! x r) [75];
                          assume ~(Dom M = {}) [76];
                          assume interpretation (language {r}) M [77];
                          assume Skolems J r k = q [78];
                          assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                     interpretation (language {q})
                                     (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     ~(Dom
                                       (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                       {})
                                     ==> (!v.
                                              (!x.
                                                   v x IN
                                                   Dom
                                                   (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))) /\
                                              holds
                                              (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              v
                                              q
                                              ==> holds
                                                  (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                  v
                                                  r) [79];
                          assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                     interpretation (language {r})
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     ~(Dom
                                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                       {}) /\
                                     (!v.
                                          (!x.
                                               v x IN
                                               Dom
                                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)))
                                          ==> holds
                                              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              v
                                              r)
                                     ==> (?M'.
                                              Dom M' =
                                              Dom
                                              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                              Pred M' =
                                              Pred
                                              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                              (!g zs.
                                                   ~(Fun M' g zs =
                                                     Fun
                                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                     g
                                                     zs)
                                                   ==> (?l.
                                                            k <= l /\
                                                            g =
                                                            NUMPAIR J l)) /\
                                              interpretation
                                              (language {q})
                                              M' /\
                                              (!v.
                                                   (!x. v x IN Dom M')
                                                   ==> holds M' v q)) [80];
                          qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),36,35,64,63,62,61,60,80,79,78,77,76,75,74;
                        v x IN Dom M [81] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),36,35,64,63,62,61,60,59,58,57,69,68,67,72,73;
                        (v x IN Dom M ==> holds M v r) ==> holds M v r [82] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),36,35,64,63,62,61,60,59,58,57,69,68,67,72,81;
                        (v x IN Dom M ==> holds M (valmod (x,v x) v) r)
                        ==> holds M v r [83] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [VALMOD_TRIV]),36,35,64,63,62,61,60,59,58,57,69,68,67,72,82;
                        (!a. a IN Dom M ==> holds M (valmod (x,a) v) r)
                        ==> holds M v r [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(v:num->A) x")))),36,35,64,63,62,61,60,59,58,57,69,68,67,72,83;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),36,35,64,63,62,61,60,59,58,57,69,68,67,72,84;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (ANTE_RES_THEN MP_TAC th))),36,35,64,63,62,61,60,59,58,57,69,68,67,71;
                    interpretation (language {r}) M /\
                    ~(Dom M = {}) /\
                    (!v. valuation M v ==> holds M v r) [85] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),36,35,64,63,62,61,60,59,58,57,69,68,67,70;
                    !M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (!g zs.
                             ~(Fun M' g zs = Fun M g zs)
                             ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                        interpretation (language {q}) M' /\
                        (!v. valuation M' v ==> holds M' v q)
                        ==> Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {q}) M' /\
                            (!v.
                                 valuation M' v ==> holds M' v (!! x q)) [86]
                    proof
                      let M' be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                      (!v. valuation M' v ==> holds M' v q)
                      ==> interpretation (language {q}) M'
                      ==> (!g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (?l. k <= l /\ g = NUMPAIR J l))
                      ==> Pred M' = Pred M
                      ==> Dom M' = Dom M
                      ==> Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (!g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                          interpretation (language {q}) M' /\
                          (!v. valuation M' v ==> holds M' v (!! x q)) [87]
                      proof
                        assume !v. valuation M' v ==> holds M' v q [88];
                        assume interpretation (language {q}) M' [89];
                        assume !g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l) [90];
                        assume Pred M' = Pred M [91];
                        assume Dom M' = Dom M [92];
                        !v.
                            valuation M' v
                            ==> (!a.
                                     a IN Dom M'
                                     ==> holds M' (valmod (x,a) v) q) [93] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VALUATION_VALMOD]),36,35,64,63,62,61,60,59,58,57,69,68,67,92,91,90,89,88;
                        !v. valuation M' v ==> holds M' v (!! x q) [94] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds]),36,35,64,63,62,61,60,59,58,57,69,68,67,92,91,90,89,88,93;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),36,35,64,63,62,61,60,59,58,57,69,68,67,92,91,90,89,88,94;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),36,35,64,63,62,61,60,59,58,57,69,68,67,87;
                    (?M'.
                         Dom M' = Dom M /\
                         Pred M' = Pred M /\
                         (!g zs.
                              ~(Fun M' g zs = Fun M g zs)
                              ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                         interpretation (language {q}) M' /\
                         (!v. valuation M' v ==> holds M' v q))
                    ==> (?M'.
                             Dom M' = Dom M /\
                             Pred M' = Pred M /\
                             (!g zs.
                                  ~(Fun M' g zs = Fun M g zs)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                             interpretation (language {q}) M' /\
                             (!v.
                                  valuation M' v
                                  ==> holds M' v (!! x q))) [95] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (prove
     ((parse_term "(!x. p x ==> q x) ==> (?x. p x) ==> ?x. q x"),
       (MESON_TAC [])))),36,35,64,63,62,61,60,59,58,57,69,68,67,86;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language (r INSERT EMPTY)) M /\\\n        ~(Dom M = EMPTY) /\\\n        (!v:num->A. valuation M v ==> holds M v r)")
  (ANTE_RES_THEN MP_TAC)),36,35,64,63,62,61,60,59,58,57,69,68,67,85,95;
                  !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) v.
                      holds
                      (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      v
                      (!! x q)
                      ==> valuation
                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          v
                      ==> ~(Dom
                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                            {})
                      ==> interpretation (language {q})
                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                      ==> holds
                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                          v
                          (!! x r) [96]
                  proof
                    let N be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                    let v be num->A;
                    assume holds N v (!! x q) [97];
                    assume valuation N v [98];
                    assume ~(Dom N = {}) [99];
                    assume interpretation (language {q}) N [100];
                    (!a. a IN Dom N ==> holds N (valmod (x,a) v) q)
                    ==> (!a. a IN Dom N ==> holds N (valmod (x,a) v) r) [101] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [VALUATION_VALMOD]),36,35,64,63,62,61,60,59,58,57,100,99,98;
                    holds N v (!! x q) ==> holds N v (!! x r) [102] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),36,35,64,63,62,61,60,59,58,57,100,99,98,101;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "holds N (v:num->A) (!!x q)")),36,35,64,63,62,61,60,59,58,57,100,99,98,97,102;
                  (!M.
                       interpretation (language {r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation (language {q}) M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A) (!! x q)))) /\
                  (!N.
                       interpretation (language {q}) N /\ ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A) (!! x q)
                                ==> holds N (v :num->A) (!! x r))) [103] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),36,35,64,63,62,61,60,59,58,57,66,96;
                  universal (!! x q) /\
                  (!M.
                       interpretation (language {r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation (language {q}) M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A) (!! x q)))) /\
                  (!N.
                       interpretation (language {q}) N /\ ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A) (!! x q)
                                ==> holds N (v :num->A) (!! x r))) [104] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),36,35,64,63,62,61,60,59,58,57,65,103;
                  universal (!! x q) /\
                  predicates_form q = predicates_form r /\
                  (!M.
                       interpretation (language {r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation (language {q}) M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A) (!! x q)))) /\
                  (!N.
                       interpretation (language {q}) N /\ ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A) (!! x q)
                                ==> holds N (v :num->A) (!! x r))) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),36,35,64,63,62,61,60,59,58,57,104;
                  universal (!! x q) /\
                  predicates_form q = predicates_form r /\
                  (!M.
                       interpretation
                       (functions_form r,predicates_form r)
                       M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (functions_form q,predicates_form q)
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A) (!! x q)))) /\
                  (!N.
                       interpretation
                       (functions_form q,predicates_form q)
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A) (!! x q)
                                ==> holds N (v :num->A) (!! x r))) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LANGUAGE_1]),36,35,64,63,62,61,60,59,58,57,105;
                  universal (!! x q) /\
                  predicates_form (!! x q) = predicates_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation (language {!! x q}) M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A) (!! x q)))) /\
                  (!N.
                       interpretation (language {!! x q}) N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A) (!! x q)
                                ==> holds N (v :num->A) (!! x r))) [107] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [predicates_form; functions_form; LANGUAGE_1]),36,35,64,63,62,61,60,59,58,57,106;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [functions_form; FV]),36,35,64,63,62,61,60,59,58,57,107;
                universal (!! x (Skolems J r k)) /\
                FV (!! x (Skolems J r k)) = FV (!! x r) /\
                predicates_form (!! x (Skolems J r k)) =
                predicates_form (!! x r) /\
                functions_form (!! x r) SUBSET
                functions_form (!! x (Skolems J r k)) /\
                functions_form (!! x (Skolems J r k)) SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form (!! x r) /\
                (!M.
                     interpretation (language {!! x r}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) (!! x r))
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation
                              (language {!! x (Skolems J r k)})
                              M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A)
                                       (!! x (Skolems J r k))))) /\
                (!N.
                     interpretation (language {!! x (Skolems J r k)}) N /\
                     ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A)
                              (!! x (Skolems J r k))
                              ==> holds N (v :num->A) (!! x r))) [108] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "q = Skolems J r k")),36,35,52,51,50,49,48,47,46,56;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "Skolems J (!!x r) k = !!x (Skolems J r k)")
  SUBST1_TAC),36,35,52,51,50,49,48,47,46,55,108;
              universal (Skolems J r k) /\
              FV (Skolems J r k) = FV r /\
              predicates_form (Skolems J r k) = predicates_form r /\
              functions_form r SUBSET functions_form (Skolems J r k) /\
              functions_form (Skolems J r k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form r /\
              (!M.
                   interpretation (language {r}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) r)
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {Skolems J r k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J r k)))) /\
              (!N.
                   interpretation (language {Skolems J r k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J r k)
                            ==> holds N (v :num->A) r))
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [109] by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),36,35,45;
              (size r = size r /\
               prenex r /\
               (!l m. NUMPAIR J l,m IN functions_form r ==> l < k)
               ==> universal (Skolems J r k) /\
                   FV (Skolems J r k) = FV r /\
                   predicates_form (Skolems J r k) = predicates_form r /\
                   functions_form r SUBSET
                   functions_form (Skolems J r k) /\
                   functions_form (Skolems J r k) SUBSET
                   {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                   functions_form r /\
                   (!M.
                        interpretation (language {r}) M /\
                        ~(Dom M = {}) /\
                        (!(v :num->A).
                             valuation M (v :num->A)
                             ==> holds M (v :num->A) r)
                        ==> (?M'.
                                 Dom M' = Dom M /\
                                 Pred M' = Pred M /\
                                 (!g zs.
                                      ~(Fun M' g zs = Fun M g zs)
                                      ==> (?l.
                                               k <= l /\
                                               g = NUMPAIR J l)) /\
                                 interpretation
                                 (language {Skolems J r k})
                                 M' /\
                                 (!(v :num->A).
                                      valuation M' (v :num->A)
                                      ==> holds M' (v :num->A)
                                          (Skolems J r k)))) /\
                   (!N.
                        interpretation (language {Skolems J r k}) N /\
                        ~(Dom N = {})
                        ==> (!(v :num->A).
                                 valuation N (v :num->A) /\
                                 holds N (v :num->A) (Skolems J r k)
                                 ==> holds N (v :num->A) r)))
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [110] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),36,35,44,109;
              (!J k p.
                   size p = size r /\
                   prenex p /\
                   (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
                   ==> universal (Skolems J p k) /\
                       FV (Skolems J p k) = FV p /\
                       predicates_form (Skolems J p k) =
                       predicates_form p /\
                       functions_form p SUBSET
                       functions_form (Skolems J p k) /\
                       functions_form (Skolems J p k) SUBSET
                       {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                       functions_form p /\
                       (!M.
                            interpretation (language {p}) M /\
                            ~(Dom M = {}) /\
                            (!(v :num->A).
                                 valuation M (v :num->A)
                                 ==> holds M (v :num->A) p)
                            ==> (?M'.
                                     Dom M' = Dom M /\
                                     Pred M' = Pred M /\
                                     (!g zs.
                                          ~(Fun M' g zs = Fun M g zs)
                                          ==> (?l.
                                                   k <= l /\
                                                   g = NUMPAIR J l)) /\
                                     interpretation
                                     (language {Skolems J p k})
                                     M' /\
                                     (!(v :num->A).
                                          valuation M' (v :num->A)
                                          ==> holds M' (v :num->A)
                                              (Skolems J p k)))) /\
                       (!N.
                            interpretation (language {Skolems J p k}) N /\
                            ~(Dom N = {})
                            ==> (!(v :num->A).
                                     valuation N (v :num->A) /\
                                     holds N (v :num->A)
                                     (Skolems J p k)
                                     ==> holds N (v :num->A) p)))
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [111] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "J:num"; parse_term "k:num"; parse_term "r:form"]))),36,35,110;
              (size r < 1 + size r
               ==> (!J k p.
                        size p = size r /\
                        prenex p /\
                        (!l m.
                             NUMPAIR J l,m IN functions_form p
                             ==> l < k)
                        ==> universal (Skolems J p k) /\
                            FV (Skolems J p k) = FV p /\
                            predicates_form (Skolems J p k) =
                            predicates_form p /\
                            functions_form p SUBSET
                            functions_form (Skolems J p k) /\
                            functions_form (Skolems J p k) SUBSET
                            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                            functions_form p /\
                            (!M.
                                 interpretation (language {p}) M /\
                                 ~(Dom M = {}) /\
                                 (!(v :num->A).
                                      valuation M (v :num->A)
                                      ==> holds M (v :num->A) p)
                                 ==> (?M'.
                                          Dom M' = Dom M /\
                                          Pred M' = Pred M /\
                                          (!g zs.
                                               ~(Fun M' g zs =
                                                 Fun M g zs)
                                               ==> (?l.
                                                        k <= l /\
                                                        g = NUMPAIR J l)) /\
                                          interpretation
                                          (language {Skolems J p k})
                                          M' /\
                                          (!(v :num->A).
                                               valuation M' (v :num->A)
                                               ==> holds M' (v :num->A)
                                                   (Skolems J p k)))) /\
                            (!N.
                                 interpretation
                                 (language {Skolems J p k})
                                 N /\
                                 ~(Dom N = {})
                                 ==> (!(v :num->A).
                                          valuation N (v :num->A) /\
                                          holds N (v :num->A)
                                          (Skolems J p k)
                                          ==> holds N (v :num->A) p))))
              ==> universal (Skolems J (!! x r) k) /\
                  FV (Skolems J (!! x r) k) = FV (!! x r) /\
                  predicates_form (Skolems J (!! x r) k) =
                  predicates_form (!! x r) /\
                  functions_form (!! x r) SUBSET
                  functions_form (Skolems J (!! x r) k) /\
                  functions_form (Skolems J (!! x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (!! x r) /\
                  (!M.
                       interpretation (language {!! x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (!! x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (!! x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (!! x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (!! x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (!! x r) k)
                                ==> holds N (v :num->A) (!! x r))) [112] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "r < 1 + r")]),36,35,111;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (check ((o) is_imp concl))) (SPEC (parse_term "size r")))),37,36,35,112;
            1 + size r = n
            ==> universal (Skolems J (!! x r) k) /\
                FV (Skolems J (!! x r) k) = FV (!! x r) /\
                predicates_form (Skolems J (!! x r) k) =
                predicates_form (!! x r) /\
                functions_form (!! x r) SUBSET
                functions_form (Skolems J (!! x r) k) /\
                functions_form (Skolems J (!! x r) k) SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form (!! x r) /\
                (!M.
                     interpretation (language {!! x r}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) (!! x r))
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation
                              (language {Skolems J (!! x r) k})
                              M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A)
                                       (Skolems J (!! x r) k)))) /\
                (!N.
                     interpretation (language {Skolems J (!! x r) k}) N /\
                     ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A)
                              (Skolems J (!! x r) k)
                              ==> holds N (v :num->A) (!! x r))) [113] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,33,32,34;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SIZE]),4,33,32,113;
          !x r.
              prenex r
              ==> (!l m.
                       NUMPAIR J l,m IN functions_form (?? x r)
                       ==> l < k)
              ==> size (?? x r) = n
              ==> universal (Skolems J (?? x r) k) /\
                  FV (Skolems J (?? x r) k) = FV (?? x r) /\
                  predicates_form (Skolems J (?? x r) k) =
                  predicates_form (?? x r) /\
                  functions_form (?? x r) SUBSET
                  functions_form (Skolems J (?? x r) k) /\
                  functions_form (Skolems J (?? x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (?? x r) /\
                  (!M.
                       interpretation (language {?? x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (?? x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (?? x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (?? x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (?? x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (?? x r) k)
                                ==> holds N (v :num->A) (?? x r))) [114]
          proof
            let x be num;
            let r be form;
            assume prenex r [115];
            assume !l m.
                       NUMPAIR J l,m IN functions_form (?? x r)
                       ==> l < k [116];
            prenex r
            ==> (!l m.
                     NUMPAIR J l,m IN functions_form (?? x r) ==> l < k)
            ==> (!m.
                     m < 3 + size r
                     ==> (!J k p.
                              size p = m /\
                              prenex p /\
                              (!l m.
                                   NUMPAIR J l,m IN functions_form p
                                   ==> l < k)
                              ==> universal (Skolems J p k) /\
                                  FV (Skolems J p k) = FV p /\
                                  predicates_form (Skolems J p k) =
                                  predicates_form p /\
                                  functions_form p SUBSET
                                  functions_form (Skolems J p k) /\
                                  functions_form (Skolems J p k) SUBSET
                                  {NUMPAIR j l,m | j,l,m | j = J /\
                                                           k <= l} UNION
                                  functions_form p /\
                                  (!M.
                                       interpretation (language {p}) M /\
                                       ~(Dom M = {}) /\
                                       (!(v :num->A).
                                            valuation M (v :num->A)
                                            ==> holds M (v :num->A) p)
                                       ==> (?M'.
                                                Dom M' = Dom M /\
                                                Pred M' = Pred M /\
                                                (!g zs.
                                                     ~(Fun M' g zs =
                                                       Fun M g zs)
                                                     ==> (?l.
                                                              k <= l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                interpretation
                                                (language
                                                {Skolems J p k})
                                                M' /\
                                                (!(v :num->A).
                                                     valuation M'
                                                     (v :num->A)
                                                     ==> holds M'
                                                         (v :num->A)
                                                         (Skolems J p
                                                         k)))) /\
                                  (!N.
                                       interpretation
                                       (language {Skolems J p k})
                                       N /\
                                       ~(Dom N = {})
                                       ==> (!(v :num->A).
                                                valuation N (v :num->A) /\
                                                holds N (v :num->A)
                                                (Skolems J p k)
                                                ==> holds N (v :num->A)
                                                    p))))
            ==> universal (Skolems J (?? x r) k) /\
                FV (Skolems J (?? x r) k) = FV (?? x r) /\
                predicates_form (Skolems J (?? x r) k) =
                predicates_form (?? x r) /\
                functions_form (?? x r) SUBSET
                functions_form (Skolems J (?? x r) k) /\
                functions_form (Skolems J (?? x r) k) SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form (?? x r) /\
                (!M.
                     interpretation (language {?? x r}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) (?? x r))
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation
                              (language {Skolems J (?? x r) k})
                              M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A)
                                       (Skolems J (?? x r) k)))) /\
                (!N.
                     interpretation (language {Skolems J (?? x r) k}) N /\
                     ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A)
                              (Skolems J (?? x r) k)
                              ==> holds N (v :num->A) (?? x r))) [117]
            proof
              assume prenex r [118];
              assume !l m.
                         NUMPAIR J l,m IN functions_form (?? x r)
                         ==> l < k [119];
              assume !m.
                         m < 3 + size r
                         ==> (!J k p.
                                  size p = m /\
                                  prenex p /\
                                  (!l m.
                                       NUMPAIR J l,m IN
                                       functions_form p
                                       ==> l < k)
                                  ==> universal (Skolems J p k) /\
                                      FV (Skolems J p k) = FV p /\
                                      predicates_form (Skolems J p k) =
                                      predicates_form p /\
                                      functions_form p SUBSET
                                      functions_form (Skolems J p k) /\
                                      functions_form (Skolems J p k) SUBSET
                                      {NUMPAIR j l,m | j,l,m | 
                                      j = J /\
                                      k <= l} UNION
                                      functions_form p /\
                                      (!M.
                                           interpretation
                                           (language {p})
                                           M /\
                                           ~(Dom M = {}) /\
                                           (!(v :num->A).
                                                valuation M (v :num->A)
                                                ==> holds M (v :num->A)
                                                    p)
                                           ==> (?M'.
                                                    Dom M' = Dom M /\
                                                    Pred M' = Pred M /\
                                                    (!g zs.
                                                         ~(Fun M' g zs =
                                                           Fun M g zs)
                                                         ==> (?l.
                                                              k <= l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                    interpretation
                                                    (language
                                                    {Skolems J p k})
                                                    M' /\
                                                    (!(v :num->A).
                                                         valuation M'
                                                         (v :num->A)
                                                         ==> holds M'
                                                             (v :num->A)
                                                             (Skolems J
                                                              p
                                                             k)))) /\
                                      (!N.
                                           interpretation
                                           (language {Skolems J p k})
                                           N /\
                                           ~(Dom N = {})
                                           ==> (!(v :num->A).
                                                    valuation N
                                                    (v :num->A) /\
                                                    holds N (v :num->A)
                                                    (Skolems J p k)
                                                    ==> holds N
                                                        (v :num->A)
                                                        p))) [120];
              ~(NUMPAIR J k,CARD (FV (?? x r)) IN
                functions_form (?? x r)) [121] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_REFL]),120,119,118;
              prenex (?? x r) /\
              ~(NUMPAIR J k,CARD (FV (?? x r)) IN
                functions_form (?? x r)) [122] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PRENEX]),120,119,118,121;
              (!N.
                   interpretation
                   (language {Skolem1 (NUMPAIR J k) x r})
                   N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A)
                            (Skolem1 (NUMPAIR J k) x r)
                            ==> holds N (v :num->A) (?? x r)))
              ==> (!M.
                       interpretation (language {r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (?? x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(g = NUMPAIR J k) \/
                                     ~(LENGTH zs = CARD (FV (?? x r)))
                                     ==> Fun M' g zs = Fun M g zs) /\
                                interpretation
                                (language {Skolem1 (NUMPAIR J k) x r})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolem1 (NUMPAIR J k) x r))))
              ==> functions_form (Skolem1 (NUMPAIR J k) x r) SUBSET
                  (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                  functions_form (?? x r)
              ==> functions_form (?? x r) SUBSET
                  functions_form (Skolem1 (NUMPAIR J k) x r)
              ==> predicates_form (Skolem1 (NUMPAIR J k) x r) =
                  predicates_form (?? x r)
              ==> size (Skolem1 (NUMPAIR J k) x r) < size (?? x r)
              ==> FV (Skolem1 (NUMPAIR J k) x r) = FV (?? x r)
              ==> prenex (Skolem1 (NUMPAIR J k) x r)
              ==> universal (Skolems J (?? x r) k) /\
                  FV (Skolems J (?? x r) k) = FV (?? x r) /\
                  predicates_form (Skolems J (?? x r) k) =
                  predicates_form (?? x r) /\
                  functions_form (?? x r) SUBSET
                  functions_form (Skolems J (?? x r) k) /\
                  functions_form (Skolems J (?? x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (?? x r) /\
                  (!M.
                       interpretation (language {?? x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (?? x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (?? x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (?? x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (?? x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (?? x r) k)
                                ==> holds N (v :num->A) (?? x r))) [123]
              proof
                assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           interpretation
                           (language {Skolem1 (NUMPAIR J k) x r})
                           (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                           ~(Dom
                             (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {})
                           ==> (!v.
                                    valuation
                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v /\
                                    holds
                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v
                                    (Skolem1 (NUMPAIR J k) x r)
                                    ==> holds
                                        (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        (?? x r)) [124];
                assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                           interpretation (language {r})
                           (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                           ~(Dom
                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                             {}) /\
                           (!v.
                                valuation
                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                v
                                ==> holds
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v
                                    (?? x r))
                           ==> (?M'.
                                    Dom M' =
                                    Dom
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                    Pred M' =
                                    Pred
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                    (!g zs.
                                         ~(g = NUMPAIR J k) \/
                                         ~(LENGTH zs =
                                           CARD (FV (?? x r)))
                                         ==> Fun M' g zs =
                                             Fun
                                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                             g
                                             zs) /\
                                    interpretation
                                    (language
                                    {Skolem1 (NUMPAIR J k) x r})
                                    M' /\
                                    (!v.
                                         valuation M' v
                                         ==> holds M' v
                                             (Skolem1 (NUMPAIR J k) x
                                             r))) [125];
                assume functions_form (Skolem1 (NUMPAIR J k) x r) SUBSET
                       (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                       functions_form (?? x r) [126];
                assume functions_form (?? x r) SUBSET
                       functions_form (Skolem1 (NUMPAIR J k) x r) [127];
                assume predicates_form (Skolem1 (NUMPAIR J k) x r) =
                       predicates_form (?? x r) [128];
                assume size (Skolem1 (NUMPAIR J k) x r) < size (?? x r) [129];
                assume FV (Skolem1 (NUMPAIR J k) x r) = FV (?? x r) [130];
                assume prenex (Skolem1 (NUMPAIR J k) x r) [131];
                !q.
                    Skolem1 (NUMPAIR J k) x r = q
                    ==> (!N.
                             interpretation (language {q}) N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A) q
                                      ==> holds N (v :num->A) (?? x r)))
                    ==> (!M.
                             interpretation (language {r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(g = NUMPAIR J k) \/
                                           ~(LENGTH zs =
                                             CARD (FV (?? x r)))
                                           ==> Fun M' g zs = Fun M g zs) /\
                                      interpretation (language {q}) M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A) q)))
                    ==> functions_form q SUBSET
                        (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                        functions_form (?? x r)
                    ==> functions_form (?? x r) SUBSET functions_form q
                    ==> predicates_form q = predicates_form (?? x r)
                    ==> size q < size (?? x r)
                    ==> FV q = FV (?? x r)
                    ==> prenex q
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [132]
                proof
                  let q be form;
                  assume Skolem1 (NUMPAIR J k) x r = q [133];
                  assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             interpretation (language {q})
                             (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                             ~(Dom
                               (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                               {})
                             ==> (!v.
                                      valuation
                                      (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v /\
                                      holds
                                      (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v
                                      q
                                      ==> holds
                                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          v
                                          (?? x r)) [134];
                  assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                             interpretation (language {r})
                             (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                             ~(Dom
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                               {}) /\
                             (!v.
                                  valuation
                                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                  v
                                  ==> holds
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v
                                      (?? x r))
                             ==> (?M'.
                                      Dom M' =
                                      Dom
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                      Pred M' =
                                      Pred
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                      (!g zs.
                                           ~(g = NUMPAIR J k) \/
                                           ~(LENGTH zs =
                                             CARD (FV (?? x r)))
                                           ==> Fun M' g zs =
                                               Fun
                                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                               g
                                               zs) /\
                                      interpretation (language {q}) M' /\
                                      (!v.
                                           valuation M' v
                                           ==> holds M' v q)) [135];
                  assume functions_form q SUBSET
                         (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                         functions_form (?? x r) [136];
                  assume functions_form (?? x r) SUBSET
                         functions_form q [137];
                  assume predicates_form q = predicates_form (?? x r) [138];
                  assume size q < size (?? x r) [139];
                  assume FV q = FV (?? x r) [140];
                  assume prenex q [141];
                  Skolem1 (NUMPAIR J k) x r = q
                  ==> (!N.
                           interpretation (language {q}) N /\
                           ~(Dom N = {})
                           ==> (!(v :num->A).
                                    valuation N (v :num->A) /\
                                    holds N (v :num->A) q
                                    ==> holds N (v :num->A) (?? x r)))
                  ==> (!M.
                           interpretation (language {r}) M /\
                           ~(Dom M = {}) /\
                           (!(v :num->A).
                                valuation M (v :num->A)
                                ==> holds M (v :num->A) (?? x r))
                           ==> (?M'.
                                    Dom M' = Dom M /\
                                    Pred M' = Pred M /\
                                    (!g zs.
                                         ~(g = NUMPAIR J k) \/
                                         ~(LENGTH zs =
                                           CARD (FV (?? x r)))
                                         ==> Fun M' g zs = Fun M g zs) /\
                                    interpretation (language {q}) M' /\
                                    (!(v :num->A).
                                         valuation M' (v :num->A)
                                         ==> holds M' (v :num->A) q)))
                  ==> functions_form q SUBSET
                      (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                      functions_form (?? x r)
                  ==> functions_form (?? x r) SUBSET functions_form q
                  ==> predicates_form q = predicates_form (?? x r)
                  ==> size q < 3 + size r
                  ==> (size q < 3 + size r
                       ==> (!J k p.
                                size p = size q /\
                                prenex p /\
                                (!l m.
                                     NUMPAIR J l,m IN functions_form p
                                     ==> l < k)
                                ==> universal (Skolems J p k) /\
                                    FV (Skolems J p k) = FV p /\
                                    predicates_form (Skolems J p k) =
                                    predicates_form p /\
                                    functions_form p SUBSET
                                    functions_form (Skolems J p k) /\
                                    functions_form (Skolems J p k) SUBSET
                                    {NUMPAIR j l,m | j,l,m | j = J /\
                                                             k <= l} UNION
                                    functions_form p /\
                                    (!M.
                                         interpretation (language {p})
                                         M /\
                                         ~(Dom M = {}) /\
                                         (!(v :num->A).
                                              valuation M (v :num->A)
                                              ==> holds M (v :num->A) p)
                                         ==> (?M'.
                                                  Dom M' = Dom M /\
                                                  Pred M' = Pred M /\
                                                  (!g zs.
                                                       ~(Fun M' g zs =
                                                         Fun M g zs)
                                                       ==> (?l.
                                                              k <= l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                  interpretation
                                                  (language
                                                  {Skolems J p k})
                                                  M' /\
                                                  (!(v :num->A).
                                                       valuation M'
                                                       (v :num->A)
                                                       ==> holds M'
                                                           (v :num->A)
                                                           (Skolems J p
                                                           k)))) /\
                                    (!N.
                                         interpretation
                                         (language {Skolems J p k})
                                         N /\
                                         ~(Dom N = {})
                                         ==> (!(v :num->A).
                                                  valuation N
                                                  (v :num->A) /\
                                                  holds N (v :num->A)
                                                  (Skolems J p k)
                                                  ==> holds N
                                                      (v :num->A)
                                                      p))))
                  ==> universal (Skolems J (?? x r) k) /\
                      FV (Skolems J (?? x r) k) = FV (?? x r) /\
                      predicates_form (Skolems J (?? x r) k) =
                      predicates_form (?? x r) /\
                      functions_form (?? x r) SUBSET
                      functions_form (Skolems J (?? x r) k) /\
                      functions_form (Skolems J (?? x r) k) SUBSET
                      {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                      functions_form (?? x r) /\
                      (!M.
                           interpretation (language {?? x r}) M /\
                           ~(Dom M = {}) /\
                           (!(v :num->A).
                                valuation M (v :num->A)
                                ==> holds M (v :num->A) (?? x r))
                           ==> (?M'.
                                    Dom M' = Dom M /\
                                    Pred M' = Pred M /\
                                    (!g zs.
                                         ~(Fun M' g zs = Fun M g zs)
                                         ==> (?l.
                                                  k <= l /\
                                                  g = NUMPAIR J l)) /\
                                    interpretation
                                    (language {Skolems J (?? x r) k})
                                    M' /\
                                    (!(v :num->A).
                                         valuation M' (v :num->A)
                                         ==> holds M' (v :num->A)
                                             (Skolems J (?? x r) k)))) /\
                      (!N.
                           interpretation
                           (language {Skolems J (?? x r) k})
                           N /\
                           ~(Dom N = {})
                           ==> (!(v :num->A).
                                    valuation N (v :num->A) /\
                                    holds N (v :num->A)
                                    (Skolems J (?? x r) k)
                                    ==> holds N (v :num->A) (?? x r))) [142]
                  proof
                    assume Skolem1 (NUMPAIR J k) x r = q [143];
                    assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                               interpretation (language {q})
                               (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                               ~(Dom
                                 (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                 {})
                               ==> (!v.
                                        valuation
                                        (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v /\
                                        holds
                                        (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        q
                                        ==> holds
                                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            (?? x r)) [144];
                    assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                               interpretation (language {r})
                               (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                               ~(Dom
                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                 {}) /\
                               (!v.
                                    valuation
                                    (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                    v
                                    ==> holds
                                        (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        (?? x r))
                               ==> (?M'.
                                        Dom M' =
                                        Dom
                                        (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                        Pred M' =
                                        Pred
                                        (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                        (!g zs.
                                             ~(g = NUMPAIR J k) \/
                                             ~(LENGTH zs =
                                               CARD (FV (?? x r)))
                                             ==> Fun M' g zs =
                                                 Fun
                                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                 g
                                                 zs) /\
                                        interpretation (language {q})
                                        M' /\
                                        (!v.
                                             valuation M' v
                                             ==> holds M' v q)) [145];
                    assume functions_form q SUBSET
                           (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                           functions_form (?? x r) [146];
                    assume functions_form (?? x r) SUBSET
                           functions_form q [147];
                    assume predicates_form q = predicates_form (?? x r) [148];
                    assume size q < 3 + size r [149];
                    !m l.
                        NUMPAIR J l,m IN functions_form q
                        ==> l = k \/ l < k [150]
                    proof
                      let m l be num;
                      Skolem1 (NUMPAIR J k) x r = q
                      ==> (!N.
                               interpretation (language {q}) N /\
                               ~(Dom N = {})
                               ==> (!(v :num->A).
                                        valuation N (v :num->A) /\
                                        holds N (v :num->A) q
                                        ==> holds N (v :num->A)
                                            (?? x r)))
                      ==> (!M.
                               interpretation (language {r}) M /\
                               ~(Dom M = {}) /\
                               (!(v :num->A).
                                    valuation M (v :num->A)
                                    ==> holds M (v :num->A) (?? x r))
                               ==> (?M'.
                                        Dom M' = Dom M /\
                                        Pred M' = Pred M /\
                                        (!g zs.
                                             ~(g = NUMPAIR J k) \/
                                             ~(LENGTH zs =
                                               CARD (FV (?? x r)))
                                             ==> Fun M' g zs =
                                                 Fun M g zs) /\
                                        interpretation (language {q})
                                        M' /\
                                        (!(v :num->A).
                                             valuation M' (v :num->A)
                                             ==> holds M' (v :num->A) q)))
                      ==> (!x'.
                               x' IN functions_form q
                               ==> x' IN
                                   (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                                   functions_form (?? x r))
                      ==> (!x'.
                               x' IN functions_form (?? x r)
                               ==> x' IN functions_form q)
                      ==> NUMPAIR J l,m IN functions_form q
                      ==> l = k \/ l < k [151]
                      proof
                        assume Skolem1 (NUMPAIR J k) x r = q [152];
                        assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   interpretation (language {q})
                                   (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                   ~(Dom
                                     (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                     {})
                                   ==> (!v.
                                            valuation
                                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v /\
                                            holds
                                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            q
                                            ==> holds
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                (?? x r)) [153];
                        assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   interpretation (language {r})
                                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                   ~(Dom
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                     {}) /\
                                   (!v.
                                        valuation
                                        (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        ==> holds
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            (?? x r))
                                   ==> (?M'.
                                            Dom M' =
                                            Dom
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                            Pred M' =
                                            Pred
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                            (!g zs.
                                                 ~(g = NUMPAIR J k) \/
                                                 ~(LENGTH zs =
                                                   CARD (FV (?? x r)))
                                                 ==> Fun M' g zs =
                                                     Fun
                                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                     g
                                                     zs) /\
                                            interpretation
                                            (language {q})
                                            M' /\
                                            (!v.
                                                 valuation M' v
                                                 ==> holds M' v q)) [154];
                        assume !x'.
                                   x' IN functions_form q
                                   ==> x' IN
                                       (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                                       functions_form (?? x r) [155];
                        assume !x'.
                                   x' IN functions_form (?? x r)
                                   ==> x' IN functions_form q [156];
                        l = k /\ m = CARD (FV (?? x r)) \/
                        NUMPAIR J l,m IN functions_form (?? x r)
                        ==> l = k \/ l < k [157] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),119,118,141,140,149,148,156,155,154,153,152;
                        NUMPAIR J l,m IN
                        (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                        functions_form (?? x r)
                        ==> l = k \/ l < k [158] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NUMPAIR_INJ; PAIR_EQ]),119,118,141,140,149,148,156,155,154,153,152,157;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),119,118,141,140,149,148,156,155,154,153,152,158;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET])),119,118,141,140,149,148,147,146,145,144,143,151;
                    !l m.
                        NUMPAIR J l,m IN functions_form q
                        ==> l = k \/ l < k [159] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),119,118,141,140,149,148,147,146,145,144,143,150;
                    (!N.
                         interpretation
                         (language {Skolems J q (SUC k)})
                         N /\
                         ~(Dom N = {})
                         ==> (!(v :num->A).
                                  valuation N (v :num->A) /\
                                  holds N (v :num->A)
                                  (Skolems J q (SUC k))
                                  ==> holds N (v :num->A) q))
                    ==> (!M.
                             interpretation (language {q}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) q)
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    SUC k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J q (SUC k)})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J q (SUC k)))))
                    ==> functions_form (Skolems J q (SUC k)) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ SUC k <= l} UNION
                        functions_form q
                    ==> functions_form q SUBSET
                        functions_form (Skolems J q (SUC k))
                    ==> predicates_form (Skolems J q (SUC k)) =
                        predicates_form (?? x r)
                    ==> FV (Skolems J q (SUC k)) = FV (?? x r)
                    ==> universal (Skolems J q (SUC k))
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [160]
                    proof
                      assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                 interpretation
                                 (language {Skolems J q (SUC k)})
                                 (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                 ~(Dom
                                   (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                   {})
                                 ==> (!v.
                                          valuation
                                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          v /\
                                          holds
                                          (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          v
                                          (Skolems J q (SUC k))
                                          ==> holds
                                              (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                              v
                                              q) [161];
                      assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                 interpretation (language {q})
                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                 ~(Dom
                                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                   {}) /\
                                 (!v.
                                      valuation
                                      (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                      v
                                      ==> holds
                                          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                          v
                                          q)
                                 ==> (?M'.
                                          Dom M' =
                                          Dom
                                          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                          Pred M' =
                                          Pred
                                          (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                          (!g zs.
                                               ~(Fun M' g zs =
                                                 Fun
                                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                 g
                                                 zs)
                                               ==> (?l.
                                                        SUC k <= l /\
                                                        g = NUMPAIR J l)) /\
                                          interpretation
                                          (language
                                          {Skolems J q (SUC k)})
                                          M' /\
                                          (!v.
                                               valuation M' v
                                               ==> holds M' v
                                                   (Skolems J q
                                                   (SUC k)))) [162];
                      assume functions_form (Skolems J q (SUC k)) SUBSET
                             {NUMPAIR j l,m | j,l,m | j = J /\
                                                      SUC k <= l} UNION
                             functions_form q [163];
                      assume functions_form q SUBSET
                             functions_form (Skolems J q (SUC k)) [164];
                      assume predicates_form (Skolems J q (SUC k)) =
                             predicates_form (?? x r) [165];
                      assume FV (Skolems J q (SUC k)) = FV (?? x r) [166];
                      assume universal (Skolems J q (SUC k)) [167];
                      PPAT (\x q. !! x (Skolems J q k))
                      (\x q.
                           Skolems J (Skolem1 (NUMPAIR J k) x q)
                           (SUC k))
                      (\p. p)
                      (?? x r) =
                      Skolems J (Skolem1 (NUMPAIR J k) x r) (SUC k) [168] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [PPAT]),119,118,141,140,149,148,147,146,145,144,143,167,166,165,164,163,162,161;
                      Skolems J (?? x r) k =
                      Skolems J (Skolem1 (NUMPAIR J k) x r) (SUC k) [169] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [Skolems_DEF]),119,118,141,140,149,148,147,146,145,144,143,167,166,165,164,163,162,161,168;
                      Skolems J (?? x r) k = Skolems J q (SUC k) [170] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "q"),119,118,141,140,149,148,147,146,145,144,143,167,166,165,164,163,162,161,169;
                      !s.
                          Skolems J q (SUC k) = s
                          ==> (!N.
                                   interpretation (language {s}) N /\
                                   ~(Dom N = {})
                                   ==> (!(v :num->A).
                                            valuation N (v :num->A) /\
                                            holds N (v :num->A) s
                                            ==> holds N (v :num->A) q))
                          ==> (!M.
                                   interpretation (language {q}) M /\
                                   ~(Dom M = {}) /\
                                   (!(v :num->A).
                                        valuation M (v :num->A)
                                        ==> holds M (v :num->A) q)
                                   ==> (?M'.
                                            Dom M' = Dom M /\
                                            Pred M' = Pred M /\
                                            (!g zs.
                                                 ~(Fun M' g zs =
                                                   Fun M g zs)
                                                 ==> (?l.
                                                          SUC k <= l /\
                                                          g =
                                                          NUMPAIR J l)) /\
                                            interpretation
                                            (language {s})
                                            M' /\
                                            (!(v :num->A).
                                                 valuation M'
                                                 (v :num->A)
                                                 ==> holds M'
                                                     (v :num->A)
                                                     s)))
                          ==> functions_form s SUBSET
                              {NUMPAIR j l,m | j,l,m | j = J /\
                                                       SUC k <= l} UNION
                              functions_form q
                          ==> functions_form q SUBSET functions_form s
                          ==> predicates_form s =
                              predicates_form (?? x r)
                          ==> FV s = FV (?? x r)
                          ==> universal s
                          ==> universal s /\
                              FV s = FV (?? x r) /\
                              predicates_form s =
                              predicates_form (?? x r) /\
                              functions_form (?? x r) SUBSET
                              functions_form s /\
                              functions_form s SUBSET
                              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                              functions_form (?? x r) /\
                              (!M.
                                   interpretation (language {?? x r}) M /\
                                   ~(Dom M = {}) /\
                                   (!(v :num->A).
                                        valuation M (v :num->A)
                                        ==> holds M (v :num->A)
                                            (?? x r))
                                   ==> (?M'.
                                            Dom M' = Dom M /\
                                            Pred M' = Pred M /\
                                            (!g zs.
                                                 ~(Fun M' g zs =
                                                   Fun M g zs)
                                                 ==> (?l.
                                                          k <= l /\
                                                          g =
                                                          NUMPAIR J l)) /\
                                            interpretation
                                            (language {s})
                                            M' /\
                                            (!(v :num->A).
                                                 valuation M'
                                                 (v :num->A)
                                                 ==> holds M'
                                                     (v :num->A)
                                                     s))) /\
                              (!N.
                                   interpretation (language {s}) N /\
                                   ~(Dom N = {})
                                   ==> (!(v :num->A).
                                            valuation N (v :num->A) /\
                                            holds N (v :num->A) s
                                            ==> holds N (v :num->A)
                                                (?? x r))) [171]
                      proof
                        let s be form;
                        assume Skolems J q (SUC k) = s [172];
                        assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   interpretation (language {s})
                                   (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                   ~(Dom
                                     (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                     {})
                                   ==> (!v.
                                            valuation
                                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v /\
                                            holds
                                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            s
                                            ==> holds
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                q) [173];
                        assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                   interpretation (language {q})
                                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                   ~(Dom
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                     {}) /\
                                   (!v.
                                        valuation
                                        (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                        v
                                        ==> holds
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            q)
                                   ==> (?M'.
                                            Dom M' =
                                            Dom
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                            Pred M' =
                                            Pred
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                            (!g zs.
                                                 ~(Fun M' g zs =
                                                   Fun
                                                   (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                   g
                                                   zs)
                                                 ==> (?l.
                                                          SUC k <= l /\
                                                          g =
                                                          NUMPAIR J l)) /\
                                            interpretation
                                            (language {s})
                                            M' /\
                                            (!v.
                                                 valuation M' v
                                                 ==> holds M' v s)) [174];
                        assume functions_form s SUBSET
                               {NUMPAIR j l,m | j,l,m | j = J /\
                                                        SUC k <= l} UNION
                               functions_form q [175];
                        assume functions_form q SUBSET functions_form s [176];
                        assume predicates_form s =
                               predicates_form (?? x r) [177];
                        assume FV s = FV (?? x r) [178];
                        assume universal s [179];
                        functions_form (?? x r) SUBSET functions_form s [180] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET_TRANS]),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172;
                        (!x'.
                             x' IN functions_form q
                             ==> x' = NUMPAIR J k,CARD (FV (?? x r)) \/
                                 x' IN functions_form (?? x r))
                        ==> (!x.
                                 x IN functions_form s
                                 ==> (?j l m.
                                          (j = J /\ SUC k <= l) /\
                                          x = NUMPAIR j l,m) \/
                                     x IN functions_form q)
                        ==> (!x'.
                                 x' IN functions_form s
                                 ==> (?j l m.
                                          (j = J /\ k <= l) /\
                                          x' = NUMPAIR j l,m) \/
                                     x' IN functions_form (?? x r)) [181] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC
  [NUMPAIR_INJ; ARITH_RULE (parse_term "SUC k <= l ==> k <= l"); LE_REFL]),119,118,141,140,149,148,147,145,144,143,179,178,177,176,174,173,172;
                        functions_form q SUBSET
                        (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                        functions_form (?? x r)
                        ==> functions_form s SUBSET
                            {NUMPAIR j l,m | j,l,m | j = J /\
                                                     SUC k <= l} UNION
                            functions_form q
                        ==> functions_form s SUBSET
                            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                            functions_form (?? x r) [182] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; IN_UNION; IN_ELIM_THM]),119,118,141,140,149,148,147,145,144,143,179,178,177,176,174,173,172,181;
                        functions_form s SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ SUC k <= l} UNION
                        functions_form q
                        ==> functions_form s SUBSET
                            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                            functions_form (?? x r) [183] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "functions_form q SUBSET\n          (NUMPAIR J k,CARD (FV (?? x r))) INSERT functions_form (?? x r)")),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,174,173,172,182;
                        functions_form s SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) [184] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "functions_form s SUBSET\n                 {NUMPAIR j l,m | j,l,m | (j = J) /\\ SUC k <= l} UNION\n                 functions_form q")),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,183;
                        !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                            (!v.
                                 valuation
                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 v
                                 ==> holds
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     v
                                     (?? x r))
                            ==> ~(Dom
                                  (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                  {})
                            ==> interpretation (language {?? x r})
                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                            ==> (?M'.
                                     Dom M' =
                                     Dom
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     Pred M' =
                                     Pred
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     (!g zs.
                                          ~(Fun M' g zs =
                                            Fun
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            g
                                            zs)
                                          ==> (?l.
                                                   k <= l /\
                                                   g = NUMPAIR J l)) /\
                                     interpretation (language {s}) M' /\
                                     (!v.
                                          valuation M' v
                                          ==> holds M' v s)) [185]
                        proof
                          let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                          assume !v.
                                     valuation M v
                                     ==> holds M v (?? x r) [186];
                          assume ~(Dom M = {}) [187];
                          assume interpretation (language {?? x r}) M [188];
                          (!(v :num->A).
                               valuation M (v :num->A)
                               ==> holds M (v :num->A)
                                   (!! x (r --> False) --> False))
                          ==> ~(Dom M = {})
                          ==> interpretation
                              (functions_form r,predicates_form r)
                              M
                          ==> Skolems J q (SUC k) = s
                          ==> (!N.
                                   interpretation
                                   (functions_form s,predicates_form s)
                                   N /\
                                   ~(Dom N = {})
                                   ==> (!(v :num->A).
                                            valuation N (v :num->A) /\
                                            holds N (v :num->A) s
                                            ==> holds N (v :num->A) q))
                          ==> (!M.
                                   interpretation
                                   (functions_form q,predicates_form q)
                                   M /\
                                   ~(Dom M = {}) /\
                                   (!(v :num->A).
                                        valuation M (v :num->A)
                                        ==> holds M (v :num->A) q)
                                   ==> (?M'.
                                            Dom M' = Dom M /\
                                            Pred M' = Pred M /\
                                            (!g zs.
                                                 ~(Fun M' g zs =
                                                   Fun M g zs)
                                                 ==> (?l.
                                                          SUC k <= l /\
                                                          g =
                                                          NUMPAIR J l)) /\
                                            interpretation
                                            (functions_form s,
                                             predicates_form s)
                                            M' /\
                                            (!(v :num->A).
                                                 valuation M'
                                                 (v :num->A)
                                                 ==> holds M'
                                                     (v :num->A)
                                                     s)))
                          ==> functions_form s SUBSET
                              {NUMPAIR j l,m | j,l,m | j = J /\
                                                       SUC k <= l} UNION
                              functions_form q
                          ==> functions_form q SUBSET functions_form s
                          ==> predicates_form s = predicates_form r
                          ==> FV s = FV (!! x (r --> False) --> False)
                          ==> universal s
                          ==> Skolem1 (NUMPAIR J k) x r = q
                          ==> (!N.
                                   interpretation
                                   (functions_form q,predicates_form q)
                                   N /\
                                   ~(Dom N = {})
                                   ==> (!(v :num->A).
                                            valuation N (v :num->A) /\
                                            holds N (v :num->A) q
                                            ==> holds N (v :num->A)
                                                (!! x (r --> False) -->
                                                 False)))
                          ==> (!M.
                                   interpretation
                                   (functions_form r,predicates_form r)
                                   M /\
                                   ~(Dom M = {}) /\
                                   (!(v :num->A).
                                        valuation M (v :num->A)
                                        ==> holds M (v :num->A)
                                            (!! x (r --> False) -->
                                             False))
                                   ==> (?M'.
                                            Dom M' = Dom M /\
                                            Pred M' = Pred M /\
                                            (!g zs.
                                                 ~(g = NUMPAIR J k) \/
                                                 ~(LENGTH zs =
                                                   CARD
                                                   (FV
                                                   (!! x (r --> False) -->
                                                    False)))
                                                 ==> Fun M' g zs =
                                                     Fun M g zs) /\
                                            interpretation
                                            (functions_form q,
                                             predicates_form q)
                                            M' /\
                                            (!(v :num->A).
                                                 valuation M'
                                                 (v :num->A)
                                                 ==> holds M'
                                                     (v :num->A)
                                                     q)))
                          ==> functions_form q SUBSET
                              (NUMPAIR J k,
                               CARD (FV (!! x (r --> False) --> False))) INSERT
                              functions_form r
                          ==> functions_form r SUBSET functions_form q
                          ==> predicates_form q = predicates_form r
                          ==> size q < 3 + size r
                          ==> FV q = FV (!! x (r --> False) --> False)
                          ==> prenex q
                          ==> prenex r
                          ==> (!l m.
                                   NUMPAIR J l,m IN functions_form r
                                   ==> l < k)
                          ==> interpretation (language {r}) M [189]
                          proof
                            assume !v.
                                       valuation M v
                                       ==> holds M v
                                           (!! x (r --> False) -->
                                            False) [190];
                            assume ~(Dom M = {}) [191];
                            assume interpretation
                                   (functions_form r,predicates_form r)
                                   M [192];
                            assume Skolems J q (SUC k) = s [193];
                            assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                       interpretation
                                       (functions_form s,
                                        predicates_form s)
                                       (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                       ~(Dom
                                         (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {})
                                       ==> (!v.
                                                valuation
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v /\
                                                holds
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                s
                                                ==> holds
                                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    v
                                                    q) [194];
                            assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                       interpretation
                                       (functions_form q,
                                        predicates_form q)
                                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                       ~(Dom
                                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {}) /\
                                       (!v.
                                            valuation
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            ==> holds
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                q)
                                       ==> (?M'.
                                                Dom M' =
                                                Dom
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                                Pred M' =
                                                Pred
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                                (!g zs.
                                                     ~(Fun M' g zs =
                                                       Fun
                                                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                       g
                                                       zs)
                                                     ==> (?l.
                                                              SUC k <=
                                                              l /\
                                                              g =
                                                              NUMPAIR J
                                                              l)) /\
                                                interpretation
                                                (functions_form s,
                                                 predicates_form s)
                                                M' /\
                                                (!v.
                                                     valuation M' v
                                                     ==> holds M' v s)) [195];
                            assume functions_form s SUBSET
                                   {NUMPAIR j l,m | j,l,m | j = J /\
                                                            SUC k <= l} UNION
                                   functions_form q [196];
                            assume functions_form q SUBSET
                                   functions_form s [197];
                            assume predicates_form s =
                                   predicates_form r [198];
                            assume FV s =
                                   FV (!! x (r --> False) --> False) [199];
                            assume universal s [200];
                            assume Skolem1 (NUMPAIR J k) x r = q [201];
                            assume !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                       interpretation
                                       (functions_form q,
                                        predicates_form q)
                                       (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                       ~(Dom
                                         (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {})
                                       ==> (!v.
                                                valuation
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v /\
                                                holds
                                                (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                q
                                                ==> holds
                                                    (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                    v
                                                    (!! x (r --> False) -->
                                                     False)) [202];
                            assume !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                                       interpretation
                                       (functions_form r,
                                        predicates_form r)
                                       (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                       ~(Dom
                                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                                         {}) /\
                                       (!v.
                                            valuation
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            v
                                            ==> holds
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                v
                                                (!! x (r --> False) -->
                                                 False))
                                       ==> (?M'.
                                                Dom M' =
                                                Dom
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                                Pred M' =
                                                Pred
                                                (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                                (!g zs.
                                                     ~(g = NUMPAIR J k) \/
                                                     ~(LENGTH zs =
                                                       CARD
                                                       (FV
                                                       (!! x
                                                        (r --> False) -->
                                                        False)))
                                                     ==> Fun M' g zs =
                                                         Fun
                                                         (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                                         g
                                                         zs) /\
                                                interpretation
                                                (functions_form q,
                                                 predicates_form q)
                                                M' /\
                                                (!v.
                                                     valuation M' v
                                                     ==> holds M' v q)) [203];
                            assume functions_form q SUBSET
                                   (NUMPAIR J k,
                                    CARD
                                    (FV (!! x (r --> False) --> False))) INSERT
                                   functions_form r [204];
                            assume functions_form r SUBSET
                                   functions_form q [205];
                            assume predicates_form q =
                                   predicates_form r [206];
                            assume size q < 3 + size r [207];
                            assume FV q =
                                   FV (!! x (r --> False) --> False) [208];
                            assume prenex q [209];
                            assume prenex r [210];
                            assume !l m.
                                       NUMPAIR J l,m IN
                                       functions_form r
                                       ==> l < k [211];
                            qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LANGUAGE_1]),211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195,194,193,192,191,190;
                          interpretation (language {r}) M [212] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE
     [LANGUAGE_1;
     Not_DEF;
     Exists_DEF;
     functions_form;
     predicates_form;
     UNION_EMPTY])),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,189;
                          interpretation (language {r}) M /\
                          ~(Dom M = {}) /\
                          (!v. valuation M v ==> holds M v (?? x r)) [213] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,212;
                          !M0.
                              (!v. valuation M0 v ==> holds M0 v q)
                              ==> interpretation (language {q}) M0
                              ==> (!g zs.
                                       ~(g = NUMPAIR J k) \/
                                       ~(LENGTH zs =
                                         CARD (FV (?? x r)))
                                       ==> Fun M0 g zs = Fun M g zs)
                              ==> Pred M0 = Pred M
                              ==> Dom M0 = Dom M
                              ==> (?M'.
                                       Dom M' = Dom M /\
                                       Pred M' = Pred M /\
                                       (!g zs.
                                            ~(Fun M' g zs = Fun M g zs)
                                            ==> (?l.
                                                     k <= l /\
                                                     g = NUMPAIR J l)) /\
                                       interpretation (language {s}) M' /\
                                       (!v.
                                            valuation M' v
                                            ==> holds M' v s)) [214]
                          proof
                            let M0 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                            assume !v. valuation M0 v ==> holds M0 v q [215];
                            assume interpretation (language {q}) M0 [216];
                            assume !g zs.
                                       ~(g = NUMPAIR J k) \/
                                       ~(LENGTH zs =
                                         CARD (FV (?? x r)))
                                       ==> Fun M0 g zs = Fun M g zs [217];
                            assume Pred M0 = Pred M [218];
                            assume Dom M0 = Dom M [219];
                            interpretation (language {q}) M0 /\
                            ~(Dom M0 = {}) /\
                            (!v. valuation M0 v ==> holds M0 v q) [220] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215;
                            !M1.
                                (!v. valuation M1 v ==> holds M1 v s)
                                ==> interpretation (language {s}) M1
                                ==> (!g zs.
                                         ~(Fun M1 g zs = Fun M0 g zs)
                                         ==> (?l.
                                                  SUC k <= l /\
                                                  g = NUMPAIR J l))
                                ==> Pred M1 = Pred M0
                                ==> Dom M1 = Dom M0
                                ==> (?M'.
                                         Dom M' = Dom M /\
                                         Pred M' = Pred M /\
                                         (!g zs.
                                              ~(Fun M' g zs =
                                                Fun M g zs)
                                              ==> (?l.
                                                       k <= l /\
                                                       g = NUMPAIR J l)) /\
                                         interpretation (language {s})
                                         M' /\
                                         (!v.
                                              valuation M' v
                                              ==> holds M' v s)) [221]
                            proof
                              let M1 be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                              assume !v.
                                         valuation M1 v
                                         ==> holds M1 v s [222];
                              assume interpretation (language {s}) M1 [223];
                              assume !g zs.
                                         ~(Fun M1 g zs = Fun M0 g zs)
                                         ==> (?l.
                                                  SUC k <= l /\
                                                  g = NUMPAIR J l) [224];
                              assume Pred M1 = Pred M0 [225];
                              assume Dom M1 = Dom M0 [226];
                              !zs g.
                                  ~(Fun M1 g zs = Fun M g zs)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l) [227]
                              proof
                                let zs be (A)list;
                                let g be num;
                                ~(Fun M1 g zs = Fun M g zs)
                                ==> (?l. k <= l /\ g = NUMPAIR J l) [228]
                                proof
                                  assume ~(Fun M1 g zs = Fun M g zs) [229];
                                  ~(Fun M1 g zs = Fun M0 g zs) \/
                                  ~(Fun M0 g zs = Fun M g zs) [230] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229;
                                  (?l. SUC k <= l /\ g = NUMPAIR J l)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l) [231] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [ARITH_RULE (parse_term "SUC k <= l ==> k <= l")]),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229;
                                  ~(?l. k <= l /\ g = NUMPAIR J l)
                                  ==> Fun M0 g zs = Fun M g zs [232]
                                  proof
                                    assume ~(?l.
                                                 k <= l /\
                                                 g = NUMPAIR J l) [233];
                                    (!l. ~(k <= l /\ g = NUMPAIR J l))
                                    ==> ~(g = NUMPAIR J k) \/
                                        ~(LENGTH zs =
                                          CARD (FV (?? x r))) [234] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LE_REFL]),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,233;
                                    ~(g = NUMPAIR J k) \/
                                    ~(LENGTH zs = CARD (FV (?? x r))) [235] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,233,234;
                                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,233,235;
                                  ~(?l. k <= l /\ g = NUMPAIR J l)
                                  ==> ~ ~(Fun M0 g zs = Fun M g zs) [236] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,232;
                                  ~(Fun M0 g zs = Fun M g zs)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l) [237] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,236;
                                  ~(Fun M1 g zs = Fun M0 g zs) \/
                                  ~(Fun M0 g zs = Fun M g zs)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l) [238] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 (ANTE_RES_THEN MP_TAC) MP_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,231,237;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~(Fun M1 g (zs:A list) = Fun M0 g zs) \\/\n                  ~(Fun M0 g zs = Fun M g zs)")
  MP_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,229,230,238;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,228;
                              !g zs.
                                  ~(Fun M1 g zs = Fun M g zs)
                                  ==> (?l. k <= l /\ g = NUMPAIR J l) [239] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,227;
                              Dom M1 = Dom M /\
                              Pred M1 = Pred M /\
                              (!g zs.
                                   ~(Fun M1 g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation (language {s}) M1 /\
                              (!v. valuation M1 v ==> holds M1 v s) [240] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,239;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M1:(A->bool)#(num->A list->A)#(num->A list->bool)")),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,226,225,224,223,222,240;
                            (?M'.
                                 Dom M' = Dom M0 /\
                                 Pred M' = Pred M0 /\
                                 (!g zs.
                                      ~(Fun M' g zs = Fun M0 g zs)
                                      ==> (?l.
                                               SUC k <= l /\
                                               g = NUMPAIR J l)) /\
                                 interpretation (language {s}) M' /\
                                 (!v. valuation M' v ==> holds M' v s))
                            ==> (?M'.
                                     Dom M' = Dom M /\
                                     Pred M' = Pred M /\
                                     (!g zs.
                                          ~(Fun M' g zs = Fun M g zs)
                                          ==> (?l.
                                                   k <= l /\
                                                   g = NUMPAIR J l)) /\
                                     interpretation (language {s}) M' /\
                                     (!v.
                                          valuation M' v
                                          ==> holds M' v s)) [241] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term
        "M1:(A->bool)#(num->A list->A)#(num->A\n                                  list->bool)")
     STRIP_ASSUME_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,221;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language {q}) M0 /\\\n      ~(Dom M0 = EMPTY) /\\\n      (!v:num->A. valuation M0 v ==> holds M0 v q)")
  (ANTE_RES_THEN MP_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,219,218,217,216,215,220,241;
                          (?M'.
                               Dom M' = Dom M /\
                               Pred M' = Pred M /\
                               (!g zs.
                                    ~(g = NUMPAIR J k) \/
                                    ~(LENGTH zs = CARD (FV (?? x r)))
                                    ==> Fun M' g zs = Fun M g zs) /\
                               interpretation (language {q}) M' /\
                               (!v. valuation M' v ==> holds M' v q))
                          ==> (?M'.
                                   Dom M' = Dom M /\
                                   Pred M' = Pred M /\
                                   (!g zs.
                                        ~(Fun M' g zs = Fun M g zs)
                                        ==> (?l.
                                                 k <= l /\
                                                 g = NUMPAIR J l)) /\
                                   interpretation (language {s}) M' /\
                                   (!v.
                                        valuation M' v ==> holds M' v s)) [242] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN
     (parse_term
        "M0:(A->bool)#(num->A list->A)#(num->A\n                                  list->bool)")
     STRIP_ASSUME_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,214;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language {r}) M /\\\n      ~(Dom M = EMPTY) /\\\n      !v:num->A. valuation M v ==> holds M v (?? x r)")
  (ANTE_RES_THEN MP_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,188,187,186,213,242;
                        !(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                            interpretation (language {?? x r})
                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                            ~(Dom
                              (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                              {}) /\
                            (!v.
                                 valuation
                                 (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                 v
                                 ==> holds
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     v
                                     (?? x r))
                            ==> (?M'.
                                     Dom M' =
                                     Dom
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     Pred M' =
                                     Pred
                                     (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                                     (!g zs.
                                          ~(Fun M' g zs =
                                            Fun
                                            (M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                            g
                                            zs)
                                          ==> (?l.
                                                   k <= l /\
                                                   g = NUMPAIR J l)) /\
                                     interpretation (language {s}) M' /\
                                     (!v.
                                          valuation M' v
                                          ==> holds M' v s)) [243] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,185;
                        !(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                            interpretation (language {s})
                            (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) /\
                            ~(Dom
                              (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) =
                              {})
                            ==> (!v.
                                     valuation
                                     (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     v /\
                                     holds
                                     (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                     v
                                     s
                                     ==> holds
                                         (N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool))
                                         v
                                         (?? x r)) [244]
                        proof
                          let N be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                          ~(Dom N = {})
                          ==> interpretation (language {s}) N
                          ==> interpretation (language {s}) N /\
                              ~(Dom N = {})
                          ==> (!v.
                                   valuation N v /\ holds N v s
                                   ==> holds N v (?? x r)) [245]
                          proof
                            assume ~(Dom N = {}) [246];
                            assume interpretation (language {s}) N [247];
                            (!v.
                                 valuation N v /\ holds N v s
                                 ==> holds N v q)
                            ==> (!v.
                                     valuation N v /\ holds N v s
                                     ==> holds N v (?? x r)) [248]
                            proof
                              assume !v.
                                         valuation N v /\ holds N v s
                                         ==> holds N v q [249];
                              !v.
                                  valuation N v /\ holds N v s
                                  ==> holds N v (?? x r) [250]
                              proof
                                let v be num->A;
                                holds N v s
                                ==> valuation N v
                                ==> valuation N v /\ holds N v s
                                ==> holds N v (?? x r) [251]
                                proof
                                  assume holds N v s [252];
                                  assume valuation N v [253];
                                  interpretation
                                  (functions_form s,predicates_form s)
                                  N
                                  ==> interpretation
                                      (functions_form q,
                                       predicates_form q)
                                      N [254] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,246,249,253,252,176;
                                  interpretation (language {s}) N
                                  ==> interpretation (language {q}) N [255] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LANGUAGE_1]),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,246,249,253,252,254;
                                  interpretation (language {q}) N [256] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language {s})\n     (N:(A->bool)#(num->A list->A)#(num->A list->bool))")),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,255;
                                  interpretation (language {q}) N /\
                                  ~(Dom N = {}) [257] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,256;
                                  !v.
                                      valuation N v /\ holds N v q
                                      ==> holds N v (?? x r) [258] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,257;
                                  valuation N v /\ holds N v q
                                  ==> holds N v (?? x r) [259] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,258;
                                  valuation N v
                                  ==> holds N v q
                                  ==> holds N v (?? x r) [260] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,259;
                                  holds N v q ==> holds N v (?? x r) [261] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "valuation N (v:num->A)"))),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,260;
                                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,253,252,261;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,251;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,249,250;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ASSUME_TAC)),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,247,246,248;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,245;
                        functions_form (?? x r) SUBSET functions_form s /\
                        functions_form s SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation (language {s}) M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A) s))) /\
                        (!N.
                             interpretation (language {s}) N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A) s
                                      ==> holds N (v :num->A) (?? x r))) [262] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,180,184,243,244;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,179,178,177,176,175,174,173,172,262;
                      universal (Skolems J q (SUC k)) /\
                      FV (Skolems J q (SUC k)) = FV (?? x r) /\
                      predicates_form (Skolems J q (SUC k)) =
                      predicates_form (?? x r) /\
                      functions_form (?? x r) SUBSET
                      functions_form (Skolems J q (SUC k)) /\
                      functions_form (Skolems J q (SUC k)) SUBSET
                      {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                      functions_form (?? x r) /\
                      (!M.
                           interpretation (language {?? x r}) M /\
                           ~(Dom M = {}) /\
                           (!(v :num->A).
                                valuation M (v :num->A)
                                ==> holds M (v :num->A) (?? x r))
                           ==> (?M'.
                                    Dom M' = Dom M /\
                                    Pred M' = Pred M /\
                                    (!g zs.
                                         ~(Fun M' g zs = Fun M g zs)
                                         ==> (?l.
                                                  k <= l /\
                                                  g = NUMPAIR J l)) /\
                                    interpretation
                                    (language {Skolems J q (SUC k)})
                                    M' /\
                                    (!(v :num->A).
                                         valuation M' (v :num->A)
                                         ==> holds M' (v :num->A)
                                             (Skolems J q (SUC k))))) /\
                      (!N.
                           interpretation
                           (language {Skolems J q (SUC k)})
                           N /\
                           ~(Dom N = {})
                           ==> (!(v :num->A).
                                    valuation N (v :num->A) /\
                                    holds N (v :num->A)
                                    (Skolems J q (SUC k))
                                    ==> holds N (v :num->A) (?? x r))) [263] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "s = Skolems J q (SUC k)")),119,118,141,140,149,148,147,146,145,144,143,167,166,165,164,163,162,161,171;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "Skolems J (?? x r) k = Skolems J q (SUC k)")
  SUBST1_TAC),119,118,141,140,149,148,147,146,145,144,143,167,166,165,164,163,162,161,170,263;
                    universal (Skolems J q (SUC k)) /\
                    FV (Skolems J q (SUC k)) = FV (?? x r) /\
                    predicates_form (Skolems J q (SUC k)) =
                    predicates_form (?? x r) /\
                    functions_form q SUBSET
                    functions_form (Skolems J q (SUC k)) /\
                    functions_form (Skolems J q (SUC k)) SUBSET
                    {NUMPAIR j l,m | j,l,m | j = J /\ SUC k <= l} UNION
                    functions_form q /\
                    (!M.
                         interpretation (language {q}) M /\
                         ~(Dom M = {}) /\
                         (!(v :num->A).
                              valuation M (v :num->A)
                              ==> holds M (v :num->A) q)
                         ==> (?M'.
                                  Dom M' = Dom M /\
                                  Pred M' = Pred M /\
                                  (!g zs.
                                       ~(Fun M' g zs = Fun M g zs)
                                       ==> (?l.
                                                SUC k <= l /\
                                                g = NUMPAIR J l)) /\
                                  interpretation
                                  (language {Skolems J q (SUC k)})
                                  M' /\
                                  (!(v :num->A).
                                       valuation M' (v :num->A)
                                       ==> holds M' (v :num->A)
                                           (Skolems J q (SUC k))))) /\
                    (!N.
                         interpretation
                         (language {Skolems J q (SUC k)})
                         N /\
                         ~(Dom N = {})
                         ==> (!(v :num->A).
                                  valuation N (v :num->A) /\
                                  holds N (v :num->A)
                                  (Skolems J q (SUC k))
                                  ==> holds N (v :num->A) q))
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [264] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),119,118,141,140,149,148,147,146,145,144,143,160;
                    ((!l m.
                          NUMPAIR J l,m IN functions_form q
                          ==> l = k \/ l < k)
                     ==> universal (Skolems J q (SUC k)) /\
                         FV (Skolems J q (SUC k)) = FV (?? x r) /\
                         predicates_form (Skolems J q (SUC k)) =
                         predicates_form (?? x r) /\
                         functions_form q SUBSET
                         functions_form (Skolems J q (SUC k)) /\
                         functions_form (Skolems J q (SUC k)) SUBSET
                         {NUMPAIR j l,m | j,l,m | j = J /\ SUC k <= l} UNION
                         functions_form q /\
                         (!M.
                              interpretation (language {q}) M /\
                              ~(Dom M = {}) /\
                              (!(v :num->A).
                                   valuation M (v :num->A)
                                   ==> holds M (v :num->A) q)
                              ==> (?M'.
                                       Dom M' = Dom M /\
                                       Pred M' = Pred M /\
                                       (!g zs.
                                            ~(Fun M' g zs = Fun M g zs)
                                            ==> (?l.
                                                     SUC k <= l /\
                                                     g = NUMPAIR J l)) /\
                                       interpretation
                                       (language {Skolems J q (SUC k)})
                                       M' /\
                                       (!(v :num->A).
                                            valuation M' (v :num->A)
                                            ==> holds M' (v :num->A)
                                                (Skolems J q (SUC k))))) /\
                         (!N.
                              interpretation
                              (language {Skolems J q (SUC k)})
                              N /\
                              ~(Dom N = {})
                              ==> (!(v :num->A).
                                       valuation N (v :num->A) /\
                                       holds N (v :num->A)
                                       (Skolems J q (SUC k))
                                       ==> holds N (v :num->A) q)))
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [265] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),119,118,141,140,149,148,147,146,145,144,143,159,264;
                    (size q = size q /\
                     prenex q /\
                     (!l m.
                          NUMPAIR J l,m IN functions_form q
                          ==> l < SUC k)
                     ==> universal (Skolems J q (SUC k)) /\
                         FV (Skolems J q (SUC k)) = FV q /\
                         predicates_form (Skolems J q (SUC k)) =
                         predicates_form q /\
                         functions_form q SUBSET
                         functions_form (Skolems J q (SUC k)) /\
                         functions_form (Skolems J q (SUC k)) SUBSET
                         {NUMPAIR j l,m | j,l,m | j = J /\ SUC k <= l} UNION
                         functions_form q /\
                         (!M.
                              interpretation (language {q}) M /\
                              ~(Dom M = {}) /\
                              (!(v :num->A).
                                   valuation M (v :num->A)
                                   ==> holds M (v :num->A) q)
                              ==> (?M'.
                                       Dom M' = Dom M /\
                                       Pred M' = Pred M /\
                                       (!g zs.
                                            ~(Fun M' g zs = Fun M g zs)
                                            ==> (?l.
                                                     SUC k <= l /\
                                                     g = NUMPAIR J l)) /\
                                       interpretation
                                       (language {Skolems J q (SUC k)})
                                       M' /\
                                       (!(v :num->A).
                                            valuation M' (v :num->A)
                                            ==> holds M' (v :num->A)
                                                (Skolems J q (SUC k))))) /\
                         (!N.
                              interpretation
                              (language {Skolems J q (SUC k)})
                              N /\
                              ~(Dom N = {})
                              ==> (!(v :num->A).
                                       valuation N (v :num->A) /\
                                       holds N (v :num->A)
                                       (Skolems J q (SUC k))
                                       ==> holds N (v :num->A) q)))
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [266] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT]),119,118,141,140,149,148,147,146,145,144,143,265;
                    (!J k p.
                         size p = size q /\
                         prenex p /\
                         (!l m.
                              NUMPAIR J l,m IN functions_form p
                              ==> l < k)
                         ==> universal (Skolems J p k) /\
                             FV (Skolems J p k) = FV p /\
                             predicates_form (Skolems J p k) =
                             predicates_form p /\
                             functions_form p SUBSET
                             functions_form (Skolems J p k) /\
                             functions_form (Skolems J p k) SUBSET
                             {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                             functions_form p /\
                             (!M.
                                  interpretation (language {p}) M /\
                                  ~(Dom M = {}) /\
                                  (!(v :num->A).
                                       valuation M (v :num->A)
                                       ==> holds M (v :num->A) p)
                                  ==> (?M'.
                                           Dom M' = Dom M /\
                                           Pred M' = Pred M /\
                                           (!g zs.
                                                ~(Fun M' g zs =
                                                  Fun M g zs)
                                                ==> (?l.
                                                         k <= l /\
                                                         g =
                                                         NUMPAIR J l)) /\
                                           interpretation
                                           (language {Skolems J p k})
                                           M' /\
                                           (!(v :num->A).
                                                valuation M'
                                                (v :num->A)
                                                ==> holds M'
                                                    (v :num->A)
                                                    (Skolems J p k)))) /\
                             (!N.
                                  interpretation
                                  (language {Skolems J p k})
                                  N /\
                                  ~(Dom N = {})
                                  ==> (!(v :num->A).
                                           valuation N (v :num->A) /\
                                           holds N (v :num->A)
                                           (Skolems J p k)
                                           ==> holds N (v :num->A) p)))
                    ==> universal (Skolems J (?? x r) k) /\
                        FV (Skolems J (?? x r) k) = FV (?? x r) /\
                        predicates_form (Skolems J (?? x r) k) =
                        predicates_form (?? x r) /\
                        functions_form (?? x r) SUBSET
                        functions_form (Skolems J (?? x r) k) /\
                        functions_form (Skolems J (?? x r) k) SUBSET
                        {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                        functions_form (?? x r) /\
                        (!M.
                             interpretation (language {?? x r}) M /\
                             ~(Dom M = {}) /\
                             (!(v :num->A).
                                  valuation M (v :num->A)
                                  ==> holds M (v :num->A) (?? x r))
                             ==> (?M'.
                                      Dom M' = Dom M /\
                                      Pred M' = Pred M /\
                                      (!g zs.
                                           ~(Fun M' g zs = Fun M g zs)
                                           ==> (?l.
                                                    k <= l /\
                                                    g = NUMPAIR J l)) /\
                                      interpretation
                                      (language {Skolems J (?? x r) k})
                                      M' /\
                                      (!(v :num->A).
                                           valuation M' (v :num->A)
                                           ==> holds M' (v :num->A)
                                               (Skolems J (?? x r) k)))) /\
                        (!N.
                             interpretation
                             (language {Skolems J (?? x r) k})
                             N /\
                             ~(Dom N = {})
                             ==> (!(v :num->A).
                                      valuation N (v :num->A) /\
                                      holds N (v :num->A)
                                      (Skolems J (?? x r) k)
                                      ==> holds N (v :num->A) (?? x r))) [267] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "J:num"; parse_term "SUC k"; parse_term "q:form"]))),119,118,141,140,149,148,147,146,145,144,143,266;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,141,140,149,148,147,146,145,144,143,267;
                  (size q < 3 + size r
                   ==> (!J k p.
                            size p = size q /\
                            prenex p /\
                            (!l m.
                                 NUMPAIR J l,m IN functions_form p
                                 ==> l < k)
                            ==> universal (Skolems J p k) /\
                                FV (Skolems J p k) = FV p /\
                                predicates_form (Skolems J p k) =
                                predicates_form p /\
                                functions_form p SUBSET
                                functions_form (Skolems J p k) /\
                                functions_form (Skolems J p k) SUBSET
                                {NUMPAIR j l,m | j,l,m | j = J /\
                                                         k <= l} UNION
                                functions_form p /\
                                (!M.
                                     interpretation (language {p}) M /\
                                     ~(Dom M = {}) /\
                                     (!(v :num->A).
                                          valuation M (v :num->A)
                                          ==> holds M (v :num->A) p)
                                     ==> (?M'.
                                              Dom M' = Dom M /\
                                              Pred M' = Pred M /\
                                              (!g zs.
                                                   ~(Fun M' g zs =
                                                     Fun M g zs)
                                                   ==> (?l.
                                                            k <= l /\
                                                            g =
                                                            NUMPAIR J l)) /\
                                              interpretation
                                              (language
                                              {Skolems J p k})
                                              M' /\
                                              (!(v :num->A).
                                                   valuation M'
                                                   (v :num->A)
                                                   ==> holds M'
                                                       (v :num->A)
                                                       (Skolems J p k)))) /\
                                (!N.
                                     interpretation
                                     (language {Skolems J p k})
                                     N /\
                                     ~(Dom N = {})
                                     ==> (!(v :num->A).
                                              valuation N (v :num->A) /\
                                              holds N (v :num->A)
                                              (Skolems J p k)
                                              ==> holds N (v :num->A) p))))
                  ==> universal (Skolems J (?? x r) k) /\
                      FV (Skolems J (?? x r) k) = FV (?? x r) /\
                      predicates_form (Skolems J (?? x r) k) =
                      predicates_form (?? x r) /\
                      functions_form (?? x r) SUBSET
                      functions_form (Skolems J (?? x r) k) /\
                      functions_form (Skolems J (?? x r) k) SUBSET
                      {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                      functions_form (?? x r) /\
                      (!M.
                           interpretation (language {?? x r}) M /\
                           ~(Dom M = {}) /\
                           (!(v :num->A).
                                valuation M (v :num->A)
                                ==> holds M (v :num->A) (?? x r))
                           ==> (?M'.
                                    Dom M' = Dom M /\
                                    Pred M' = Pred M /\
                                    (!g zs.
                                         ~(Fun M' g zs = Fun M g zs)
                                         ==> (?l.
                                                  k <= l /\
                                                  g = NUMPAIR J l)) /\
                                    interpretation
                                    (language {Skolems J (?? x r) k})
                                    M' /\
                                    (!(v :num->A).
                                         valuation M' (v :num->A)
                                         ==> holds M' (v :num->A)
                                             (Skolems J (?? x r) k)))) /\
                      (!N.
                           interpretation
                           (language {Skolems J (?? x r) k})
                           N /\
                           ~(Dom N = {})
                           ==> (!(v :num->A).
                                    valuation N (v :num->A) /\
                                    holds N (v :num->A)
                                    (Skolems J (?? x r) k)
                                    ==> holds N (v :num->A) (?? x r))) [268] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SIZE])),119,118,141,140,139,138,137,136,135,134,133,142;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (check ((o) is_imp concl))) (SPEC (parse_term "size q")))),120,119,118,141,140,139,138,137,136,135,134,133,268;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "q = Skolem1 (NUMPAIR J k) x r")),120,119,118,131,130,129,128,127,126,125,124,132;
              prenex (Skolem1 (NUMPAIR J k) x r) /\
              FV (Skolem1 (NUMPAIR J k) x r) = FV (?? x r) /\
              size (Skolem1 (NUMPAIR J k) x r) < size (?? x r) /\
              predicates_form (Skolem1 (NUMPAIR J k) x r) =
              predicates_form (?? x r) /\
              functions_form (?? x r) SUBSET
              functions_form (Skolem1 (NUMPAIR J k) x r) /\
              functions_form (Skolem1 (NUMPAIR J k) x r) SUBSET
              (NUMPAIR J k,CARD (FV (?? x r))) INSERT
              functions_form (?? x r) /\
              (!M.
                   interpretation (language {r}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) (?? x r))
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(g = NUMPAIR J k) \/
                                 ~(LENGTH zs = CARD (FV (?? x r)))
                                 ==> Fun M' g zs = Fun M g zs) /\
                            interpretation
                            (language {Skolem1 (NUMPAIR J k) x r})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolem1 (NUMPAIR J k) x r)))) /\
              (!N.
                   interpretation
                   (language {Skolem1 (NUMPAIR J k) x r})
                   N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A)
                            (Skolem1 (NUMPAIR J k) x r)
                            ==> holds N (v :num->A) (?? x r)))
              ==> universal (Skolems J (?? x r) k) /\
                  FV (Skolems J (?? x r) k) = FV (?? x r) /\
                  predicates_form (Skolems J (?? x r) k) =
                  predicates_form (?? x r) /\
                  functions_form (?? x r) SUBSET
                  functions_form (Skolems J (?? x r) k) /\
                  functions_form (Skolems J (?? x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (?? x r) /\
                  (!M.
                       interpretation (language {?? x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (?? x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (?? x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (?? x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (?? x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (?? x r) k)
                                ==> holds N (v :num->A) (?? x r))) [269] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),120,119,118,123;
              (prenex (?? x r) /\
               ~(NUMPAIR J k,CARD (FV (?? x r)) IN
                 functions_form (?? x r))
               ==> prenex (Skolem1 (NUMPAIR J k) x r) /\
                   FV (Skolem1 (NUMPAIR J k) x r) = FV (?? x r) /\
                   size (Skolem1 (NUMPAIR J k) x r) < size (?? x r) /\
                   predicates_form (Skolem1 (NUMPAIR J k) x r) =
                   predicates_form (?? x r) /\
                   functions_form (?? x r) SUBSET
                   functions_form (Skolem1 (NUMPAIR J k) x r) /\
                   functions_form (Skolem1 (NUMPAIR J k) x r) SUBSET
                   (NUMPAIR J k,CARD (FV (?? x r))) INSERT
                   functions_form (?? x r) /\
                   (!M.
                        interpretation (language {r}) M /\
                        ~(Dom M = {}) /\
                        (!(v :num->A).
                             valuation M (v :num->A)
                             ==> holds M (v :num->A) (?? x r))
                        ==> (?M'.
                                 Dom M' = Dom M /\
                                 Pred M' = Pred M /\
                                 (!g zs.
                                      ~(g = NUMPAIR J k) \/
                                      ~(LENGTH zs = CARD (FV (?? x r)))
                                      ==> Fun M' g zs = Fun M g zs) /\
                                 interpretation
                                 (language {Skolem1 (NUMPAIR J k) x r})
                                 M' /\
                                 (!(v :num->A).
                                      valuation M' (v :num->A)
                                      ==> holds M' (v :num->A)
                                          (Skolem1 (NUMPAIR J k) x r)))) /\
                   (!N.
                        interpretation
                        (language {Skolem1 (NUMPAIR J k) x r})
                        N /\
                        ~(Dom N = {})
                        ==> (!(v :num->A).
                                 valuation N (v :num->A) /\
                                 holds N (v :num->A)
                                 (Skolem1 (NUMPAIR J k) x r)
                                 ==> holds N (v :num->A) (?? x r))))
              ==> universal (Skolems J (?? x r) k) /\
                  FV (Skolems J (?? x r) k) = FV (?? x r) /\
                  predicates_form (Skolems J (?? x r) k) =
                  predicates_form (?? x r) /\
                  functions_form (?? x r) SUBSET
                  functions_form (Skolems J (?? x r) k) /\
                  functions_form (Skolems J (?? x r) k) SUBSET
                  {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                  functions_form (?? x r) /\
                  (!M.
                       interpretation (language {?? x r}) M /\
                       ~(Dom M = {}) /\
                       (!(v :num->A).
                            valuation M (v :num->A)
                            ==> holds M (v :num->A) (?? x r))
                       ==> (?M'.
                                Dom M' = Dom M /\
                                Pred M' = Pred M /\
                                (!g zs.
                                     ~(Fun M' g zs = Fun M g zs)
                                     ==> (?l.
                                              k <= l /\ g = NUMPAIR J l)) /\
                                interpretation
                                (language {Skolems J (?? x r) k})
                                M' /\
                                (!(v :num->A).
                                     valuation M' (v :num->A)
                                     ==> holds M' (v :num->A)
                                         (Skolems J (?? x r) k)))) /\
                  (!N.
                       interpretation (language {Skolems J (?? x r) k})
                       N /\
                       ~(Dom N = {})
                       ==> (!(v :num->A).
                                valuation N (v :num->A) /\
                                holds N (v :num->A)
                                (Skolems J (?? x r) k)
                                ==> holds N (v :num->A) (?? x r))) [270] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
     snd)),120,119,118,122,269;
              universal (Skolems J (?? x r) k) /\
              FV (Skolems J (?? x r) k) = FV (?? x r) /\
              predicates_form (Skolems J (?? x r) k) =
              predicates_form (?? x r) /\
              functions_form (?? x r) SUBSET
              functions_form (Skolems J (?? x r) k) /\
              functions_form (Skolems J (?? x r) k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form (?? x r) /\
              (!M.
                   interpretation (language {?? x r}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) (?? x r))
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation
                            (language {Skolems J (?? x r) k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J (?? x r) k)))) /\
              (!N.
                   interpretation (language {Skolems J (?? x r) k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J (?? x r) k)
                            ==> holds N (v :num->A) (?? x r))) [271] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "NUMPAIR J k"; parse_term "x:num"; parse_term "r:form"]
     HOLDS_SKOLEM1)),120,119,118,270;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),120,119,118,271;
            3 + size r = n
            ==> universal (Skolems J (?? x r) k) /\
                FV (Skolems J (?? x r) k) = FV (?? x r) /\
                predicates_form (Skolems J (?? x r) k) =
                predicates_form (?? x r) /\
                functions_form (?? x r) SUBSET
                functions_form (Skolems J (?? x r) k) /\
                functions_form (Skolems J (?? x r) k) SUBSET
                {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
                functions_form (?? x r) /\
                (!M.
                     interpretation (language {?? x r}) M /\
                     ~(Dom M = {}) /\
                     (!(v :num->A).
                          valuation M (v :num->A)
                          ==> holds M (v :num->A) (?? x r))
                     ==> (?M'.
                              Dom M' = Dom M /\
                              Pred M' = Pred M /\
                              (!g zs.
                                   ~(Fun M' g zs = Fun M g zs)
                                   ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                              interpretation
                              (language {Skolems J (?? x r) k})
                              M' /\
                              (!(v :num->A).
                                   valuation M' (v :num->A)
                                   ==> holds M' (v :num->A)
                                       (Skolems J (?? x r) k)))) /\
                (!N.
                     interpretation (language {Skolems J (?? x r) k}) N /\
                     ~(Dom N = {})
                     ==> (!(v :num->A).
                              valuation N (v :num->A) /\
                              holds N (v :num->A)
                              (Skolems J (?? x r) k)
                              ==> holds N (v :num->A) (?? x r))) [272] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,116,115,117;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SIZE]),4,116,115,272;
          (?x p'. p = !! x p' /\ prenex p') \/
          (?x p'. p = ?? x p' /\ prenex p')
          ==> size p = n
          ==> universal (Skolems J p k) /\
              FV (Skolems J p k) = FV p /\
              predicates_form (Skolems J p k) = predicates_form p /\
              functions_form p SUBSET functions_form (Skolems J p k) /\
              functions_form (Skolems J p k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form p /\
              (!M.
                   interpretation (language {p}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) p)
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {Skolems J p k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J p k)))) /\
              (!N.
                   interpretation (language {Skolems J p k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J p k)
                            ==> holds N (v :num->A) p)) [273] by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (DISJ_CASES_THEN
     (X_CHOOSE_THEN (parse_term "x:num")
        (X_CHOOSE_THEN (parse_term "r:form")
           (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))),4,7,31,114;
          qfree p \/
          (?x p'. p = !! x p' /\ prenex p') \/
          (?x p'. p = ?? x p' /\ prenex p')
          ==> size p = n
          ==> universal (Skolems J p k) /\
              FV (Skolems J p k) = FV p /\
              predicates_form (Skolems J p k) = predicates_form p /\
              functions_form p SUBSET functions_form (Skolems J p k) /\
              functions_form (Skolems J p k) SUBSET
              {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
              functions_form p /\
              (!M.
                   interpretation (language {p}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A).
                        valuation M (v :num->A)
                        ==> holds M (v :num->A) p)
                   ==> (?M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (!g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                            interpretation (language {Skolems J p k})
                            M' /\
                            (!(v :num->A).
                                 valuation M' (v :num->A)
                                 ==> holds M' (v :num->A)
                                     (Skolems J p k)))) /\
              (!N.
                   interpretation (language {Skolems J p k}) N /\
                   ~(Dom N = {})
                   ==> (!(v :num->A).
                            valuation N (v :num->A) /\
                            holds N (v :num->A) (Skolems J p k)
                            ==> holds N (v :num->A) p)) [274] by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC)),4,7,8,273;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (ONCE_REWRITE_RULE [prenex_CASES]))),4,7,274;
        prenex p /\ (!l m. NUMPAIR J l,m IN functions_form p ==> l < k)
        ==> size p = n
        ==> universal (Skolems J p k) /\
            FV (Skolems J p k) = FV p /\
            predicates_form (Skolems J p k) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems J p k) /\
            functions_form (Skolems J p k) SUBSET
            {NUMPAIR j l,m | j,l,m | j = J /\ k <= l} UNION
            functions_form p /\
            (!M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A).
                      valuation M (v :num->A) ==> holds M (v :num->A) p)
                 ==> (?M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (!g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (?l. k <= l /\ g = NUMPAIR J l)) /\
                          interpretation (language {Skolems J p k}) M' /\
                          (!(v :num->A).
                               valuation M' (v :num->A)
                               ==> holds M' (v :num->A) (Skolems J p k)))) /\
            (!N.
                 interpretation (language {Skolems J p k}) N /\
                 ~(Dom N = {})
                 ==> (!(v :num->A).
                          valuation N (v :num->A) /\
                          holds N (v :num->A) (Skolems J p k)
                          ==> holds N (v :num->A) p)) [275] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),4,6;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN MP_TAC)),4,275;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let HOLDS_SKOLEMS_PRENEX = Miz3_inline.prove
 (`!p.
    prenex(p)
    ==> !K. (!l m. ~(NUMPAIR K l,m IN functions_form p))
            ==> universal(Skolems K p 0) /\
                (FV(Skolems K p 0) = FV(p)) /\
                (predicates_form (Skolems K p 0) = predicates_form p) /\
                functions_form p SUBSET functions_form (Skolems K p 0) /\
                functions_form (Skolems K p 0) SUBSET
                 {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
                (!M. interpretation (language {p}) M /\
                     ~(Dom M = EMPTY) /\
                     (!v:num->A. valuation M v ==> holds M v p)
                     ==> ?M'. (Dom M' = Dom M) /\
                              (Pred M' = Pred M) /\
                              (!g zs. ~(Fun M' g zs = Fun M g zs)
                                      ==> (?l. g =
                                              NUMPAIR K l)) /\
                              interpretation (language {(Skolems K p 0)}) M' /\
                              (!v. valuation M' v
                                   ==> holds M' v (Skolems K p 0))) /\
                (!N. interpretation (language {(Skolems K p 0)}) N /\
                     ~(Dom N = EMPTY)
                     ==> !v:num->A. valuation(N) v /\ holds N v (Skolems K p 0)
                                    ==> holds N v p)`,
  ("@binding:Logic/skolem.ml:492:4:HOLDS_SKOLEMS_PRENEX:0", {miz|!p. (prenex p
==> (forall K.
         (forall l m. ~(NUMPAIR K l,m IN functions_form p))
         ==> universal (Skolems K p 0) /\
             FV (Skolems K p 0) = FV p /\
             predicates_form (Skolems K p 0) = predicates_form p /\
             functions_form p SUBSET functions_form (Skolems K p 0) /\
             functions_form (Skolems K p 0) SUBSET
             {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
             (forall M.
                  interpretation (language {p}) M /\
                  ~(Dom M = {}) /\
                  (!(v :num->A). valuation M v ==> holds M v p)
                  ==> (exists M'.
                           Dom M' = Dom M /\
                           Pred M' = Pred M /\
                           (forall g zs.
                                ~(Fun M' g zs = Fun M g zs)
                                ==> (exists l. g = NUMPAIR K l)) /\
                           interpretation (language {Skolems K p 0}) M' /\
                           (!(v :num->A).
                            valuation M' v
                            ==> holds M' v (Skolems K p 0)))) /\
             (forall N.
                  interpretation (language {Skolems K p 0}) N /\
                  ~(Dom N = {})
                  ==> (!(v :num->A).
                       valuation N v /\ holds N v (Skolems K p 0)
                       ==> holds N v p))))
proof
  let p be form;
  assume prenex p [hyp];
  let K be num;
  assume forall l m. ~(NUMPAIR K l,m IN functions_form p) [hyp2];
  (size p = size p /\
   prenex p /\
   (forall l m. NUMPAIR K l,m IN functions_form p ==> l < 0)
   ==> universal (Skolems K p 0) /\
       FV (Skolems K p 0) = FV p /\
       predicates_form (Skolems K p 0) = predicates_form p /\
       functions_form p SUBSET functions_form (Skolems K p 0) /\
       functions_form (Skolems K p 0) SUBSET
       {NUMPAIR j l,m | j,l,m | j = K /\ 0 <= l} UNION functions_form p /\
       (forall M.
            interpretation (language {p}) M /\
            ~(Dom M = {}) /\
            (!(v :num->A). valuation M v ==> holds M v p)
            ==> (exists M'.
                     Dom M' = Dom M /\
                     Pred M' = Pred M /\
                     (forall g zs.
                          ~(Fun M' g zs = Fun M g zs)
                          ==> (exists l. 0 <= l /\ g = NUMPAIR K l)) /\
                     interpretation (language {Skolems K p 0}) M' /\
                     (!(v :num->A).
                      valuation M' v ==> holds M' v (Skolems K p 0)))) /\
       (forall N.
            interpretation (language {Skolems K p 0}) N /\ ~(Dom N = {})
            ==> (!(v :num->A).
                 valuation N v /\ holds N v (Skolems K p 0)
                 ==> holds N v p)))
  ==> universal (Skolems K p 0) /\
      FV (Skolems K p 0) = FV p /\
      predicates_form (Skolems K p 0) = predicates_form p /\
      functions_form p SUBSET functions_form (Skolems K p 0) /\
      functions_form (Skolems K p 0) SUBSET
      {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
      (forall M.
           interpretation (language {p}) M /\
           ~(Dom M = {}) /\
           (!(v :num->A). valuation M v ==> holds M v p)
           ==> (exists M'.
                    Dom M' = Dom M /\
                    Pred M' = Pred M /\
                    (forall g zs.
                         ~(Fun M' g zs = Fun M g zs)
                         ==> (exists l. g = NUMPAIR K l)) /\
                    interpretation (language {Skolems K p 0}) M' /\
                    (!(v :num->A).
                     valuation M' v ==> holds M' v (Skolems K p 0)))) /\
      (forall N.
           interpretation (language {Skolems K p 0}) N /\ ~(Dom N = {})
           ==> (!(v :num->A).
                valuation N v /\ holds N v (Skolems K p 0)
                ==> holds N v p)) [sufficient] by ASM_REWRITE_TAC [LE_0], hyp, hyp2;
qed by MP_TAC
  (SPECL
     [`size p`;
     `K:num`;
     `0`;
     `p:form`] HOLDS_SKOLEMS_INDUCTION), hyp, hyp2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now Skolemize an arbitrary (non-prenex) formula.                          *)
(* ------------------------------------------------------------------------- *)

let Skopre_DEF = new_definition
  `Skopre K p = Skolems K (Prenex p) 0`;;

let SKOPRE = Miz3_inline.prove
 (`!p K.
      (!l m. ~(NUMPAIR K l,m IN functions_form p))
       ==> universal(Skopre K p) /\
           (FV(Skopre K p) = FV(p)) /\
           (predicates_form (Skopre K p) = predicates_form p) /\
           functions_form p SUBSET functions_form (Skopre K p) /\
           functions_form (Skopre K p) SUBSET
            {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
           (!M. interpretation (language {p}) M /\
                ~(Dom M = EMPTY) /\
                (!v:num->A. valuation M v ==> holds M v p)
                ==> ?M'. (Dom M' = Dom M) /\
                         (Pred M' = Pred M) /\
                         (!g zs. ~(Fun M' g zs = Fun M g zs)
                                 ==> (?l. g =
                                         NUMPAIR K l)) /\
                         interpretation (language {(Skopre K p)}) M' /\
                         (!v. valuation M' v ==> holds M' v (Skopre K p))) /\
           (!N. interpretation (language {(Skopre K p)}) N /\
                ~(Dom(N) = EMPTY)
                ==> !v:num->A. valuation(N) v /\ holds N v (Skopre K p)
                               ==> holds N v p)`,
  ("@binding:Logic/skolem.ml:528:4:SKOPRE:0", {miz|!p K. ((forall l m. ~(NUMPAIR K l,m IN functions_form p))
==> universal (Skopre K p) /\
    FV (Skopre K p) = FV p /\
    predicates_form (Skopre K p) = predicates_form p /\
    functions_form p SUBSET functions_form (Skopre K p) /\
    functions_form (Skopre K p) SUBSET
    {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
    (forall M.
         interpretation (language {p}) M /\
         ~(Dom M = {}) /\
         (!(v :num->A). valuation M v ==> holds M v p)
         ==> (exists M'.
                  Dom M' = Dom M /\
                  Pred M' = Pred M /\
                  (forall g zs.
                       ~(Fun M' g zs = Fun M g zs)
                       ==> (exists l. g = NUMPAIR K l)) /\
                  interpretation (language {Skopre K p}) M' /\
                  (!(v :num->A).
                   valuation M' v ==> holds M' v (Skopre K p)))) /\
    (forall N.
         interpretation (language {Skopre K p}) N /\ ~(Dom N = {})
         ==> (!(v :num->A).
              valuation N v /\ holds N v (Skopre K p) ==> holds N v p)))
proof
  let p be form;
  let K be num;
  assume forall l m. ~(NUMPAIR K l,m IN functions_form p) [hyp];
  prenex (Prenex p) /\
  FV (Prenex p) = FV p /\
  language {Prenex p} = language {p} /\
  (forall M (v :num->A).
       ~(Dom M = {})
       ==> (holds M (v :num->A) (Prenex p) <=> holds M (v :num->A) p))
  ==> universal (Skolems K (Prenex p) 0) /\
      FV (Skolems K (Prenex p) 0) = FV p /\
      predicates_form (Skolems K (Prenex p) 0) = predicates_form p /\
      functions_form p SUBSET functions_form (Skolems K (Prenex p) 0) /\
      functions_form (Skolems K (Prenex p) 0) SUBSET
      {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
      (forall M.
           interpretation (language {p}) M /\
           ~(Dom M = {}) /\
           (!(v :num->A). valuation M v ==> holds M v p)
           ==> (exists M'.
                    Dom M' = Dom M /\
                    Pred M' = Pred M /\
                    (forall g zs.
                         ~(Fun M' g zs = Fun M g zs)
                         ==> (exists l. g = NUMPAIR K l)) /\
                    interpretation (language {Skolems K (Prenex p) 0}) M' /\
                    (!(v :num->A).
                     valuation M' v
                     ==> holds M' v (Skolems K (Prenex p) 0)))) /\
      (forall N.
           interpretation (language {Skolems K (Prenex p) 0}) N /\
           ~(Dom N = {})
           ==> (!(v :num->A).
                valuation N v /\ holds N v (Skolems K (Prenex p) 0)
                ==> holds N v p)) [sufficient2]
  proof
    set r = Prenex p [definition];
    Prenex p = r [fold] by SYM, definition;
    prenex r /\
    FV r = FV p /\
    language {r} = language {p} /\
    (forall M (v :num->A).
         ~(Dom M = {})
         ==> (holds M (v :num->A) r <=> holds M (v :num->A) p))
    ==> universal (Skolems K r 0) /\
        FV (Skolems K r 0) = FV p /\
        predicates_form (Skolems K r 0) = predicates_form p /\
        functions_form p SUBSET functions_form (Skolems K r 0) /\
        functions_form (Skolems K r 0) SUBSET
        {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
        (forall M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v p)
             ==> (exists M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (forall g zs.
                           ~(Fun M' g zs = Fun M g zs)
                           ==> (exists l. g = NUMPAIR K l)) /\
                      interpretation (language {Skolems K r 0}) M' /\
                      (!(v :num->A).
                       valuation M' v ==> holds M' v (Skolems K r 0)))) /\
        (forall N.
             interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\ holds N v (Skolems K r 0)
                  ==> holds N v p)) [result]
    proof
      assume prenex r /\
      FV r = FV p /\
      language {r} = language {p} /\
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       forall v. ~(Dom M = {}) ==> (holds M v r <=> holds M v p)) [hyp2];
      prenex r [part] by MESON_TAC, hyp2;
      FV r = FV p [part2] by MESON_TAC, hyp2;
      language {r} = language {p} [part3] by MESON_TAC, hyp2;
      (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       forall v. ~(Dom M = {}) ==> (holds M v r <=> holds M v p)) [part4] by MESON_TAC, hyp2;
      functions_form r = functions_form p /\
      predicates_form r = predicates_form p [first]
      proof
        now [sufficient3]
          assume functions_form r = functions_form p /\
          predicates_form r = predicates_form p [hyp3];
          thus functions_form r = functions_form p /\
          predicates_form r = predicates_form p by ASM_REWRITE_TAC [], hyp, fold, part, part2, hyp3, part4;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [LANGUAGE_1; PAIR_EQ]), hyp, fold, part, part2, part3, part4, sufficient3;
      now [second]
        assume functions_form r = functions_form p [hyp4];
        assume predicates_form r = predicates_form p [hyp5];
        thus universal (Skolems K r 0) /\
        FV (Skolems K r 0) = FV p /\
        predicates_form (Skolems K r 0) = predicates_form p /\
        functions_form p SUBSET functions_form (Skolems K r 0) /\
        functions_form (Skolems K r 0) SUBSET
        {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
        (forall M.
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (!(v :num->A). valuation M v ==> holds M v p)
             ==> (exists M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (forall g zs.
                           ~(Fun M' g zs = Fun M g zs)
                           ==> (exists l. g = NUMPAIR K l)) /\
                      interpretation (language {Skolems K r 0}) M' /\
                      (!(v :num->A).
                       valuation M' v ==> holds M' v (Skolems K r 0)))) /\
        (forall N.
             interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
             ==> (!(v :num->A).
                  valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p))
        proof
          universal (Skolems K r 0) /\
          FV (Skolems K r 0) = FV r /\
          predicates_form (Skolems K r 0) = predicates_form r /\
          functions_form r SUBSET functions_form (Skolems K r 0) /\
          functions_form (Skolems K r 0) SUBSET
          {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form r /\
          (forall M.
               interpretation (language {r}) M /\
               ~(Dom M = {}) /\
               (!(v :num->A). valuation M v ==> holds M v r)
               ==> (exists M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (forall g zs.
                             ~(Fun M' g zs = Fun M g zs)
                             ==> (exists l. g = NUMPAIR K l)) /\
                        interpretation (language {Skolems K r 0}) M' /\
                        (!(v :num->A).
                         valuation M' v ==> holds M' v (Skolems K r 0)))) /\
          (forall N.
               interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
               ==> (!(v :num->A).
                    valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) [first2] by (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP HOLDS_SKOLEMS_PRENEX)) THEN ASM_REWRITE_TAC []), hyp, fold, part, part2, part3, part4, hyp4, hyp5;
          universal (Skolems K r 0) /\
          FV (Skolems K r 0) = FV r /\
          predicates_form (Skolems K r 0) = predicates_form r /\
          functions_form r SUBSET functions_form (Skolems K r 0) /\
          functions_form (Skolems K r 0) SUBSET
          {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form r /\
          (forall M.
               interpretation (language {r}) M /\
               ~(Dom M = {}) /\
               (!(v :num->A). valuation M v ==> holds M v r)
               ==> (exists M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (forall g zs.
                             ~(Fun M' g zs = Fun M g zs)
                             ==> (exists l. g = NUMPAIR K l)) /\
                        interpretation (language {Skolems K r 0}) M' /\
                        (!(v :num->A).
                         valuation M' v ==> holds M' v (Skolems K r 0)))) /\
          (forall N.
               interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
               ==> (!(v :num->A).
                    valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r))
          ==> universal (Skolems K r 0) /\
              FV (Skolems K r 0) = FV p /\
              predicates_form (Skolems K r 0) = predicates_form p /\
              functions_form p SUBSET functions_form (Skolems K r 0) /\
              functions_form (Skolems K r 0) SUBSET
              {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
              (forall M.
                   interpretation (language {p}) M /\
                   ~(Dom M = {}) /\
                   (!(v :num->A). valuation M v ==> holds M v p)
                   ==> (exists M'.
                            Dom M' = Dom M /\
                            Pred M' = Pred M /\
                            (forall g zs.
                                 ~(Fun M' g zs = Fun M g zs)
                                 ==> (exists l. g = NUMPAIR K l)) /\
                            interpretation (language {Skolems K r 0}) M' /\
                            (!(v :num->A).
                             valuation M' v ==> holds M' v (Skolems K r 0)))) /\
              (forall N.
                   interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                   ==> (!(v :num->A).
                        valuation N v /\ holds N v (Skolems K r 0)
                        ==> holds N v p)) [second2]
          proof
            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (forall v. valuation M v ==> holds M v r)
             ==> (exists M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (forall g zs.
                           ~(Fun M' g zs = Fun M g zs)
                           ==> (exists l. g = NUMPAIR K l)) /\
                      interpretation (language {Skolems K r 0}) M' /\
                      (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))) <=>
            (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {p}) M /\
             ~(Dom M = {}) /\
             (forall v. valuation M v ==> holds M v p)
             ==> (exists M'.
                      Dom M' = Dom M /\
                      Pred M' = Pred M /\
                      (forall g zs.
                           ~(Fun M' g zs = Fun M g zs)
                           ==> (exists l. g = NUMPAIR K l)) /\
                      interpretation (language {Skolems K r 0}) M' /\
                      (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))) [first3]
            proof
              now [sufficient8]
                let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                thus interpretation (language {p}) M /\
                ~(Dom M = {}) /\
                (forall v. valuation M v ==> holds M v r)
                ==> (exists M'.
                         Dom M' = Dom M /\
                         Pred M' = Pred M /\
                         (forall g zs.
                              ~(Fun M' g zs = Fun M g zs)
                              ==> (exists l. g = NUMPAIR K l)) /\
                         interpretation (language {Skolems K r 0}) M' /\
                         (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) <=>
                interpretation (language {p}) M /\
                ~(Dom M = {}) /\
                (forall v. valuation M v ==> holds M v p)
                ==> (exists M'.
                         Dom M' = Dom M /\
                         Pred M' = Pred M /\
                         (forall g zs.
                              ~(Fun M' g zs = Fun M g zs)
                              ==> (exists l. g = NUMPAIR K l)) /\
                         interpretation (language {Skolems K r 0}) M' /\
                         (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))
                proof
                  now [sufficient10]
                    assume interpretation (language {p}) M [hyp6];
                    assume ~(Dom M = {}) [hyp7];
                    thus (forall v. valuation M v ==> holds M v r)
                    ==> (exists M'.
                             Dom M' = Dom M /\
                             Pred M' = Pred M /\
                             (forall g zs.
                                  ~(Fun M' g zs = Fun M g zs)
                                  ==> (exists l. g = NUMPAIR K l)) /\
                             interpretation (language {Skolems K r 0}) M' /\
                             (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) <=>
                    (forall v. valuation M v ==> holds M v p)
                    ==> (exists M'.
                             Dom M' = Dom M /\
                             Pred M' = Pred M /\
                             (forall g zs.
                                  ~(Fun M' g zs = Fun M g zs)
                                  ==> (exists l. g = NUMPAIR K l)) /\
                             interpretation (language {Skolems K r 0}) M' /\
                             (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))
                    proof
                      (forall v. valuation M v ==> holds M v r) <=>
                      (forall v. valuation M v ==> holds M v p) [first4] by REPEAT
                        (orelse_
                           (orelse_
                              (orelse_ (then_ (FIRST_ASSUM MATCH_MP_TAC) (ASM_REWRITE_TAC []))
                                 (then_ (FIRST_ASSUM ((o) MATCH_MP_TAC GSYM)) (ASM_REWRITE_TAC [])))
                              AP_TERM_TAC) ABS_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7;
                      (exists M'.
                           Dom M' = Dom M /\
                           Pred M' = Pred M /\
                           (forall g zs.
                                ~(Fun M' g zs = Fun M g zs) ==> (exists l. g = NUMPAIR K l)) /\
                           interpretation (language {Skolems K r 0}) M' /\
                           (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) <=>
                      (exists M'.
                           Dom M' = Dom M /\
                           Pred M' = Pred M /\
                           (forall g zs.
                                ~(Fun M' g zs = Fun M g zs) ==> (exists l. g = NUMPAIR K l)) /\
                           interpretation (language {Skolems K r 0}) M' /\
                           (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) [second3]
                      proof
                        _0 = _0 [sufficient11] by REFL_TAC, hyp, fold, part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7;
                      qed by REPEAT
                        (orelse_
                           (orelse_
                              (orelse_ (then_ (FIRST_ASSUM MATCH_MP_TAC) (ASM_REWRITE_TAC []))
                                 (then_ (FIRST_ASSUM ((o) MATCH_MP_TAC GSYM)) (ASM_REWRITE_TAC [])))
                              AP_TERM_TAC) ABS_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7, sufficient11;
                    qed by TRY BINOP_TAC, hyp, fold, part, part2, part3, part4, hyp4, hyp5, hyp6, hyp7, first4, second3;
                  end;
                  interpretation (language {p}) M
                  ==> ~(Dom M = {})
                  ==> (forall v. valuation M v ==> holds M v r)
                  ==> (exists M'.
                           Dom M' = Dom M /\
                           Pred M' = Pred M /\
                           (forall g zs.
                                ~(Fun M' g zs = Fun M g zs)
                                ==> (exists l. g = NUMPAIR K l)) /\
                           interpretation (language {Skolems K r 0}) M' /\
                           (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) <=>
                  interpretation (language {p}) M
                  ==> ~(Dom M = {})
                  ==> (forall v. valuation M v ==> holds M v p)
                  ==> (exists M'.
                           Dom M' = Dom M /\
                           Pred M' = Pred M /\
                           (forall g zs.
                                ~(Fun M' g zs = Fun M g zs)
                                ==> (exists l. g = NUMPAIR K l)) /\
                           interpretation (language {Skolems K r 0}) M' /\
                           (forall v. valuation M' v ==> holds M' v (Skolems K r 0))) [sufficient9] by REPEAT
                    (then_
                       (MATCH_MP_TAC
                          (TAUT `(a ==> (b = c)) ==> (a ==> b <=> a ==> c)`))
                       DISCH_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient10;
                qed by REWRITE_TAC [IMP_CONJ], sufficient9;
              end;
              (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {p}) M /\
               ~(Dom M = {}) /\
               (forall v. valuation M v ==> holds M v r)
               ==> (exists M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (forall g zs.
                             ~(Fun M' g zs = Fun M g zs)
                             ==> (exists l. g = NUMPAIR K l)) /\
                        interpretation (language {Skolems K r 0}) M' /\
                        (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))) =
              (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {p}) M /\
               ~(Dom M = {}) /\
               (forall v. valuation M v ==> holds M v p)
               ==> (exists M'.
                        Dom M' = Dom M /\
                        Pred M' = Pred M /\
                        (forall g zs.
                             ~(Fun M' g zs = Fun M g zs)
                             ==> (exists l. g = NUMPAIR K l)) /\
                        interpretation (language {Skolems K r 0}) M' /\
                        (forall v. valuation M' v ==> holds M' v (Skolems K r 0)))) [sufficient7] by ABS_TAC, hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient8;
            qed by AP_TERM_TAC, sufficient7;
            (!(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
             ==> (forall v.
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) <=>
            (!(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
             ==> (forall v.
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)) [second4]
            proof
              now [sufficient13]
                let N be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
                thus interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                ==> (forall v.
                         valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r) <=>
                interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                ==> (forall v.
                         valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)
                proof
                  now [sufficient15]
                    assume interpretation (language {Skolems K r 0}) N [hyp8];
                    assume ~(Dom N = {}) [hyp9];
                    thus (forall v. valuation N v ==> holds N v (Skolems K r 0) ==> holds N v r) <=>
                    (forall v. valuation N v ==> holds N v (Skolems K r 0) ==> holds N v p) by REPEAT
                      (orelse_
                         (orelse_
                            (orelse_ (then_ (FIRST_ASSUM MATCH_MP_TAC) (ASM_REWRITE_TAC []))
                               (then_ (FIRST_ASSUM ((o) MATCH_MP_TAC GSYM)) (ASM_REWRITE_TAC [])))
                            AP_TERM_TAC) ABS_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, hyp8, hyp9;
                  end;
                  interpretation (language {Skolems K r 0}) N
                  ==> ~(Dom N = {})
                  ==> (forall v.
                           valuation N v ==> holds N v (Skolems K r 0) ==> holds N v r) <=>
                  interpretation (language {Skolems K r 0}) N
                  ==> ~(Dom N = {})
                  ==> (forall v.
                           valuation N v ==> holds N v (Skolems K r 0) ==> holds N v p) [sufficient14] by REPEAT
                    (then_
                       (MATCH_MP_TAC
                          (TAUT `(a ==> (b = c)) ==> (a ==> b <=> a ==> c)`))
                       DISCH_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient15;
                qed by REWRITE_TAC [IMP_CONJ], sufficient14;
              end;
              (\(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
               ==> (forall v.
                        valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) =
              (\(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
               ==> (forall v.
                        valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)) [sufficient12] by ABS_TAC, hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient13;
            qed by AP_TERM_TAC, sufficient12;
            (forall M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v r)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) <=>
            (forall M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v p)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)) [sufficient6] by BINOP_TAC, hyp, fold, part, part2, part3, part4, hyp4, hyp5, first3, second4;
            universal (Skolems K r 0) /\
            FV (Skolems K r 0) = FV p /\
            predicates_form (Skolems K r 0) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems K r 0) /\
            functions_form (Skolems K r 0) SUBSET
            {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
            (forall M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v r)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) <=>
            universal (Skolems K r 0) /\
            FV (Skolems K r 0) = FV p /\
            predicates_form (Skolems K r 0) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems K r 0) /\
            functions_form (Skolems K r 0) SUBSET
            {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
            (forall M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v p)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)) [sufficient5] by REPEAT (orelse_ AP_TERM_TAC ABS_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient6;
            universal (Skolems K r 0) /\
            FV (Skolems K r 0) = FV r /\
            predicates_form (Skolems K r 0) = predicates_form r /\
            functions_form r SUBSET functions_form (Skolems K r 0) /\
            functions_form (Skolems K r 0) SUBSET
            {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form r /\
            (forall M.
                 interpretation (language {r}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v r)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v r)) <=>
            universal (Skolems K r 0) /\
            FV (Skolems K r 0) = FV p /\
            predicates_form (Skolems K r 0) = predicates_form p /\
            functions_form p SUBSET functions_form (Skolems K r 0) /\
            functions_form (Skolems K r 0) SUBSET
            {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
            (forall M.
                 interpretation (language {p}) M /\
                 ~(Dom M = {}) /\
                 (!(v :num->A). valuation M v ==> holds M v p)
                 ==> (exists M'.
                          Dom M' = Dom M /\
                          Pred M' = Pred M /\
                          (forall g zs.
                               ~(Fun M' g zs = Fun M g zs)
                               ==> (exists l. g = NUMPAIR K l)) /\
                          interpretation (language {Skolems K r 0}) M' /\
                          (!(v :num->A).
                           valuation M' v ==> holds M' v (Skolems K r 0)))) /\
            (forall N.
                 interpretation (language {Skolems K r 0}) N /\ ~(Dom N = {})
                 ==> (!(v :num->A).
                      valuation N v /\ holds N v (Skolems K r 0) ==> holds N v p)) [sufficient4] by ASM_REWRITE_TAC [], hyp, fold, part, part2, part3, part4, hyp4, hyp5, sufficient5;
          qed by MATCH_MP_TAC EQ_IMP, sufficient4;
        qed by W
          (fun (_, w) ->
             SUBGOAL_THEN (subst [(`r:form`, `p:form`)] w)
               MP_TAC), hyp, fold, part, part2, part3, part4, hyp4, hyp5, first2, second2;
      end;
    qed by SUBGOAL_THEN
      `(functions_form r = functions_form p) /\
                    (predicates_form r = predicates_form p)`
      STRIP_ASSUME_TAC, hyp, fold, part, part2, part3, part4, first, second;
  qed by SUBS, definition, result;
  universal (Skolems K (Prenex p) 0) /\
  FV (Skolems K (Prenex p) 0) = FV p /\
  predicates_form (Skolems K (Prenex p) 0) = predicates_form p /\
  functions_form p SUBSET functions_form (Skolems K (Prenex p) 0) /\
  functions_form (Skolems K (Prenex p) 0) SUBSET
  {NUMPAIR k l,m | k,l,m | k = K} UNION functions_form p /\
  (forall M.
       interpretation (language {p}) M /\
       ~(Dom M = {}) /\
       (!(v :num->A). valuation M v ==> holds M v p)
       ==> (exists M'.
                Dom M' = Dom M /\
                Pred M' = Pred M /\
                (forall g zs.
                     ~(Fun M' g zs = Fun M g zs)
                     ==> (exists l. g = NUMPAIR K l)) /\
                interpretation (language {Skolems K (Prenex p) 0}) M' /\
                (!(v :num->A).
                 valuation M' v ==> holds M' v (Skolems K (Prenex p) 0)))) /\
  (forall N.
       interpretation (language {Skolems K (Prenex p) 0}) N /\
       ~(Dom N = {})
       ==> (!(v :num->A).
            valuation N v /\ holds N v (Skolems K (Prenex p) 0)
            ==> holds N v p)) [sufficient] by MP_TAC (SPEC `p:form` PRENEX_THM), hyp, sufficient2;
qed by REWRITE_TAC [Skopre_DEF], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bumping up function indices to leave room for Skolem functions.           *)
(* ------------------------------------------------------------------------- *)

let bumpmod = new_definition
  `bumpmod(M) = Dom(M),(\k zs. Fun(M) (NUMSND k) zs),Pred(M)`;;

let bumpterm = new_recursive_definition term_RECURSION
  `(bumpterm (V x) = V x) /\
   (bumpterm (Fn k l) = Fn (NUMPAIR 0 k) (MAP bumpterm l))`;;

let bumpform = new_recursive_definition form_RECURSION
  `(bumpform False = False) /\
   (bumpform (Atom p l) = Atom p (MAP bumpterm l)) /\
   (bumpform (q --> r) = bumpform q --> bumpform r) /\
   (bumpform (!!x r) = !!x (bumpform r))`;;

let BUMPTERM = Miz3_inline.prove
 (`!M v t. termval M v t = termval (bumpmod M) v (bumpterm t)`,
  ("@binding:Logic/skolem.ml:591:4:BUMPTERM:0", {miz|!(M:(?196038->bool)#(num->(?196038)list->?196038)#(num->(?196038)list->bool)) v t. (termval M v t = termval (bumpmod M) v (bumpterm t))
proof
  let M be (?196038->bool)#(num->(?196038)list->?196038)#(num->(?196038)list->bool);
  let v be num->?196038;
  forall s l.
      ALL (\t. termval M v t = termval (bumpmod M) v (bumpterm t)) l
      ==> Fun M s (MAP (termval M v) l) =
          Fun (bumpmod M) (NUMPAIR 0 s)
          (MAP (termval (bumpmod M) v) (MAP bumpterm l)) [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termval M v t = termval (bumpmod M) v (bumpterm t)) l [hyp];
    ALL (\x. termval M v x = (termval (bumpmod M) v o bumpterm) x) l [sufficient7] by ASM_REWRITE_TAC [o_THM], hyp;
    MAP (termval M v) l = MAP (termval (bumpmod M) v o bumpterm) l [sufficient6] by MATCH_MP_TAC MAP_EQ, sufficient7;
    Fun M s (MAP (termval M v) l) =
    Fun M s (MAP (termval (bumpmod M) v o bumpterm) l) [sufficient5] by AP_TERM_TAC, sufficient6;
    Fun M s (MAP (termval M v) l) =
    Fun M s (MAP (termval (bumpmod M) v) (MAP bumpterm l)) [sufficient4] by REWRITE_TAC [GSYM MAP_o], sufficient5;
    Fun M s (MAP (termval M v) l) =
    Fun M s
    (MAP (termval (Dom M,(\k zs. Fun M (NUMSND k) zs),Pred M) v)
    (MAP bumpterm l)) [sufficient3] by REWRITE_TAC [GSYM bumpmod], sufficient4;
  qed by REWRITE_TAC [bumpmod; Fun_DEF; NUMPAIR_DEST], sufficient3;
  (forall v'.
       termval M v (V v') = termval (bumpmod M) v (bumpterm (V v'))) /\
  (forall s l.
       ALL (\t. termval M v t = termval (bumpmod M) v (bumpterm t)) l
       ==> termval M v (Fn s l) =
           termval (bumpmod M) v (bumpterm (Fn s l))) [sufficient] by REWRITE_TAC [termval; bumpterm], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let BUMPFORM = Miz3_inline.prove
 (`!M p v. holds M v p = holds (bumpmod M) v (bumpform p)`,
  ("@binding:Logic/skolem.ml:600:4:BUMPFORM:0", {miz|(!(M :(?196059->bool)#(num->(?196059)list->?196059)#(num->(?196059)list->bool)).
 !p v. holds M v p = holds (bumpmod M) v (bumpform p)) [1]
proof
  let M be (?196059->bool)#(num->(?196059)list->?196059)#(num->(?196059)list->bool);
  !v. holds M v False = holds (bumpmod M) v (bumpform False) [2]
  proof
    let v be num->?196059;
  qed by ASM_REWRITE_TAC [Dom_DEF; bumpmod; bumpform; holds; Pred_DEF];
  !v a0 a1.
      holds M v (Atom a0 a1) =
      holds (bumpmod M) v (bumpform (Atom a0 a1)) [3]
  proof
    let v be num->?196059;
    let a0 be num;
    let a1 be (term)list;
    ALL (\x. termval M v x = (termval (bumpmod M) v o bumpterm) x) a1 [4]
      from REWRITE_TAC [o_THM; GSYM BUMPTERM; ALL_T];
    MAP (termval M v) a1 = MAP (termval (bumpmod M) v o bumpterm) a1 [5]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MAP_EQ),4;
    Pred M a0 (MAP (termval M v) a1) =
    Pred M a0 (MAP (termval (bumpmod M) v o bumpterm) a1) [6]
      by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),5;
    Pred M a0 (MAP (termval M v) a1) =
    Pred M a0
    (MAP (termval (Dom M,(\k zs. Fun M (NUMSND k) zs),Pred M) v)
    (MAP bumpterm a1)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM bumpmod; GSYM MAP_o]),6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC [Dom_DEF; bumpmod; bumpform; holds; Pred_DEF]),7;
  !v a0 a1.
      (!v. holds M v a1 = holds (bumpmod M) v (bumpform a1))
      ==> (!v. holds M v a0 = holds (bumpmod M) v (bumpform a0))
      ==> holds M v (a0 --> a1) =
          holds (bumpmod M) v (bumpform (a0 --> a1)) [8]
  proof
    let v be num->?196059;
    let a0 a1 be form;
    assume !v. holds M v a1 = holds (bumpmod M) v (bumpform a1) [9];
    assume !v. holds M v a0 = holds (bumpmod M) v (bumpform a0) [10];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [Dom_DEF; bumpmod; bumpform; holds; Pred_DEF]),10,9;
  !v a0 a1.
      (!v. holds M v a1 = holds (bumpmod M) v (bumpform a1))
      ==> holds M v (!! a0 a1) =
          holds (bumpmod M) v (bumpform (!! a0 a1)) [11]
  proof
    let v be num->?196059;
    let a0 be num;
    let a1 be form;
    assume !v. holds M v a1 = holds (bumpmod M) v (bumpform a1) [12];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [Dom_DEF; bumpmod; bumpform; holds; Pred_DEF]),12;
  (!v. holds M v False = holds (bumpmod M) v (bumpform False)) /\
  (!a0 a1 v.
       holds M v (Atom a0 a1) =
       holds (bumpmod M) v (bumpform (Atom a0 a1))) /\
  (!a0 a1.
       (!v. holds M v a0 = holds (bumpmod M) v (bumpform a0)) /\
       (!v. holds M v a1 = holds (bumpmod M) v (bumpform a1))
       ==> (!v.
                holds M v (a0 --> a1) =
                holds (bumpmod M) v (bumpform (a0 --> a1)))) /\
  (!a0 a1.
       (!v. holds M v a1 = holds (bumpmod M) v (bumpform a1))
       ==> (!v.
                holds M v (!! a0 a1) =
                holds (bumpmod M) v (bumpform (!! a0 a1)))) [13]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT STRIP_TAC),2,3,8,11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),13;
|miz}));;

let FUNCTIONS_FORM_BUMPFORM = Miz3_inline.prove
 (`!p f m.
        f,m IN functions_form(bumpform p)
        ==> ?k. (f = NUMPAIR 0 k) /\ k,m IN functions_form p`,
  ("@binding:Logic/skolem.ml:609:4:FUNCTIONS_FORM_BUMPFORM:0", {miz|!p f m.
    f,m IN functions_form (bumpform p)
    ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) [1]
proof
  !f m.
      f,m IN LIST_UNION (MAP functions_term (MAP bumpterm []))
      ==> (?k.
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term [])) [2]
    by REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY];
  !h t.
      (!f m.
           f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    k,m IN LIST_UNION (MAP functions_term t)))
      ==> (!f m.
               f,m IN
               LIST_UNION
               (MAP functions_term (MAP bumpterm (CONS h t)))
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        k,m IN
                        LIST_UNION (MAP functions_term (CONS h t)))) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !f m.
               f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        k,m IN LIST_UNION (MAP functions_term t)) [4];
    !f m.
    f,m IN functions_term (bumpterm h) \/
    f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
    ==> (?k.
       f = NUMPAIR 0 k /\
       (k,m IN functions_term h \/
        k,m IN LIST_UNION (MAP functions_term t))) [5]
    proof
      let f m be num;
      f,m IN functions_term (bumpterm h)
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h) \/
          (?k.
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term t)) [6]
      proof
        assume f,m IN functions_term (bumpterm h) [7];
        !s l.
            m = LENGTH l
            ==> f = NUMPAIR 0 s
            ==> ALL
                (\t.
                     f,m IN functions_term (bumpterm t)
                     ==> (?k.
                              f = NUMPAIR 0 k /\
                              k,m IN functions_term t))
                l
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     (k = s /\ m = LENGTH l \/
                      k,m IN LIST_UNION (MAP functions_term l))) [8]
        proof
          let s be num;
          let l be (term)list;
          assume m = LENGTH l [9];
          assume f = NUMPAIR 0 s [10];
          assume ALL
                 (\t.
                      f,m IN functions_term (bumpterm t)
                      ==> (?k.
                               f = NUMPAIR 0 k /\
                               k,m IN functions_term t))
                 l [11];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),11,10,9;
        !s l.
            f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l))
            ==> ALL
                (\t.
                     f,m IN functions_term (bumpterm t)
                     ==> (?k.
                              f = NUMPAIR 0 k /\
                              k,m IN functions_term t))
                l
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     (k = s /\ m = LENGTH l \/
                      k,m IN LIST_UNION (MAP functions_term l))) [12]
        proof
          let s be num;
          let l be (term)list;
          assume f,m IN
                 LIST_UNION (MAP functions_term (MAP bumpterm l)) [13];
          assume ALL
                 (\t.
                      f,m IN functions_term (bumpterm t)
                      ==> (?k.
                               f = NUMPAIR 0 k /\
                               k,m IN functions_term t))
                 l [14];
          f,m IN LIST_UNION (MAP functions_term (MAP bumpterm [])) /\
          ALL
          (\t.
               f,m IN functions_term (bumpterm t)
               ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
          []
          ==> (?k.
                   f = NUMPAIR 0 k /\
                   k,m IN LIST_UNION (MAP functions_term [])) [15]
            from REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY];
          !h t.
              (f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
               ALL
               (\t.
                    f,m IN functions_term (bumpterm t)
                    ==> (?k.
                             f = NUMPAIR 0 k /\ k,m IN functions_term t))
               t
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        k,m IN LIST_UNION (MAP functions_term t)))
              ==> f,m IN
                  LIST_UNION
                  (MAP functions_term (MAP bumpterm (CONS h t))) /\
                  ALL
                  (\t.
                       f,m IN functions_term (bumpterm t)
                       ==> (?k.
                                f = NUMPAIR 0 k /\
                                k,m IN functions_term t))
                  (CONS h t)
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       k,m IN
                       LIST_UNION (MAP functions_term (CONS h t))) [16]
          proof
            let h be term;
            let t be (term)list;
            assume f,m IN
                   LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
                   ALL
                   (\t.
                        f,m IN functions_term (bumpterm t)
                        ==> (?k.
                                 f = NUMPAIR 0 k /\
                                 k,m IN functions_term t))
                   t
                   ==> (?k.
                            f = NUMPAIR 0 k /\
                            k,m IN LIST_UNION (MAP functions_term t)) [17];
            (f,m IN functions_term (bumpterm h) \/
             f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))) /\
            (f,m IN functions_term (bumpterm h)
             ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h)) /\
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            t
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     (k,m IN functions_term h \/
                      k,m IN LIST_UNION (MAP functions_term t))) [18]
              by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),17;
            f,m IN
            functions_term (bumpterm h) UNION
            LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            (CONS h t)
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     k,m IN
                     functions_term h UNION
                     LIST_UNION (MAP functions_term t)) [19]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNION; ALL]),17,18;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),17,19;
          !l.
              f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l)) /\
              ALL
              (\t.
                   f,m IN functions_term (bumpterm t)
                   ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
              l
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       k,m IN LIST_UNION (MAP functions_term l)) [20]
            by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),15,16;
          f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l)) /\
          ALL
          (\t.
               f,m IN functions_term (bumpterm t)
               ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
          l
          ==> (?k.
                   f = NUMPAIR 0 k /\
                   k,m IN LIST_UNION (MAP functions_term l)) [21]
            by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),20;
          ?k.
              f = NUMPAIR 0 k /\
              k,m IN LIST_UNION (MAP functions_term l) [22]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),14,13,21;
          (?k. f = NUMPAIR 0 k /\ k = s /\ m = LENGTH l) \/
          (?k.
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term l)) [23]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),14,13,22;
          ?k.
              f = NUMPAIR 0 k /\ k = s /\ m = LENGTH l \/
              f = NUMPAIR 0 k /\
              k,m IN LIST_UNION (MAP functions_term l) [24]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_OR_THM]),14,13,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c")]),14,13,24;
        !s l.
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            l
            ==> f = NUMPAIR 0 s /\ m = LENGTH l \/
                f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l))
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     (k = s /\ m = LENGTH l \/
                      k,m IN LIST_UNION (MAP functions_term l))) [25]
          by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),8,12;
        !s l.
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            l
            ==> f,m IN
                (NUMPAIR 0 s,LENGTH (MAP bumpterm l)) INSERT
                LIST_UNION (MAP functions_term (MAP bumpterm l))
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     k,m IN
                     (s,LENGTH l) INSERT
                     LIST_UNION (MAP functions_term l)) [26]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; PAIR_EQ; LENGTH_MAP]),25;
        (!v.
             f,m IN functions_term (bumpterm (V v))
             ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term (V v))) /\
        (!s l.
             ALL
             (\t.
                  f,m IN functions_term (bumpterm t)
                  ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
             l
             ==> f,m IN functions_term (bumpterm (Fn s l))
             ==> (?k.
                      f = NUMPAIR 0 k /\ k,m IN functions_term (Fn s l))) [27]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bumpterm; functions_term; NOT_IN_EMPTY]),26;
        !t.
            f,m IN functions_term (bumpterm t)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t) [28]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),27;
        f,m IN functions_term (bumpterm h)
        ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h) [29]
          by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "h:term"), (parse_term "t:term"))),28;
        ?k. f = NUMPAIR 0 k /\ k,m IN functions_term h [30]
          by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,29;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),7,30;
      f,m IN functions_term (bumpterm h)
      ==> (?k.
               f = NUMPAIR 0 k /\ k,m IN functions_term h \/
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term t)) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_OR_THM]),4,6;
      f,m IN functions_term (bumpterm h)
      ==> (?k.
               f = NUMPAIR 0 k /\
               (k,m IN functions_term h \/
                k,m IN LIST_UNION (MAP functions_term t))) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c")]),4,31;
      f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
      ==> (?k.
               f = NUMPAIR 0 k /\
               (k,m IN functions_term h \/
                k,m IN LIST_UNION (MAP functions_term t))) [33]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,32,33;
    !f m.
    f,m IN
    functions_term (bumpterm h) UNION
    LIST_UNION (MAP functions_term (MAP bumpterm t))
    ==> (?k.
       f = NUMPAIR 0 k /\
       k,m IN functions_term h UNION LIST_UNION (MAP functions_term t)) [34]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNION]),4,5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),4,34;
  !a1 f m.
      f,m IN LIST_UNION (MAP functions_term (MAP bumpterm a1))
      ==> (?k.
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term a1)) [35]
    by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
  !a0 a1.
      (!f m.
           f,m IN functions_form (bumpform a0)
           ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
      (!f m.
           f,m IN functions_form (bumpform a1)
           ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
      ==> (!f m.
               f,m IN functions_form (bumpform a0) \/
               f,m IN functions_form (bumpform a1)
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        (k,m IN functions_form a0 \/
                         k,m IN functions_form a1))) [36]
    from MESON_TAC [];
  (!a1 f m.
       f,m IN LIST_UNION (MAP functions_term (MAP bumpterm a1))
       ==> (?k.
                f = NUMPAIR 0 k /\
                k,m IN LIST_UNION (MAP functions_term a1))) /\
  (!a0 a1.
       (!f m.
            f,m IN functions_form (bumpform a0)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
       (!f m.
            f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
       ==> (!f m.
                f,m IN functions_form (bumpform a0) \/
                f,m IN functions_form (bumpform a1)
                ==> (?k.
                         f = NUMPAIR 0 k /\
                         (k,m IN functions_form a0 \/
                          k,m IN functions_form a1)))) [37]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),35,36;
  (!f m.
       f,m IN functions_form (bumpform False)
       ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form False)) /\
  (!a0 a1 f m.
       f,m IN functions_form (bumpform (Atom a0 a1))
       ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form (Atom a0 a1))) /\
  (!a0 a1.
       (!f m.
            f,m IN functions_form (bumpform a0)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
       (!f m.
            f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
       ==> (!f m.
                f,m IN functions_form (bumpform (a0 --> a1))
                ==> (?k.
                         f = NUMPAIR 0 k /\
                         k,m IN functions_form (a0 --> a1)))) /\
  (!a0 a1.
       (!f m.
            f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
       ==> (!f m.
                f,m IN functions_form (bumpform (!! a0 a1))
                ==> (?k.
                         f = NUMPAIR 0 k /\
                         k,m IN functions_form (!! a0 a1)))) [38]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; bumpform; IN_UNION; NOT_IN_EMPTY]),37;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),38;
|miz}));;

let BUMPFORM_INTERPRETATION = Miz3_inline.prove
 (`interpretation (language {p}) M
   ==> interpretation (language {(bumpform p)}) (bumpmod M)`,
  ("@binding:Logic/skolem.ml:635:4:BUMPFORM_INTERPRETATION:0", {miz|parameter p be form;
parameter M be (?196145->bool)#(num->(?196145)list->?196145)#(num->(?196145)list->bool);
interpretation (language {p}) M
==> interpretation (language {bumpform p}) (bumpmod M)
proof
  (forall f l.
       f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M)
  ==> (forall f l.
           f,LENGTH l IN functions_form (bumpform p) /\
           ALL (\x. x IN Dom M) l
           ==> Fun M (NUMSND f) l IN Dom M) [sufficient2]
  proof
    assume forall f l.
        f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M [hyp];
    let f be num;
    let l be (?196145)list;
    assume f,LENGTH l IN functions_form (bumpform p) /\ ALL (\x. x IN Dom M) l [hyp2];
    NUMSND f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [FUNCTIONS_FORM_BUMPFORM; NUMPAIR_DEST]), hyp, hyp2;
  qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient3;
  (forall f l.
       f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M)
  ==> (forall f l.
           f,LENGTH l IN functions_form (bumpform p) /\
           ALL (\x. x IN Dom (bumpmod M)) l
           ==> Fun (bumpmod M) f l IN Dom (bumpmod M)) [sufficient] by REWRITE_TAC [Dom_DEF; bumpmod; Fun_DEF], sufficient2;
qed by REWRITE_TAC [LANGUAGE_1; interpretation], sufficient;
|miz}));;

let unbumpterm = new_recursive_definition term_RECURSION
  `(unbumpterm (V x) = V x) /\
   (unbumpterm (Fn k l) = Fn (NUMSND k) (MAP unbumpterm l))`;;

let unbumpform = new_recursive_definition form_RECURSION
  `(unbumpform False = False) /\
   (unbumpform (Atom p l) = Atom p (MAP unbumpterm l)) /\
   (unbumpform (q --> r) = unbumpform q --> unbumpform r) /\
   (unbumpform (!!x r) = !!x (unbumpform r))`;;

let UNBUMPTERM = Miz3_inline.prove
 (`!t. unbumpterm(bumpterm t) = t`,
  ("@binding:Logic/skolem.ml:654:4:UNBUMPTERM:0", {miz|forall t. unbumpterm (bumpterm t) = t
proof
  forall s l.
      ALL (\t. unbumpterm (bumpterm t) = t) l
      ==> Fn s (MAP unbumpterm (MAP bumpterm l)) = Fn s l [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. unbumpterm (bumpterm t) = t) l [hyp];
    ALL (\x. (unbumpterm o bumpterm) x = x) l [sufficient5] by ASM_REWRITE_TAC [o_THM], hyp;
    MAP (unbumpterm o bumpterm) l = l [sufficient4] by MATCH_MP_TAC MAP_EQ_DEGEN, sufficient5;
    MAP unbumpterm (MAP bumpterm l) = l [sufficient3] by REWRITE_TAC [GSYM MAP_o], sufficient4;
  qed by AP_TERM_TAC, sufficient3;
  (forall v. unbumpterm (bumpterm (V v)) = V v) /\
  (forall s l.
       ALL (\t. unbumpterm (bumpterm t) = t) l
       ==> unbumpterm (bumpterm (Fn s l)) = Fn s l) [sufficient] by REWRITE_TAC [unbumpterm; bumpterm; NUMPAIR_DEST], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let UNBUMPFORM = Miz3_inline.prove
 (`!p. unbumpform (bumpform p) = p`,
  ("@binding:Logic/skolem.ml:663:4:UNBUMPFORM:0", {miz|forall p. unbumpform (bumpform p) = p
proof
  now [branch]
    let a0 be num;
    let a1 be (term)list;
    thus Atom a0 (MAP unbumpterm (MAP bumpterm a1)) = Atom a0 a1
    proof
      ALL (\x. (\x. x) x = x) a1 [sufficient5] by REWRITE_TAC [ALL_T];
      MAP (\x. x) a1 = a1 [sufficient4] by MATCH_MP_TAC MAP_EQ_DEGEN, sufficient5;
      Atom a0 (MAP (\x. x) a1) = Atom a0 a1 [sufficient3] by AP_TERM_TAC, sufficient4;
    qed by REWRITE_TAC [GSYM MAP_o; o_DEF; UNBUMPTERM], sufficient3;
  end;
  now [branch2]
    let a0 a1 be form;
    assume unbumpform (bumpform a0) = a0 [hyp];
    assume unbumpform (bumpform a1) = a1 [hyp2];
    thus unbumpform (bumpform a0) --> unbumpform (bumpform a1) = a0 --> a1 by ASM_REWRITE_TAC [], hyp, hyp2;
  end;
  now [branch3]
    let a0 be num;
    let a1 be form;
    assume unbumpform (bumpform a1) = a1 [hyp3];
    thus !! a0 (unbumpform (bumpform a1)) = !! a0 a1 by ASM_REWRITE_TAC [], hyp3;
  end;
  (forall a0 a1. Atom a0 (MAP unbumpterm (MAP bumpterm a1)) = Atom a0 a1) /\
  (forall a0 a1.
       unbumpform (bumpform a0) = a0 /\ unbumpform (bumpform a1) = a1
       ==> unbumpform (bumpform a0) --> unbumpform (bumpform a1) =
           a0 --> a1) /\
  (forall a0 a1.
       unbumpform (bumpform a1) = a1
       ==> !! a0 (unbumpform (bumpform a1)) = !! a0 a1) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3;
  unbumpform (bumpform False) = False /\
  (forall a0 a1. unbumpform (bumpform (Atom a0 a1)) = Atom a0 a1) /\
  (forall a0 a1.
       unbumpform (bumpform a0) = a0 /\ unbumpform (bumpform a1) = a1
       ==> unbumpform (bumpform (a0 --> a1)) = a0 --> a1) /\
  (forall a0 a1.
       unbumpform (bumpform a1) = a1
       ==> unbumpform (bumpform (!! a0 a1)) = !! a0 a1) [sufficient] by REWRITE_TAC [unbumpform; bumpform], sufficient2;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let unbumpmod = new_definition
  `unbumpmod(M) = Dom(M),(\k zs. Fun(M) (NUMPAIR 0 k) zs),Pred(M)`;;

let UNBUMPMOD_TERM = Miz3_inline.prove
 (`!M v t. termval M v (bumpterm t) = termval (unbumpmod M) v t`,
  ("@binding:Logic/skolem.ml:675:4:UNBUMPMOD_TERM:0", {miz|!(M:(?196299->bool)#(num->(?196299)list->?196299)#(num->(?196299)list->bool)) v t. (termval M v (bumpterm t) = termval (unbumpmod M) v t)
proof
  let M be (?196299->bool)#(num->(?196299)list->?196299)#(num->(?196299)list->bool);
  let v be num->?196299;
  forall s l.
      ALL (\t. termval M v (bumpterm t) = termval (unbumpmod M) v t) l
      ==> Fun M (NUMPAIR 0 s) (MAP (termval M v) (MAP bumpterm l)) =
          Fun (unbumpmod M) s (MAP (termval (unbumpmod M) v) l) [sufficient2]
  proof
    let s be num;
    let l be (term)list;
    assume ALL (\t. termval M v (bumpterm t) = termval (unbumpmod M) v t) l [hyp];
    ALL (\x. (termval M v o bumpterm) x = termval (unbumpmod M) v x) l [sufficient7] by ASM_REWRITE_TAC [o_THM], hyp;
    MAP (termval M v o bumpterm) l = MAP (termval (unbumpmod M) v) l [sufficient6] by MATCH_MP_TAC MAP_EQ, sufficient7;
    Fun M (NUMPAIR 0 s) (MAP (termval M v o bumpterm) l) =
    Fun M (NUMPAIR 0 s) (MAP (termval (unbumpmod M) v) l) [sufficient5] by AP_TERM_TAC, sufficient6;
    Fun M (NUMPAIR 0 s) (MAP (termval M v) (MAP bumpterm l)) =
    Fun M (NUMPAIR 0 s) (MAP (termval (unbumpmod M) v) l) [sufficient4] by REWRITE_TAC [GSYM MAP_o], sufficient5;
    Fun M (NUMPAIR 0 s) (MAP (termval M v) (MAP bumpterm l)) =
    Fun M (NUMPAIR 0 s)
    (MAP (termval (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) v) l) [sufficient3] by REWRITE_TAC [GSYM unbumpmod], sufficient4;
  qed by REWRITE_TAC [unbumpmod; Fun_DEF; NUMPAIR_DEST], sufficient3;
  (forall v'.
       termval M v (bumpterm (V v')) = termval (unbumpmod M) v (V v')) /\
  (forall s l.
       ALL (\t. termval M v (bumpterm t) = termval (unbumpmod M) v t) l
       ==> termval M v (bumpterm (Fn s l)) =
           termval (unbumpmod M) v (Fn s l)) [sufficient] by REWRITE_TAC [termval; bumpterm], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let UNBUMPMOD = Miz3_inline.prove
 (`!M p (v:num->A). holds M v (bumpform p) = holds (unbumpmod M) v p`,
  ("@binding:Logic/skolem.ml:684:4:UNBUMPMOD:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) p v. (holds M v (bumpform p) <=> holds (unbumpmod M) v p)
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  now [branch]
    let v be num->A;
    thus holds M v (bumpform False) <=> holds (unbumpmod M) v False by ASM_REWRITE_TAC [Dom_DEF; unbumpmod; bumpform; holds; Pred_DEF];
  end;
  now [branch2]
    let v be num->A;
    let a0 be num;
    let a1 be (term)list;
    thus holds M v (bumpform (Atom a0 a1)) <=>
    holds (unbumpmod M) v (Atom a0 a1)
    proof
      ALL (\x. (termval M v o bumpterm) x = termval (unbumpmod M) v x) a1 [sufficient5] by REWRITE_TAC [o_THM; GSYM UNBUMPMOD_TERM; ALL_T];
      MAP (termval M v o bumpterm) a1 = MAP (termval (unbumpmod M) v) a1 [sufficient4] by MATCH_MP_TAC MAP_EQ, sufficient5;
      Pred M a0 (MAP (termval M v o bumpterm) a1) <=>
      Pred M a0 (MAP (termval (unbumpmod M) v) a1) [sufficient3] by AP_TERM_TAC, sufficient4;
      Pred M a0 (MAP (termval M v) (MAP bumpterm a1)) <=>
      Pred M a0
      (MAP (termval (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) v) a1) [sufficient2] by REWRITE_TAC [GSYM unbumpmod; GSYM MAP_o], sufficient3;
    qed by ASM_REWRITE_TAC [Dom_DEF; unbumpmod; bumpform; holds; Pred_DEF], sufficient2;
  end;
  now [branch3]
    let v be num->A;
    let a0 a1 be form;
    assume forall v. holds M v (bumpform a0) <=> holds (unbumpmod M) v a0 [hyp];
    assume forall v. holds M v (bumpform a1) <=> holds (unbumpmod M) v a1 [hyp2];
    thus holds M v (bumpform (a0 --> a1)) <=> holds (unbumpmod M) v (a0 --> a1) by ASM_REWRITE_TAC [Dom_DEF; unbumpmod; bumpform; holds; Pred_DEF], hyp, hyp2;
  end;
  now [branch4]
    let v be num->A;
    let a0 be num;
    let a1 be form;
    assume forall v. holds M v (bumpform a1) <=> holds (unbumpmod M) v a1 [hyp3];
    thus holds M v (bumpform (!! a0 a1)) <=> holds (unbumpmod M) v (!! a0 a1) by ASM_REWRITE_TAC [Dom_DEF; unbumpmod; bumpform; holds; Pred_DEF], hyp3;
  end;
  (forall v. holds M v (bumpform False) <=> holds (unbumpmod M) v False) /\
  (forall a0 a1 v.
       holds M v (bumpform (Atom a0 a1)) <=>
       holds (unbumpmod M) v (Atom a0 a1)) /\
  (forall a0 a1.
       (forall v. holds M v (bumpform a0) <=> holds (unbumpmod M) v a0) /\
       (forall v. holds M v (bumpform a1) <=> holds (unbumpmod M) v a1)
       ==> (forall v.
                holds M v (bumpform (a0 --> a1)) <=>
                holds (unbumpmod M) v (a0 --> a1))) /\
  (forall a0 a1.
       (forall v. holds M v (bumpform a1) <=> holds (unbumpmod M) v a1)
       ==> (forall v.
                holds M v (bumpform (!! a0 a1)) <=>
                holds (unbumpmod M) v (!! a0 a1))) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Mapping terms and formulas into terms for unique Skolem functions.        *)
(* ------------------------------------------------------------------------- *)

let NUMLIST = new_recursive_definition list_RECURSION
  `(NUMLIST [] = 0) /\
   (NUMLIST (CONS h t) = NUMPAIR h (NUMLIST t) + 1)`;;

let NUMLIST_INJ = Miz3_inline.prove
 (`!l1 l2. (NUMLIST l1 = NUMLIST l2) = (l1 = l2)`,
  ("@binding:Logic/skolem.ml:701:4:NUMLIST_INJ:0", {miz|!l1 l2. (NUMLIST l1 = NUMLIST l2) = l1 = l2 [1]
proof
  (NUMLIST ([] :(num)list) = NUMLIST ([] :(num)list)) =
  ([] :(num)list) =
  ([] :(num)list) [2]
    by ASM_REWRITE_TAC
  [NUMLIST; GSYM ADD1; SUC_INJ; NOT_SUC; CONS_11; NOT_CONS_NIL; NUMPAIR_INJ];
  !h t.
      (NUMLIST [] = NUMLIST t) = [] = t
      ==> (NUMLIST [] = NUMLIST (CONS h t)) = [] = CONS h t [3]
  proof
    let h be num;
    let t be (num)list;
    assume (NUMLIST [] = NUMLIST t) = [] = t [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [NUMLIST; GSYM ADD1; SUC_INJ; NOT_SUC; CONS_11; NOT_CONS_NIL; NUMPAIR_INJ]),4;
  (!h t.
      (!l2. (NUMLIST t = NUMLIST l2) = t = l2)
      ==> (NUMLIST (CONS h t) = NUMLIST []) = CONS h t = []) [5]
  proof
    let h be num;
    let t be (num)list;
    assume !l2. (NUMLIST t = NUMLIST l2) = t = l2 [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC
  [NUMLIST; GSYM ADD1; SUC_INJ; NOT_SUC; CONS_11; NOT_CONS_NIL; NUMPAIR_INJ]),6;
  !h h' t t'.
      (NUMLIST (CONS h t) = NUMLIST t') = CONS h t = t'
      ==> (!l2. (NUMLIST t = NUMLIST l2) = t = l2)
      ==> (NUMLIST (CONS h t) = NUMLIST (CONS h' t')) =
          CONS h t =
          CONS h' t' [7]
  proof
    let h h' be num;
    let t t' be (num)list;
    assume (NUMLIST (CONS h t) = NUMLIST t') = CONS h t = t' [8];
    assume !l2. (NUMLIST t = NUMLIST l2) = t = l2 [9];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [NUMLIST; GSYM ADD1; SUC_INJ; NOT_SUC; CONS_11; NOT_CONS_NIL; NUMPAIR_INJ]),9,8;
qed
  by MIZ3_HOL_BRANCHES [] 4 (REPEAT (orelse_ LIST_INDUCT_TAC STRIP_TAC)),2,3,5,7;
|miz}));;

let num_of_term = new_nested_recursive_definition term_RECURSION
  `(!x. num_of_term (V x) = NUMPAIR 0 x) /\
   (!f l. num_of_term (Fn f l) =
            NUMPAIR 1 (NUMPAIR f (NUMLIST(MAP num_of_term l))))`;;

let NUM_OF_TERM_INJ = Miz3_inline.prove
 (`!s t. (num_of_term s = num_of_term t) = (s = t)`,
  ("@binding:Logic/skolem.ml:712:4:NUM_OF_TERM_INJ:0", {miz|forall s t. num_of_term s = num_of_term t <=> s = t
proof
  now [branch]
    let v v' be num;
    thus num_of_term (V v) = num_of_term (V v') <=> V v = V v' by (ASM_REWRITE_TAC [num_of_term; NUMPAIR_INJ; NUMLIST_INJ; ARITH] THEN REWRITE_TAC [term_INJ; term_DISTINCT]);
  end;
  now [branch2]
    let v s be num;
    let l be (term)list;
    assume ALL (\t. num_of_term (V v) = num_of_term t <=> V v = t) l [hyp];
    thus num_of_term (V v) = num_of_term (Fn s l) <=> V v = Fn s l by (ASM_REWRITE_TAC [num_of_term; NUMPAIR_INJ; NUMLIST_INJ; ARITH] THEN REWRITE_TAC [term_INJ; term_DISTINCT]), hyp;
  end;
  now [branch3]
    let s v be num;
    let l be (term)list;
    assume ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l [hyp2];
    thus num_of_term (Fn s l) = num_of_term (V v) <=> Fn s l = V v by (ASM_REWRITE_TAC [num_of_term; NUMPAIR_INJ; NUMLIST_INJ; ARITH] THEN REWRITE_TAC [term_INJ; term_DISTINCT]), hyp2;
  end;
  now [branch4]
    let s s' be num;
    let l l' be (term)list;
    assume ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l [hyp3];
    assume ALL (\t. num_of_term (Fn s l) = num_of_term t <=> Fn s l = t) l' [hyp4];
    thus num_of_term (Fn s l) = num_of_term (Fn s' l') <=> Fn s l = Fn s' l'
    proof
      MAP num_of_term l = MAP num_of_term l' ==> l = l' [forward]
      proof
        ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t)
        ([] :(term)list) /\
        MAP num_of_term ([] :(term)list) = MAP num_of_term ([] :(term)list)
        ==> ([] :(term)list) = ([] :(term)list) [branch5] by REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL];
        now [branch6]
          let h be term;
          let t be (term)list;
          thus ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) [] /\
          MAP num_of_term [] = MAP num_of_term (CONS h t)
          ==> [] = CONS h t by REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL];
        end;
        now [branch7]
          let h be term;
          let t be (term)list;
          thus (ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) (CONS h t) /\
          MAP num_of_term (CONS h t) = MAP num_of_term []
          ==> CONS h t = []) by REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL];
        end;
        now [branch8]
          let h h' be term;
          let t t' be (term)list;
          assume forall l'.
              ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) t /\
              MAP num_of_term t = MAP num_of_term l'
              ==> t = l' [hyp7];
          assume ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) (CONS h t) /\
          MAP num_of_term (CONS h t) = MAP num_of_term t'
          ==> CONS h t = t' [hyp8];
          thus ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) (CONS h t) /\
          MAP num_of_term (CONS h t) = MAP num_of_term (CONS h' t')
          ==> CONS h t = CONS h' t'
          proof
            ((forall t. num_of_term h = num_of_term t <=> h = t) /\
             ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) t) /\
            num_of_term h = num_of_term h' /\
            MAP num_of_term t = MAP num_of_term t'
            ==> h = h' /\ t = t' [sufficient9] by ASM_MESON_TAC [], hyp7, hyp8;
          qed by REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL], sufficient9;
        end;
        forall l l'.
            ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l /\
            MAP num_of_term l = MAP num_of_term l'
            ==> l = l' [sufficient8] by REPEAT (orelse_ LIST_INDUCT_TAC GEN_TAC), branch5, branch6, branch7, branch8;
        forall l'.
            ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l /\
            MAP num_of_term l = MAP num_of_term l'
            ==> l = l' [sufficient7] by SPEC_TAC (`l:term list`, `l:term list`), sufficient8;
        ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l /\
        MAP num_of_term l = MAP num_of_term l'
        ==> l = l' [sufficient6] by SPEC_TAC (`l':term list`, `l':term list`), sufficient7;
        ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l
        ==> MAP num_of_term l = MAP num_of_term l'
        ==> l = l' [sufficient5] by REWRITE_TAC [IMP_IMP], sufficient6;
        ALL (\s. forall t. num_of_term s = num_of_term t <=> s = t) l
        ==> MAP num_of_term l = MAP num_of_term l'
        ==> l = l' [sufficient4] by POP_ASSUM (K ALL_TAC), hyp4, sufficient5;
      qed by MATCH_MP_TAC, sufficient4, hyp3;
      l = l' ==> MAP num_of_term l = MAP num_of_term l' [backward] by MESON_TAC [], hyp3, hyp4;
      MAP num_of_term l = MAP num_of_term l' <=> l = l' [sufficient3] by EQ_TAC, forward, backward;
      s = s' /\ MAP num_of_term l = MAP num_of_term l' <=> s = s' /\ l = l' [sufficient2] by AP_TERM_TAC, sufficient3;
      s = s' /\ MAP num_of_term l = MAP num_of_term l' <=> Fn s l = Fn s' l' [sufficient] by REWRITE_TAC [term_INJ; term_DISTINCT], sufficient2;
    qed by ASM_REWRITE_TAC [num_of_term; NUMPAIR_INJ; NUMLIST_INJ; ARITH], hyp3, hyp4, sufficient;
  end;
qed by REPEAT (orelse_ (MATCH_MP_TAC term_INDUCT) STRIP_TAC), branch, branch2, branch3, branch4;
|miz}));;

let num_of_form = new_recursive_definition form_RECURSION
  `(num_of_form False = NUMPAIR 0 0) /\
   (num_of_form (Atom p l) =
        NUMPAIR 1 (NUMPAIR p (NUMLIST(MAP num_of_term l)))) /\
   (num_of_form (q --> r) =
        NUMPAIR 2 (NUMPAIR (num_of_form q) (num_of_form r))) /\
   (num_of_form (!!x q) = NUMPAIR 3 (NUMPAIR x (num_of_form q)))`;;

let NUMLIST_NUM_OF_TERM = Miz3_inline.prove
 (`!l1 l2. (NUMLIST (MAP num_of_term l1) = NUMLIST (MAP num_of_term l2)) =
           (l1 = l2)`,
  ("@binding:Logic/skolem.ml:736:4:NUMLIST_NUM_OF_TERM:0", {miz|!l1 l2.
    (NUMLIST (MAP num_of_term l1) = NUMLIST (MAP num_of_term l2)) =
    l1 =
    l2 [1]
proof
  (NUMLIST (MAP num_of_term ([] :(term)list)) =
   NUMLIST (MAP num_of_term ([] :(term)list))) =
  ([] :(term)list) =
  ([] :(term)list) [2]
    by REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL];
  !h t.
      (NUMLIST (MAP num_of_term []) = NUMLIST (MAP num_of_term t)) =
      [] =
      t
      ==> (NUMLIST (MAP num_of_term []) =
           NUMLIST (MAP num_of_term (CONS h t))) =
          [] =
          CONS h t [3]
  proof
    let h be term;
    let t be (term)list;
    assume (NUMLIST (MAP num_of_term []) = NUMLIST (MAP num_of_term t)) =
           [] =
           t [4];
    ~(0 = NUMPAIR (num_of_term h) (NUMLIST (MAP num_of_term t)) + 1) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM ADD1; NOT_SUC; SUC_INJ; NUMPAIR_INJ; NUM_OF_TERM_INJ]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL]),4,5;
  (!h t.
      (!l2.
           (NUMLIST (MAP num_of_term t) = NUMLIST (MAP num_of_term l2)) =
           t =
           l2)
      ==> (NUMLIST (MAP num_of_term (CONS h t)) =
           NUMLIST (MAP num_of_term [])) =
          CONS h t =
          []) [6]
  proof
    let h be term;
    let t be (term)list;
    assume !l2.
               (NUMLIST (MAP num_of_term t) =
                NUMLIST (MAP num_of_term l2)) =
               t =
               l2 [7];
    ~(NUMPAIR (num_of_term h) (NUMLIST (MAP num_of_term t)) + 1 = 0) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [GSYM ADD1; NOT_SUC; SUC_INJ; NUMPAIR_INJ; NUM_OF_TERM_INJ]),7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL]),7,8;
  !h h' t t'.
      (NUMLIST (MAP num_of_term (CONS h t)) =
       NUMLIST (MAP num_of_term t')) =
      CONS h t =
      t'
      ==> (!l2.
               (NUMLIST (MAP num_of_term t) =
                NUMLIST (MAP num_of_term l2)) =
               t =
               l2)
      ==> (NUMLIST (MAP num_of_term (CONS h t)) =
           NUMLIST (MAP num_of_term (CONS h' t'))) =
          CONS h t =
          CONS h' t' [9]
  proof
    let h h' be term;
    let t t' be (term)list;
    assume (NUMLIST (MAP num_of_term (CONS h t)) =
            NUMLIST (MAP num_of_term t')) =
           CONS h t =
           t' [10];
    assume !l2.
               (NUMLIST (MAP num_of_term t) =
                NUMLIST (MAP num_of_term l2)) =
               t =
               l2 [11];
    (NUMPAIR (num_of_term h) (NUMLIST (MAP num_of_term t)) + 1 =
    NUMPAIR (num_of_term h') (NUMLIST (MAP num_of_term t')) + 1) =
    (h = h' /\ t = t') [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM ADD1; NOT_SUC; SUC_INJ; NUMPAIR_INJ; NUM_OF_TERM_INJ]),11,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_CONS_NIL; MAP; NUMLIST; num_of_term; CONS_11; ALL]),11,10,12;
qed
  by MIZ3_HOL_BRANCHES [] 4 (REPEAT (orelse_ LIST_INDUCT_TAC GEN_TAC)),2,3,6,9;
|miz}));;

let NUM_OF_FORM_INJ = Miz3_inline.prove
 (`!q r. (num_of_form q = num_of_form r) = (q = r)`,
  ("@binding:Logic/skolem.ml:743:4:NUM_OF_FORM_INJ:0", {miz|forall q r. num_of_form q = num_of_form r <=> q = r
proof
  forall r. num_of_form False = num_of_form r <=> False = r [branch]
  proof
    (num_of_form False = num_of_form False <=> False = False) /\
    (forall a0 a1.
         num_of_form False = num_of_form (Atom a0 a1) <=>
         False = Atom a0 a1) /\
    (forall a0 a1.
         (num_of_form False = num_of_form a0 <=> False = a0) /\
         (num_of_form False = num_of_form a1 <=> False = a1)
         ==> (num_of_form False = num_of_form (a0 --> a1) <=>
              False = a0 --> a1)) /\
    (forall a0 a1.
         (num_of_form False = num_of_form a1 <=> False = a1)
         ==> (num_of_form False = num_of_form (!! a0 a1) <=>
              False = !! a0 a1)) [sufficient2] by ASM_REWRITE_TAC
      [num_of_form;
      NUMPAIR_INJ;
      ARITH;
      form_DISTINCT;
      form_INJ;
      NUMLIST_NUM_OF_TERM];
  qed by MATCH_MP_TAC form_INDUCTION, sufficient2;
  forall a0 a1 r.
      num_of_form (Atom a0 a1) = num_of_form r <=> Atom a0 a1 = r [branch2]
  proof
    let a0 be num;
    let a1 be (term)list;
    (num_of_form (Atom a0 a1) = num_of_form False <=> Atom a0 a1 = False) /\
    (forall a0' a1'.
         num_of_form (Atom a0 a1) = num_of_form (Atom a0' a1') <=>
         Atom a0 a1 = Atom a0' a1') /\
    (forall a0' a1'.
         (num_of_form (Atom a0 a1) = num_of_form a0' <=> Atom a0 a1 = a0') /\
         (num_of_form (Atom a0 a1) = num_of_form a1' <=> Atom a0 a1 = a1')
         ==> (num_of_form (Atom a0 a1) = num_of_form (a0' --> a1') <=>
              Atom a0 a1 = a0' --> a1')) /\
    (forall a0' a1'.
         (num_of_form (Atom a0 a1) = num_of_form a1' <=> Atom a0 a1 = a1')
         ==> (num_of_form (Atom a0 a1) = num_of_form (!! a0' a1') <=>
              Atom a0 a1 = !! a0' a1')) [sufficient3] by ASM_REWRITE_TAC
      [num_of_form;
      NUMPAIR_INJ;
      ARITH;
      form_DISTINCT;
      form_INJ;
      NUMLIST_NUM_OF_TERM];
  qed by MATCH_MP_TAC form_INDUCTION, sufficient3;
  forall a0 a1.
      (forall r. num_of_form a0 = num_of_form r <=> a0 = r) /\
      (forall r. num_of_form a1 = num_of_form r <=> a1 = r)
      ==> (forall r.
               num_of_form (a0 --> a1) = num_of_form r <=> a0 --> a1 = r) [branch3]
  proof
    let a0 a1 be form;
    assume (forall r. num_of_form a0 = num_of_form r <=> a0 = r) /\
    (forall r. num_of_form a1 = num_of_form r <=> a1 = r) [hyp];
    (num_of_form (a0 --> a1) = num_of_form False <=> a0 --> a1 = False) /\
    (forall a0' a1'.
         num_of_form (a0 --> a1) = num_of_form (Atom a0' a1') <=>
         a0 --> a1 = Atom a0' a1') /\
    (forall a0' a1'.
         (num_of_form (a0 --> a1) = num_of_form a0' <=> a0 --> a1 = a0') /\
         (num_of_form (a0 --> a1) = num_of_form a1' <=> a0 --> a1 = a1')
         ==> (num_of_form (a0 --> a1) = num_of_form (a0' --> a1') <=>
              a0 --> a1 = a0' --> a1')) /\
    (forall a0' a1'.
         (num_of_form (a0 --> a1) = num_of_form a1' <=> a0 --> a1 = a1')
         ==> (num_of_form (a0 --> a1) = num_of_form (!! a0' a1') <=>
              a0 --> a1 = !! a0' a1')) [sufficient4] by ASM_REWRITE_TAC
      [num_of_form;
      NUMPAIR_INJ;
      ARITH;
      form_DISTINCT;
      form_INJ;
      NUMLIST_NUM_OF_TERM], hyp;
  qed by MATCH_MP_TAC form_INDUCTION, sufficient4;
  forall a0 a1.
      (forall r. num_of_form a1 = num_of_form r <=> a1 = r)
      ==> (forall r.
               num_of_form (!! a0 a1) = num_of_form r <=> !! a0 a1 = r) [branch4]
  proof
    let a0 be num;
    let a1 be form;
    assume forall r. num_of_form a1 = num_of_form r <=> a1 = r [hyp2];
    (num_of_form (!! a0 a1) = num_of_form False <=> !! a0 a1 = False) /\
    (forall a0' a1'.
         num_of_form (!! a0 a1) = num_of_form (Atom a0' a1') <=>
         !! a0 a1 = Atom a0' a1') /\
    (forall a0' a1'.
         (num_of_form (!! a0 a1) = num_of_form a0' <=> !! a0 a1 = a0') /\
         (num_of_form (!! a0 a1) = num_of_form a1' <=> !! a0 a1 = a1')
         ==> (num_of_form (!! a0 a1) = num_of_form (a0' --> a1') <=>
              !! a0 a1 = a0' --> a1')) /\
    (forall a0' a1'.
         (num_of_form (!! a0 a1) = num_of_form a1' <=> !! a0 a1 = a1')
         ==> (num_of_form (!! a0 a1) = num_of_form (!! a0' a1') <=>
              !! a0 a1 = !! a0' a1')) [sufficient5] by ASM_REWRITE_TAC
      [num_of_form;
      NUMPAIR_INJ;
      ARITH;
      form_DISTINCT;
      form_INJ;
      NUMLIST_NUM_OF_TERM], hyp2;
  qed by MATCH_MP_TAC form_INDUCTION, sufficient5;
  (forall r. num_of_form False = num_of_form r <=> False = r) /\
  (forall a0 a1 r.
       num_of_form (Atom a0 a1) = num_of_form r <=> Atom a0 a1 = r) /\
  (forall a0 a1.
       (forall r. num_of_form a0 = num_of_form r <=> a0 = r) /\
       (forall r. num_of_form a1 = num_of_form r <=> a1 = r)
       ==> (forall r.
                num_of_form (a0 --> a1) = num_of_form r <=> a0 --> a1 = r)) /\
  (forall a0 a1.
       (forall r. num_of_form a1 = num_of_form r <=> a1 = r)
       ==> (forall r.
                num_of_form (!! a0 a1) = num_of_form r <=> !! a0 a1 = r)) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3, branch4;
qed by MATCH_MP_TAC form_INDUCTION, sufficient;
|miz}));;

let form_of_num = new_definition
  `form_of_num x = @p. num_of_form p = x`;;

let FORM_OF_NUM = Miz3_inline.prove
 (`form_of_num(num_of_form p) = p`,
  ("@binding:Logic/skolem.ml:757:4:FORM_OF_NUM:0", {miz|parameter p be form;
form_of_num (num_of_form p) = p by REWRITE_TAC [form_of_num; NUM_OF_FORM_INJ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Skolemization function.                                                   *)
(* ------------------------------------------------------------------------- *)

let SKOLEMIZE = new_definition
  `SKOLEMIZE p = Skopre (num_of_form(bumpform p) + 1) (bumpform p)`;;

let SKOLEMIZE_WORKS = Miz3_inline.prove
 (`!p. universal(SKOLEMIZE p) /\
       (FV(SKOLEMIZE p) = FV(bumpform p)) /\
       (predicates_form (SKOLEMIZE p) = predicates_form (bumpform p)) /\
       functions_form (bumpform p) SUBSET functions_form (SKOLEMIZE p) /\
       functions_form (SKOLEMIZE p) SUBSET
        {NUMPAIR k l,m | k,l,m | k = num_of_form(bumpform p) + 1} UNION
        functions_form (bumpform p) /\
       (!M. interpretation (language {(bumpform p)}) M /\
            ~(Dom M = EMPTY) /\
            (!v:num->A. valuation M v ==> holds M v (bumpform p))
            ==> ?M'. (Dom M' = Dom M) /\
                     (Pred M' = Pred M) /\
                     (!g zs. ~(Fun M' g zs = Fun M g zs)
                             ==> (?l. g =
                                     NUMPAIR (num_of_form(bumpform p) + 1)
                                             l)) /\
                     interpretation (language {(SKOLEMIZE p)}) M' /\
                     (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) /\
       (!N. interpretation (language {(SKOLEMIZE p)}) N /\
            ~(Dom(N) = EMPTY)
            ==> !v:num->A. valuation(N) v /\ holds N v (SKOLEMIZE p)
                           ==> holds N v (bumpform p))`,
  ("@binding:Logic/skolem.ml:768:4:SKOLEMIZE_WORKS:0", {miz|!p. (universal (SKOLEMIZE p) /\
FV (SKOLEMIZE p) = FV (bumpform p) /\
predicates_form (SKOLEMIZE p) = predicates_form (bumpform p) /\
functions_form (bumpform p) SUBSET functions_form (SKOLEMIZE p) /\
functions_form (SKOLEMIZE p) SUBSET
{NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1} UNION
functions_form (bumpform p) /\
(forall M.
     interpretation (language {bumpform p}) M /\
     ~(Dom M = {}) /\
     (!(v :num->A). valuation M v ==> holds M v (bumpform p))
     ==> (exists M'.
              Dom M' = Dom M /\
              Pred M' = Pred M /\
              (forall g zs.
                   ~(Fun M' g zs = Fun M g zs)
                   ==> (exists l.
                            g =
                            NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
              interpretation (language {SKOLEMIZE p}) M' /\
              (!(v :num->A).
               valuation M' v ==> holds M' v (SKOLEMIZE p)))) /\
(forall N.
     interpretation (language {SKOLEMIZE p}) N /\ ~(Dom N = {})
     ==> (!(v :num->A).
          valuation N v /\ holds N v (SKOLEMIZE p)
          ==> holds N v (bumpform p))))
proof
  let p be form;
  (forall a1 x l m.
       ~(NUMPAIR (x + 1) l,m IN
         LIST_UNION (MAP functions_term (MAP bumpterm a1)))) /\
  (forall a0 a1.
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0))) /\
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
       ==> (forall x l m.
                ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0) \/
                  NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))) [sufficient7]
  proof
    thus forall a1 x l m.
        ~(NUMPAIR (x + 1) l,m IN
          LIST_UNION (MAP functions_term (MAP bumpterm a1)))
    proof
      let a1 be (term)list;
      let x l m be num;
      forall z y x.
          ~(NUMPAIR (x + 1) y,z IN
            LIST_UNION (MAP (functions_term o bumpterm) [])) [base] by ASM_REWRITE_TAC [LIST_UNION; NOT_IN_EMPTY; MAP];
      now [step]
        let h be term;
        let t be (term)list;
        assume forall z y x.
            ~(NUMPAIR (x + 1) y,z IN
              LIST_UNION (MAP (functions_term o bumpterm) t)) [hyp2];
        thus forall z y x.
            ~(NUMPAIR (x + 1) y,z IN
              LIST_UNION (MAP (functions_term o bumpterm) (CONS h t)))
        proof
          forall s l.
              ALL
              (\t.
                   forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
              l
              ==> (forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN
                         (NUMPAIR 0 s,LENGTH (MAP bumpterm l)) INSERT
                         LIST_UNION (MAP functions_term (MAP bumpterm l)))) [sufficient18]
          proof
            let s be num;
            ALL
            (\t.
                 forall z y x.
                     ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
            []
            ==> (forall z y x.
                     ~(NUMPAIR (x + 1) y,z IN
                       (NUMPAIR 0 s,LENGTH (MAP bumpterm [])) INSERT
                       LIST_UNION (MAP functions_term (MAP bumpterm [])))) [base2] by REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY; IN_INSERT; ALL; PAIR_EQ; NUMPAIR_INJ; ARITH_RULE `~(x + 1 = 0)`];
            now [step2]
              let h be term;
              let t be (term)list;
              assume ALL
              (\t.
                   forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
              t
              ==> (forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN
                         (NUMPAIR 0 s,LENGTH (MAP bumpterm t)) INSERT
                         LIST_UNION (MAP functions_term (MAP bumpterm t)))) [hyp3];
              thus ALL
              (\t.
                   forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
              (CONS h t)
              ==> (forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN
                         (NUMPAIR 0 s,LENGTH (MAP bumpterm (CONS h t))) INSERT
                         LIST_UNION (MAP functions_term (MAP bumpterm (CONS h t)))))
              proof
                (forall z y x. ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm h))) /\
                ALL
                (\t.
                     forall z y x.
                         ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
                t
                ==> (forall z y x.
                         ~(NUMPAIR (x + 1) y,z IN
                           functions_term (bumpterm h) UNION
                           LIST_UNION (MAP functions_term (MAP bumpterm t)))) [sufficient20]
                proof
                  assume (forall z y x. ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm h))) /\
                  ALL
                  (\t.
                       forall z y x.
                           ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
                  t [hyp4];
                  forall z y x. ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm h)) [part3] by MESON_TAC, hyp4;
                  ALL
                  (\t.
                       forall z y x.
                           ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
                  t [part4] by MESON_TAC, hyp4;
                  let z y x be num;
                  (forall z y x.
                       ~(NUMPAIR (x + 1) y,z IN
                         (NUMPAIR 0 s,LENGTH (MAP bumpterm t)) INSERT
                         LIST_UNION (MAP functions_term (MAP bumpterm t))))
                  ==> ~(NUMPAIR (x + 1) y,z IN
                        LIST_UNION (MAP functions_term (MAP bumpterm t))) [sufficient22] by (REWRITE_TAC [IN_INSERT; DE_MORGAN_THM] THEN MESON_TAC []), hyp3, part3, part4;
                  ~(NUMPAIR (x + 1) y,z IN
                    LIST_UNION (MAP functions_term (MAP bumpterm t))) [sufficient21] by FIRST_ASSUM (fun th -> FIRST_ASSUM ((o) MP_TAC (MATCH_MP th))), hyp3, part3, part4, sufficient22;
                qed by ASM_REWRITE_TAC [IN_UNION; DE_MORGAN_THM], hyp3, part3, part4, sufficient21;
                (forall z y x. ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm h))) /\
                ALL
                (\t.
                     forall z y x.
                         ~(NUMPAIR (x + 1) y,z IN functions_term (bumpterm t)))
                t
                ==> (forall z y x.
                         ~(NUMPAIR (x + 1) y,z =
                           NUMPAIR 0 s,LENGTH (CONS (bumpterm h) (MAP bumpterm t)) \/
                           NUMPAIR (x + 1) y,z IN
                           functions_term (bumpterm h) UNION
                           LIST_UNION (MAP functions_term (MAP bumpterm t)))) [sufficient19] by REWRITE_TAC [PAIR_EQ; NUMPAIR_INJ; ARITH_RULE `~(x + 1 = 0)`], sufficient20;
              qed by REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY; IN_INSERT; ALL], sufficient19;
            end;
          qed by LIST_INDUCT_TAC, base2, step2;
          (forall v z y x.
               ~(NUMPAIR (x + 1) y,z IN (functions_term o bumpterm) (V v))) /\
          (forall s l.
               ALL
               (\t.
                    forall z y x.
                        ~(NUMPAIR (x + 1) y,z IN (functions_term o bumpterm) t))
               l
               ==> (forall z y x.
                        ~(NUMPAIR (x + 1) y,z IN
                          (functions_term o bumpterm) (Fn s l)))) [sufficient17] by REWRITE_TAC [functions_term; bumpterm; o_THM; NOT_IN_EMPTY], sufficient18;
          forall t z y x. ~(NUMPAIR (x + 1) y,z IN (functions_term o bumpterm) t) [sufficient16] by MATCH_MP_TAC term_INDUCT, sufficient17;
          forall t z y x. ~(NUMPAIR (x + 1) y,z IN (functions_term o bumpterm) t) [sufficient15] by POP_ASSUM (K ALL_TAC), hyp2, sufficient16;
          forall z y x. ~(NUMPAIR (x + 1) y,z IN (functions_term o bumpterm) h) [sufficient14] by SPEC_TAC (`h:term`, `t:term`), hyp2, sufficient15;
          forall z y x.
              ~(NUMPAIR (x + 1) y,z IN
                (functions_term o bumpterm) h UNION
                LIST_UNION (MAP (functions_term o bumpterm) t)) [sufficient13] by ASM_REWRITE_TAC [IN_UNION], hyp2, sufficient14;
        qed by ASM_REWRITE_TAC [LIST_UNION; NOT_IN_EMPTY; MAP], hyp2, sufficient13;
      end;
      forall l z y x.
          ~(NUMPAIR (x + 1) y,z IN
            LIST_UNION (MAP (functions_term o bumpterm) l)) [sufficient12] by LIST_INDUCT_TAC, base, step;
      forall z y x.
          ~(NUMPAIR (x + 1) y,z IN
            LIST_UNION (MAP (functions_term o bumpterm) a1)) [sufficient11] by SPEC_TAC (`a1:term list`, `l:term list`), sufficient12;
      forall y x.
          ~(NUMPAIR (x + 1) y,m IN
            LIST_UNION (MAP (functions_term o bumpterm) a1)) [sufficient10] by SPEC_TAC (`m:num`, `z:num`), sufficient11;
      forall x.
          ~(NUMPAIR (x + 1) l,m IN
            LIST_UNION (MAP (functions_term o bumpterm) a1)) [sufficient9] by SPEC_TAC (`l:num`, `y:num`), sufficient10;
      ~(NUMPAIR (x + 1) l,m IN
        LIST_UNION (MAP (functions_term o bumpterm) a1)) [sufficient8] by SPEC_TAC (`x:num`, `x:num`), sufficient9;
    qed by REWRITE_TAC [GSYM MAP_o], sufficient8;
    thus forall a0 a1.
        (forall x l m.
             ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0))) /\
        (forall x l m.
             ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
        ==> (forall x l m.
                 ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0) \/
                   NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
    proof
      let a0 a1 be form;
      assume (forall x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0))) /\
      (forall x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1))) [hyp];
      forall x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0)) [part] by MESON_TAC, hyp;
      forall x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)) [part2] by MESON_TAC, hyp;
    qed by ASM_REWRITE_TAC [], part, part2;
  end;
  (forall x l m. ~(NUMPAIR (x + 1) l,m IN ({} :num#num->bool))) /\
  (forall a1 x l m.
       ~(NUMPAIR (x + 1) l,m IN
         LIST_UNION (MAP functions_term (MAP bumpterm a1)))) /\
  (forall a0 a1.
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0))) /\
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
       ==> (forall x l m.
                ~(NUMPAIR (x + 1) l,m IN
                  functions_form (bumpform a0) UNION
                  functions_form (bumpform a1)))) [sufficient6] by REWRITE_TAC [IN_UNION; NOT_IN_EMPTY], sufficient7;
  (forall x l m.
       ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform False))) /\
  (forall a0 a1 x l m.
       ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform (Atom a0 a1)))) /\
  (forall a0 a1.
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a0))) /\
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
       ==> (forall x l m.
                ~(NUMPAIR (x + 1) l,m IN
                  functions_form (bumpform (a0 --> a1))))) /\
  (forall a0 a1.
       (forall x l m.
            ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform a1)))
       ==> (forall x l m.
                ~(NUMPAIR (x + 1) l,m IN
                  functions_form (bumpform (!! a0 a1))))) [sufficient5] by REWRITE_TAC [bumpform; functions_form], sufficient6;
  forall p x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform p)) [sufficient4] by MATCH_MP_TAC form_INDUCTION, sufficient5;
  forall x l m. ~(NUMPAIR (x + 1) l,m IN functions_form (bumpform p)) [sufficient3] by SPEC_TAC (`p:form`, `p:form`), sufficient4;
  forall l m.
      ~(NUMPAIR (num_of_form (bumpform p) + 1) l,m IN
        functions_form (bumpform p)) [sufficient2] by SPEC_TAC (`num_of_form(bumpform p)`, `x:num`), sufficient3;
  universal (Skopre (num_of_form (bumpform p) + 1) (bumpform p)) /\
  FV (Skopre (num_of_form (bumpform p) + 1) (bumpform p)) =
  FV (bumpform p) /\
  predicates_form (Skopre (num_of_form (bumpform p) + 1) (bumpform p)) =
  predicates_form (bumpform p) /\
  functions_form (bumpform p) SUBSET
  functions_form (Skopre (num_of_form (bumpform p) + 1) (bumpform p)) /\
  functions_form (Skopre (num_of_form (bumpform p) + 1) (bumpform p)) SUBSET
  {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1} UNION
  functions_form (bumpform p) /\
  (forall M.
       interpretation (language {bumpform p}) M /\
       ~(Dom M = {}) /\
       (!(v :num->A). valuation M v ==> holds M v (bumpform p))
       ==> (exists M'.
                Dom M' = Dom M /\
                Pred M' = Pred M /\
                (forall g zs.
                     ~(Fun M' g zs = Fun M g zs)
                     ==> (exists l.
                              g =
                              NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                interpretation
                (language
                {Skopre (num_of_form (bumpform p) + 1) (bumpform p)})
                M' /\
                (!(v :num->A).
                 valuation M' v
                 ==> holds M' v
                     (Skopre (num_of_form (bumpform p) + 1) (bumpform p))))) /\
  (forall N.
       interpretation
       (language {Skopre (num_of_form (bumpform p) + 1) (bumpform p)})
       N /\
       ~(Dom N = {})
       ==> (!(v :num->A).
            valuation N v /\
            holds N v
            (Skopre (num_of_form (bumpform p) + 1) (bumpform p))
            ==> holds N v (bumpform p))) [sufficient] by MATCH_MP_TAC SKOPRE, sufficient2;
qed by REWRITE_TAC [SKOLEMIZE], sufficient;
|miz}));;

let FUNCTIONS_FORM_SKOLEMIZE = Miz3_inline.prove
 (`!p f m.
        f,m IN functions_form(SKOLEMIZE p)
        ==> (?k. (f = NUMPAIR 0 k) /\ k,m IN functions_form p) \/
            (?l. (f = NUMPAIR (num_of_form (bumpform p) + 1) l))`,
  ("@binding:Logic/skolem.ml:815:4:FUNCTIONS_FORM_SKOLEMIZE:0", {miz|!p f m.
    f,m IN functions_form (SKOLEMIZE p)
    ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
        (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [1]
proof
  !m f p.
      f,m IN functions_form (SKOLEMIZE p)
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
          (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [2]
  proof
    let m f be num;
    let p be form;
    f,m IN functions_form (SKOLEMIZE p)
    ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
    (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [3]
    proof
      assume f,m IN functions_form (SKOLEMIZE p) [4];
      (?k l m'.
           k = num_of_form (bumpform p) + 1 /\
           f = NUMPAIR k l /\
           m = m')
      ==> (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
      f,m IN {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1}
      ==> (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; NUMPAIR_INJ; PAIR_EQ]),4,5;
      f,m IN LIST_UNION (MAP functions_term (MAP bumpterm []))
      ==> (?k.
               f = NUMPAIR 0 k /\
               k,m IN LIST_UNION (MAP functions_term [])) [7]
        from REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY];
      !h t.
          (f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    k,m IN LIST_UNION (MAP functions_term t)))
          ==> f,m IN
              LIST_UNION (MAP functions_term (MAP bumpterm (CONS h t)))
          ==> (?k.
                   f = NUMPAIR 0 k /\
                   k,m IN LIST_UNION (MAP functions_term (CONS h t))) [8]
      proof
        let h be term;
        let t be (term)list;
        assume f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        k,m IN LIST_UNION (MAP functions_term t)) [9];
        f,m IN functions_term (bumpterm h)
        ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h) \/
            (?k.
                 f = NUMPAIR 0 k /\
                 k,m IN LIST_UNION (MAP functions_term t)) [10]
        proof
          assume f,m IN functions_term (bumpterm h) [11];
          !s l.
              m = LENGTH l
              ==> f = NUMPAIR 0 s
              ==> ALL
                  (\t.
                       f,m IN functions_term (bumpterm t)
                       ==> (?k.
                                f = NUMPAIR 0 k /\
                                k,m IN functions_term t))
                  l
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       (k = s /\ m = LENGTH l \/
                        k,m IN LIST_UNION (MAP functions_term l))) [12]
          proof
            let s be num;
            let l be (term)list;
            assume m = LENGTH l [13];
            assume f = NUMPAIR 0 s [14];
            assume ALL
                   (\t.
                        f,m IN functions_term (bumpterm t)
                        ==> (?k.
                                 f = NUMPAIR 0 k /\
                                 k,m IN functions_term t))
                   l [15];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),15,14,13;
          !s l.
              f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l))
              ==> ALL
                  (\t.
                       f,m IN functions_term (bumpterm t)
                       ==> (?k.
                                f = NUMPAIR 0 k /\
                                k,m IN functions_term t))
                  l
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       (k = s /\ m = LENGTH l \/
                        k,m IN LIST_UNION (MAP functions_term l))) [16]
          proof
            let s be num;
            let l be (term)list;
            assume f,m IN
                   LIST_UNION (MAP functions_term (MAP bumpterm l)) [17];
            assume ALL
                   (\t.
                        f,m IN functions_term (bumpterm t)
                        ==> (?k.
                                 f = NUMPAIR 0 k /\
                                 k,m IN functions_term t))
                   l [18];
            f,m IN LIST_UNION (MAP functions_term (MAP bumpterm [])) /\
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            []
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     k,m IN LIST_UNION (MAP functions_term [])) [19]
              from REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY];
            !h t.
                (f,m IN
                 LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
                 ALL
                 (\t.
                      f,m IN functions_term (bumpterm t)
                      ==> (?k.
                               f = NUMPAIR 0 k /\
                               k,m IN functions_term t))
                 t
                 ==> (?k.
                          f = NUMPAIR 0 k /\
                          k,m IN LIST_UNION (MAP functions_term t)))
                ==> f,m IN
                    LIST_UNION
                    (MAP functions_term (MAP bumpterm (CONS h t))) /\
                    ALL
                    (\t.
                         f,m IN functions_term (bumpterm t)
                         ==> (?k.
                                  f = NUMPAIR 0 k /\
                                  k,m IN functions_term t))
                    (CONS h t)
                ==> (?k.
                         f = NUMPAIR 0 k /\
                         k,m IN
                         LIST_UNION (MAP functions_term (CONS h t))) [20]
            proof
              let h be term;
              let t be (term)list;
              assume f,m IN
                     LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
                     ALL
                     (\t.
                          f,m IN functions_term (bumpterm t)
                          ==> (?k.
                                   f = NUMPAIR 0 k /\
                                   k,m IN functions_term t))
                     t
                     ==> (?k.
                              f = NUMPAIR 0 k /\
                              k,m IN LIST_UNION (MAP functions_term t)) [21];
              (f,m IN functions_term (bumpterm h) \/
               f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))) /\
              (f,m IN functions_term (bumpterm h)
               ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h)) /\
              ALL
              (\t.
                   f,m IN functions_term (bumpterm t)
                   ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
              t
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       (k,m IN functions_term h \/
                        k,m IN LIST_UNION (MAP functions_term t))) [22]
                by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),21;
              f,m IN
              functions_term (bumpterm h) UNION
              LIST_UNION (MAP functions_term (MAP bumpterm t)) /\
              ALL
              (\t.
                   f,m IN functions_term (bumpterm t)
                   ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
              (CONS h t)
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       k,m IN
                       functions_term h UNION
                       LIST_UNION (MAP functions_term t)) [23]
                by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNION; ALL]),21,22;
            qed
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),21,23;
            !l.
                f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l)) /\
                ALL
                (\t.
                     f,m IN functions_term (bumpterm t)
                     ==> (?k.
                              f = NUMPAIR 0 k /\
                              k,m IN functions_term t))
                l
                ==> (?k.
                         f = NUMPAIR 0 k /\
                         k,m IN LIST_UNION (MAP functions_term l)) [24]
              by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),19,20;
            f,m IN LIST_UNION (MAP functions_term (MAP bumpterm l)) /\
            ALL
            (\t.
                 f,m IN functions_term (bumpterm t)
                 ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
            l
            ==> (?k.
                     f = NUMPAIR 0 k /\
                     k,m IN LIST_UNION (MAP functions_term l)) [25]
              by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),24;
            ?k.
                f = NUMPAIR 0 k /\
                k,m IN LIST_UNION (MAP functions_term l) [26]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),18,17,25;
            (?k. f = NUMPAIR 0 k /\ k = s /\ m = LENGTH l) \/
            (?k.
                 f = NUMPAIR 0 k /\
                 k,m IN LIST_UNION (MAP functions_term l)) [27]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),18,17,26;
            ?k.
                f = NUMPAIR 0 k /\ k = s /\ m = LENGTH l \/
                f = NUMPAIR 0 k /\
                k,m IN LIST_UNION (MAP functions_term l) [28]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXISTS_OR_THM]),18,17,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c")]),18,17,28;
          !s l.
              ALL
              (\t.
                   f,m IN functions_term (bumpterm t)
                   ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
              l
              ==> f = NUMPAIR 0 s /\ m = LENGTH l \/
                  f,m IN
                  LIST_UNION (MAP functions_term (MAP bumpterm l))
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       (k = s /\ m = LENGTH l \/
                        k,m IN LIST_UNION (MAP functions_term l))) [29]
            by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),12,16;
          !s l.
              ALL
              (\t.
                   f,m IN functions_term (bumpterm t)
                   ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t))
              l
              ==> f,m IN
                  (NUMPAIR 0 s,LENGTH (MAP bumpterm l)) INSERT
                  LIST_UNION (MAP functions_term (MAP bumpterm l))
              ==> (?k.
                       f = NUMPAIR 0 k /\
                       k,m IN
                       (s,LENGTH l) INSERT
                       LIST_UNION (MAP functions_term l)) [30]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; PAIR_EQ; LENGTH_MAP]),29;
          (!v.
               f,m IN functions_term (bumpterm (V v))
               ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term (V v))) /\
          (!s l.
               ALL
               (\t.
                    f,m IN functions_term (bumpterm t)
                    ==> (?k.
                             f = NUMPAIR 0 k /\ k,m IN functions_term t))
               l
               ==> f,m IN functions_term (bumpterm (Fn s l))
               ==> (?k.
                        f = NUMPAIR 0 k /\
                        k,m IN functions_term (Fn s l))) [31]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bumpterm; functions_term; NOT_IN_EMPTY]),30;
          !t.
              f,m IN functions_term (bumpterm t)
              ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term t) [32]
            by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),31;
          f,m IN functions_term (bumpterm h)
          ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_term h) [33]
            by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "h:term"), (parse_term "t:term"))),32;
          ?k. f = NUMPAIR 0 k /\ k,m IN functions_term h [34]
            by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),11,33;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),11,34;
        f,m IN functions_term (bumpterm h)
        ==> (?k.
                 f = NUMPAIR 0 k /\ k,m IN functions_term h \/
                 f = NUMPAIR 0 k /\
                 k,m IN LIST_UNION (MAP functions_term t)) [35]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXISTS_OR_THM]),9,10;
        f,m IN functions_term (bumpterm h)
        ==> (?k.
                 f = NUMPAIR 0 k /\
                 (k,m IN functions_term h \/
                  k,m IN LIST_UNION (MAP functions_term t))) [36]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ (b \\/ c) <=> a /\\ b \\/ a /\\ c")]),9,35;
        f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
        ==> (?k.
                 f = NUMPAIR 0 k /\
                 (k,m IN functions_term h \/
                  k,m IN LIST_UNION (MAP functions_term t))) [37]
          by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),9;
        f,m IN functions_term (bumpterm h) \/
        f,m IN LIST_UNION (MAP functions_term (MAP bumpterm t))
        ==> (?k.
                 f = NUMPAIR 0 k /\
                 (k,m IN functions_term h \/
                  k,m IN LIST_UNION (MAP functions_term t))) [38]
          by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),9,36,37;
        f,m IN
        functions_term (bumpterm h) UNION
        LIST_UNION (MAP functions_term (MAP bumpterm t))
        ==> (?k.
                 f = NUMPAIR 0 k /\
                 k,m IN
                 functions_term h UNION
                 LIST_UNION (MAP functions_term t)) [39]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_UNION]),9,38;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),9,39;
      !a1.
          f,m IN LIST_UNION (MAP functions_term (MAP bumpterm a1))
          ==> (?k.
                   f = NUMPAIR 0 k /\
                   k,m IN LIST_UNION (MAP functions_term a1)) [40]
        by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),7,8;
      !a0 a1.
          (f,m IN functions_form (bumpform a0)
           ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
          (f,m IN functions_form (bumpform a1)
           ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
          ==> f,m IN functions_form (bumpform a0) \/
              f,m IN functions_form (bumpform a1)
          ==> (?k.
                   f = NUMPAIR 0 k /\
                   (k,m IN functions_form a0 \/
                    k,m IN functions_form a1)) [41] from MESON_TAC [];
      (!a1.
           f,m IN LIST_UNION (MAP functions_term (MAP bumpterm a1))
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    k,m IN LIST_UNION (MAP functions_term a1))) /\
      (!a0 a1.
           (f,m IN functions_form (bumpform a0)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
           (f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
           ==> f,m IN functions_form (bumpform a0) \/
               f,m IN functions_form (bumpform a1)
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    (k,m IN functions_form a0 \/
                     k,m IN functions_form a1))) [42]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),40,41;
      (f,m IN functions_form (bumpform False)
       ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form False)) /\
      (!a0 a1.
           f,m IN functions_form (bumpform (Atom a0 a1))
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    k,m IN functions_form (Atom a0 a1))) /\
      (!a0 a1.
           (f,m IN functions_form (bumpform a0)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a0)) /\
           (f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
           ==> f,m IN functions_form (bumpform (a0 --> a1))
           ==> (?k.
                    f = NUMPAIR 0 k /\
                    k,m IN functions_form (a0 --> a1))) /\
      (!a0 a1.
           (f,m IN functions_form (bumpform a1)
            ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form a1))
           ==> f,m IN functions_form (bumpform (!! a0 a1))
           ==> (?k.
                    f = NUMPAIR 0 k /\ k,m IN functions_form (!! a0 a1))) [43]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [functions_form; bumpform; IN_UNION; NOT_IN_EMPTY]),42;
      !p.
          f,m IN functions_form (bumpform p)
          ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) [44]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC form_INDUCTION),43;
      f,m IN functions_form (bumpform p)
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) [45]
        by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p:form"), (parse_term "p:form"))),44;
      (f,m IN
       {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1}
       ==> (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
      (f,m IN functions_form (bumpform p)
       ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p)) [46]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,6,45;
      f,m IN {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1} \/
      f,m IN functions_form (bumpform p)
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
          (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [47]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> a') /\\ (b ==> b') ==> a \\/ b ==> b' \\/ a'"))),4,46;
      (!x.
           x IN functions_form (SKOLEMIZE p)
           ==> x IN
               {NUMPAIR k l,m | k,l,m | k =
                                        num_of_form (bumpform p) + 1} \/
               x IN functions_form (bumpform p))
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
          (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [48]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun ith -> FIRST_ASSUM ((o) MP_TAC (MATCH_MP ith)))),4,47;
      functions_form (SKOLEMIZE p) SUBSET
      {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1} UNION
      functions_form (bumpform p)
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
          (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [49]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),4,48;
      universal (SKOLEMIZE p) /\
      FV (SKOLEMIZE p) = FV (bumpform p) /\
      predicates_form (SKOLEMIZE p) = predicates_form (bumpform p) /\
      functions_form (bumpform p) SUBSET functions_form (SKOLEMIZE p) /\
      functions_form (SKOLEMIZE p) SUBSET
      {NUMPAIR k l,m | k,l,m | k = num_of_form (bumpform p) + 1} UNION
      functions_form (bumpform p) /\
      (!M.
           interpretation (language {bumpform p}) M /\
           ~(Dom M = {}) /\
           (!(v :num->A). valuation M v ==> holds M v (bumpform p))
           ==> (?M'.
                    Dom M' = Dom M /\
                    Pred M' = Pred M /\
                    (!g zs.
                         ~(Fun M' g zs = Fun M g zs)
                         ==> (?l.
                                  g =
                                  NUMPAIR
                                  (num_of_form (bumpform p) + 1)
                                  l)) /\
                    interpretation (language {SKOLEMIZE p}) M' /\
                    (!(v :num->A).
                     valuation M' v ==> holds M' v (SKOLEMIZE p)))) /\
      (!N.
           interpretation (language {SKOLEMIZE p}) N /\ ~(Dom N = {})
           ==> (!(v :num->A).
                valuation N v /\ holds N v (SKOLEMIZE p)
                ==> holds N v (bumpform p)))
      ==> (?k. f = NUMPAIR 0 k /\ k,m IN functions_form p) \/
          (?l. f = NUMPAIR (num_of_form (bumpform p) + 1) l) [50]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 4)) CONJUNCTS)),4,49;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC_ALL SKOLEMIZE_WORKS)),4,50;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Construction of Skolem model for a formula.                               *)
(* ------------------------------------------------------------------------- *)

let SKOMOD1 = new_definition
  `SKOMOD1 p M =
     if (!v. valuation M v ==> holds M v p)
     then @M'. (Dom M' = Dom (bumpmod M)) /\
               (Pred M' = Pred (bumpmod M)) /\
               (!g zs.
                    ~(Fun M' g zs = Fun (bumpmod M) g zs)
                    ==> (?l. g =
                             NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
               interpretation (language {(SKOLEMIZE p)}) M' /\
               (!v:num->A. valuation M' v
                           ==> holds M' v (SKOLEMIZE p))
     else (Dom M,(\g zs. @a:A. a IN Dom(M)),Pred M)`;;

let SKOMOD1_WORKS = Miz3_inline.prove
 (`!M p.
      interpretation (language {p}) M /\
      ~(Dom M = EMPTY)
      ==> (Dom (SKOMOD1 p M) = Dom (bumpmod M)) /\
          (Pred (SKOMOD1 p M) = Pred (bumpmod M)) /\
          interpretation (language {(SKOLEMIZE p)}) (SKOMOD1 p M) /\
          ((!v:num->A. valuation M v ==> holds M v p)
           ==> (!g zs.
                    ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                    ==> (?l. g =
                             NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
               (!v:num->A. valuation (SKOMOD1 p M) v
                 ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)))`,
  ("@binding:Logic/skolem.ml:870:4:SKOMOD1_WORKS:0", {miz|(!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 !p.
     interpretation (language {p}) M /\ ~(Dom M = {})
     ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
         Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
         interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
         ((!v. valuation M v ==> holds M v p)
          ==> (!g zs.
                   ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                   ==> (?l.
                            g =
                            NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
              (!v.
                   valuation (SKOMOD1 p M) v
                   ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)))) [1]
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let p be form;
  ~(Dom M = {})
  ==> interpretation (language {p}) M
  ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
      Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
      interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
      ((!v. valuation M v ==> holds M v p)
       ==> (!g zs.
                ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           (!v.
                valuation (SKOMOD1 p M) v
                ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))) [2]
  proof
    assume ~(Dom M = {}) [3];
    assume interpretation (language {p}) M [4];
    (!v. valuation M v ==> holds M v p)
    ==> Dom
    (@M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
        ~(Fun M' g zs = Fun (bumpmod M) g zs)
        ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
    Dom (bumpmod M) /\
    Pred
    (@M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
        ~(Fun M' g zs = Fun (bumpmod M) g zs)
        ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
    Pred (bumpmod M) /\
    interpretation (language {SKOLEMIZE p})
    (@M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
        ~(Fun M' g zs = Fun (bumpmod M) g zs)
        ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) /\
    (T
    ==> (!g zs.
        ~(Fun
          (@M'.
               Dom M' = Dom (bumpmod M) /\
               Pred M' = Pred (bumpmod M) /\
               (!g zs.
                    ~(Fun M' g zs = Fun (bumpmod M) g zs)
                    ==> (?l.
                             g =
                             NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
               interpretation (language {SKOLEMIZE p}) M' /\
               (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
          g
          zs =
          Fun (bumpmod M) g zs)
        ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    (!v.
        valuation
        (@M'.
             Dom M' = Dom (bumpmod M) /\
             Pred M' = Pred (bumpmod M) /\
             (!g zs.
                  ~(Fun M' g zs = Fun (bumpmod M) g zs)
                  ==> (?l.
                           g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
             interpretation (language {SKOLEMIZE p}) M' /\
             (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
        v
        ==> holds
            (@M'.
                 Dom M' = Dom (bumpmod M) /\
                 Pred M' = Pred (bumpmod M) /\
                 (!g zs.
                      ~(Fun M' g zs = Fun (bumpmod M) g zs)
                      ==> (?l.
                               g =
                               NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                 interpretation (language {SKOLEMIZE p}) M' /\
                 (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
            v
            (SKOLEMIZE p))) [5]
    proof
      assume !v. valuation M v ==> holds M v p [6];
      interpretation (language {bumpform p}) (bumpmod M) [7]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC BUMPFORM_INTERPRETATION),4,3,6,4;
      ~(Dom (bumpmod M) = {}) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [Dom_DEF; bumpmod]),4,3,6;
      !v. (!x. v x IN Dom M) ==> holds M v p [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM valuation]),4,3,6;
      !v. valuation (bumpmod M) v ==> holds M v p [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF; bumpmod]),4,3,6,9;
      !v. valuation (bumpmod M) v ==> holds (bumpmod M) v (bumpform p) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM BUMPFORM]),4,3,6,10;
      interpretation (language {bumpform p}) (bumpmod M) /\
      ~(Dom (bumpmod M) = {}) /\
      (!v.
           valuation (bumpmod M) v ==> holds (bumpmod M) v (bumpform p)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,6,7,8,11;
      ?M'.
          Dom M' = Dom (bumpmod M) /\
          Pred M' = Pred (bumpmod M) /\
          (!g zs.
               ~(Fun M' g zs = Fun (bumpmod M) g zs)
               ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
          interpretation (language {SKOLEMIZE p}) M' /\
          (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (el 5 (CONJUNCTS (SPEC_ALL SKOLEMIZE_WORKS)))),4,3,6,12;
      Dom
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
      Dom (bumpmod M) /\
      Pred
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
      Pred (bumpmod M) /\
      (!g zs.
           ~(Fun
             (@M'.
                  Dom M' = Dom (bumpmod M) /\
                  Pred M' = Pred (bumpmod M) /\
                  (!g zs.
                       ~(Fun M' g zs = Fun (bumpmod M) g zs)
                       ==> (?l.
                                g =
                                NUMPAIR (num_of_form (bumpform p) + 1)
                                l)) /\
                  interpretation (language {SKOLEMIZE p}) M' /\
                  (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
             g
             zs =
             Fun (bumpmod M) g zs)
           ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
      interpretation (language {SKOLEMIZE p})
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) /\
      (!v.
           valuation
           (@M'.
                Dom M' = Dom (bumpmod M) /\
                Pred M' = Pred (bumpmod M) /\
                (!g zs.
                     ~(Fun M' g zs = Fun (bumpmod M) g zs)
                     ==> (?l.
                              g =
                              NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                interpretation (language {SKOLEMIZE p}) M' /\
                (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
           v
           ==> holds
               (@M'.
                    Dom M' = Dom (bumpmod M) /\
                    Pred M' = Pred (bumpmod M) /\
                    (!g zs.
                         ~(Fun M' g zs = Fun (bumpmod M) g zs)
                         ==> (?l.
                                  g =
                                  NUMPAIR
                                  (num_of_form (bumpform p) + 1)
                                  l)) /\
                    interpretation (language {SKOLEMIZE p}) M' /\
                    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
               v
               (SKOLEMIZE p)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SELECT_CONV),4,3,6,13;
      Dom
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
      Dom (bumpmod M) /\
      Pred
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) =
      Pred (bumpmod M) /\
      interpretation (language {SKOLEMIZE p})
      (@M'.
           Dom M' = Dom (bumpmod M) /\
           Pred M' = Pred (bumpmod M) /\
           (!g zs.
                ~(Fun M' g zs = Fun (bumpmod M) g zs)
                ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
           interpretation (language {SKOLEMIZE p}) M' /\
           (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))) /\
      (!g zs.
           ~(Fun
             (@M'.
                  Dom M' = Dom (bumpmod M) /\
                  Pred M' = Pred (bumpmod M) /\
                  (!g zs.
                       ~(Fun M' g zs = Fun (bumpmod M) g zs)
                       ==> (?l.
                                g =
                                NUMPAIR (num_of_form (bumpform p) + 1)
                                l)) /\
                  interpretation (language {SKOLEMIZE p}) M' /\
                  (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
             g
             zs =
             Fun (bumpmod M) g zs)
           ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
      (!v.
           valuation
           (@M'.
                Dom M' = Dom (bumpmod M) /\
                Pred M' = Pred (bumpmod M) /\
                (!g zs.
                     ~(Fun M' g zs = Fun (bumpmod M) g zs)
                     ==> (?l.
                              g =
                              NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                interpretation (language {SKOLEMIZE p}) M' /\
                (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
           v
           ==> holds
               (@M'.
                    Dom M' = Dom (bumpmod M) /\
                    Pred M' = Pred (bumpmod M) /\
                    (!g zs.
                         ~(Fun M' g zs = Fun (bumpmod M) g zs)
                         ==> (?l.
                                  g =
                                  NUMPAIR
                                  (num_of_form (bumpform p) + 1)
                                  l)) /\
                    interpretation (language {SKOLEMIZE p}) M' /\
                    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p)))
               v
               (SKOLEMIZE p)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [AC CONJ_ACI
     (parse_term
        "d /\\ p /\\ i /\\ g /\\ v <=>\n                                  d /\\ p /\\ g /\\ i /\\ v")]),4,3,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),4,3,6,15;
    ~(!v. valuation M v ==> holds M v p)
    ==> Dom (Dom M,(\g zs. @a. a IN Dom M),Pred M) = Dom (bumpmod M) /\
    Pred (Dom M,(\g zs. @a. a IN Dom M),Pred M) = Pred (bumpmod M) /\
    interpretation (language {SKOLEMIZE p})
    (Dom M,(\g zs. @a. a IN Dom M),Pred M) /\
    (F
    ==> (!g zs.
        ~(Fun (Dom M,(\g zs. @a. a IN Dom M),Pred M) g zs =
          Fun (bumpmod M) g zs)
        ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    (!v.
        valuation (Dom M,(\g zs. @a. a IN Dom M),Pred M) v
        ==> holds (Dom M,(\g zs. @a. a IN Dom M),Pred M) v
            (SKOLEMIZE p))) [16]
    proof
      assume ~(!v. valuation M v ==> holds M v p) [17];
      !f l.
          ALL (\x. x IN Dom M) l
          ==> f,LENGTH l IN functions_form (SKOLEMIZE p)
          ==> (@a. a IN Dom M) IN Dom M [18]
      proof
        let f be num;
        let l be (A)list;
        assume ALL (\x. x IN Dom M) l [19];
        assume f,LENGTH l IN functions_form (SKOLEMIZE p) [20];
        ?a. a IN Dom M [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),4,3,17,20,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),4,3,17,20,19,21;
      !f l.
          f,LENGTH l IN functions_form (SKOLEMIZE p) /\
          ALL (\x. x IN Dom M) l
          ==> (@a. a IN Dom M) IN Dom M [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,17,18;
      interpretation (language {SKOLEMIZE p})
      (Dom M,(\g zs. @a. a IN Dom M),Pred M) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [interpretation; Dom_DEF; LANGUAGE_1; Fun_DEF]),4,3,17,22;
      Dom (Dom M,(\g zs. @a. a IN Dom M),Pred M) = Dom (bumpmod M) /\
      Pred (Dom M,(\g zs. @a. a IN Dom M),Pred M) = Pred (bumpmod M) /\
      interpretation (language {SKOLEMIZE p})
      (Dom M,(\g zs. @a. a IN Dom M),Pred M) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Pred_DEF; Fun_DEF; bumpmod]),4,3,17,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),4,3,17,24;
    Dom
    (if !v. valuation M v ==> holds M v p
     then @M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
         ~(Fun M' g zs = Fun (bumpmod M) g zs)
         ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
     else Dom M,(\g zs. @a. a IN Dom M),Pred M) =
    Dom (bumpmod M) /\
    Pred
    (if !v. valuation M v ==> holds M v p
     then @M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
         ~(Fun M' g zs = Fun (bumpmod M) g zs)
         ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
     else Dom M,(\g zs. @a. a IN Dom M),Pred M) =
    Pred (bumpmod M) /\
    interpretation (language {SKOLEMIZE p})
    (if !v. valuation M v ==> holds M v p
     then @M'.
    Dom M' = Dom (bumpmod M) /\
    Pred M' = Pred (bumpmod M) /\
    (!g zs.
         ~(Fun M' g zs = Fun (bumpmod M) g zs)
         ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    interpretation (language {SKOLEMIZE p}) M' /\
    (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
     else Dom M,(\g zs. @a. a IN Dom M),Pred M) /\
    ((!v. valuation M v ==> holds M v p)
    ==> (!g zs.
    ~(Fun
      (if !v. valuation M v ==> holds M v p
       then @M'.
                Dom M' = Dom (bumpmod M) /\
                Pred M' = Pred (bumpmod M) /\
                (!g zs.
                     ~(Fun M' g zs = Fun (bumpmod M) g zs)
                     ==> (?l.
                              g =
                              NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                interpretation (language {SKOLEMIZE p}) M' /\
                (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
       else Dom M,(\g zs. @a. a IN Dom M),Pred M)
      g
      zs =
      Fun (bumpmod M) g zs)
    ==> (?l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
    (!v.
    valuation
    (if !v. valuation M v ==> holds M v p
     then @M'.
              Dom M' = Dom (bumpmod M) /\
              Pred M' = Pred (bumpmod M) /\
              (!g zs.
                   ~(Fun M' g zs = Fun (bumpmod M) g zs)
                   ==> (?l.
                            g =
                            NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
              interpretation (language {SKOLEMIZE p}) M' /\
              (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
     else Dom M,(\g zs. @a. a IN Dom M),Pred M)
    v
    ==> holds
        (if !v. valuation M v ==> holds M v p
         then @M'.
                  Dom M' = Dom (bumpmod M) /\
                  Pred M' = Pred (bumpmod M) /\
                  (!g zs.
                       ~(Fun M' g zs = Fun (bumpmod M) g zs)
                       ==> (?l.
                                g =
                                NUMPAIR (num_of_form (bumpform p) + 1)
                                l)) /\
                  interpretation (language {SKOLEMIZE p}) M' /\
                  (!v. valuation M' v ==> holds M' v (SKOLEMIZE p))
         else Dom M,(\g zs. @a. a IN Dom M),Pred M)
        v
        (SKOLEMIZE p))) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,16;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SKOMOD1]),4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let SKOMOD = new_definition
  `SKOMOD M =
     (Dom M,
      (\g zs. if NUMFST g = 0 then Fun M (NUMSND g) zs
              else Fun (SKOMOD1 (unbumpform(form_of_num (PRE(NUMFST g)))) M)
                       g zs),
      Pred M)`;;

let SKOMOD_INTERPRETATION = Miz3_inline.prove
 (`interpretation (language {p}) M /\
   ~(Dom M :A->bool = EMPTY)
   ==> interpretation (language {(SKOLEMIZE p)}) (SKOMOD M)`,
  ("@binding:Logic/skolem.ml:909:4:SKOMOD_INTERPRETATION:0", {miz|parameter p be form;
parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
interpretation (language {p}) M /\ ~(Dom M = {})
==> interpretation (language {SKOLEMIZE p}) (SKOMOD M)
proof
  now [sufficient]
    assume interpretation (language {p}) M [hyp];
    assume ~(Dom M = {}) [hyp2];
    thus interpretation (language {p}) M
    ==> interpretation (language {SKOLEMIZE p}) (SKOMOD M)
    proof
      (forall f l.
           f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M)
      ==> (forall f l.
               f,LENGTH l IN functions_form (SKOLEMIZE p) /\
               ALL (\x. x IN Dom M) l
               ==> (if NUMFST f = 0
                    then Fun M (NUMSND f) l
                    else Fun
                         (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f))))
                         M)
                         f
                         l) IN
                   Dom M) [sufficient3]
      proof
        assume forall f l.
            f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M [hyp3];
        let f be num;
        let l be (A)list;
        now [sufficient4]
          assume f,LENGTH l IN functions_form (SKOLEMIZE p) [hyp4];
          assume ALL (\x. x IN Dom M) l [hyp5];
          thus f,LENGTH l IN functions_form (SKOLEMIZE p) /\ ALL (\x. x IN Dom M) l
          ==> (if NUMFST f = 0
               then Fun M (NUMSND f) l
               else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f
                    l) IN
              Dom M
          proof
            now [first]
              let k be num;
              assume f = NUMPAIR 0 k [hyp6];
              assume k,LENGTH l IN functions_form p [hyp7];
              thus (if NUMFST f = 0
               then Fun M (NUMSND f) l
               else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f l) IN
              Dom M
              proof
                Fun M k l IN Dom M [sufficient7] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp6, hyp7;
              qed by ASM_REWRITE_TAC [NUMPAIR_DEST; ARITH_RULE `~(x + 1 = 0)`], hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp6, hyp7, sufficient7;
            end;
            now [second]
              let l' be num;
              assume f = NUMPAIR (num_of_form (bumpform p) + 1) l' [hyp8];
              thus (if NUMFST f = 0
               then Fun M (NUMSND f) l
               else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f l) IN
              Dom M
              proof
                now [sufficient13]
                  assume Dom (SKOMOD1 p M) = Dom (bumpmod M) [hyp9];
                  thus interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M)
                  ==> Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                      Dom M
                  proof
                    NUMPAIR (num_of_form (bumpform p) + 1) l',LENGTH l IN
                    functions_form (SKOLEMIZE p) /\
                    ALL (\x. x IN Dom M) l [sufficient16] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, hyp9;
                    (forall f l.
                         f,LENGTH l IN functions_form (SKOLEMIZE p) /\
                         ALL (\x. x IN Dom M) l
                         ==> Fun (SKOMOD1 p M) f l IN Dom M)
                    ==> Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                        Dom M [sufficient15] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, hyp9, sufficient16;
                    (forall f l.
                         f,LENGTH l IN functions_form (SKOLEMIZE p) /\
                         ALL (\x. x IN Dom (SKOMOD1 p M)) l
                         ==> Fun (SKOMOD1 p M) f l IN Dom (SKOMOD1 p M))
                    ==> Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                        Dom M [sufficient14] by ASM_REWRITE_TAC [bumpmod; Dom_DEF], hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, hyp9, sufficient15;
                  qed by REWRITE_TAC [LANGUAGE_1; interpretation], sufficient14;
                end;
                Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
                Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
                interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
                ((forall v. valuation M v ==> holds M v p)
                 ==> (forall g zs.
                          ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                          ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                     (forall v.
                          valuation (SKOMOD1 p M) v
                          ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)))
                ==> Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                    Dom M [sufficient12] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ((o) MP_TAC (el 1)) CONJUNCTS)), hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, sufficient13;
                (interpretation (language {p}) M /\ ~(Dom M = {})
                 ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
                     Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
                     interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
                     ((forall v. valuation M v ==> holds M v p)
                      ==> (forall g zs.
                               ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                               ==> (exists l.
                                        g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                          (forall v.
                               valuation (SKOMOD1 p M) v
                               ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))))
                ==> Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                    Dom M [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, sufficient12;
                Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l') l IN
                Dom M [sufficient10] by MP_TAC (SPEC_ALL SKOMOD1_WORKS), hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, sufficient11;
                Fun (SKOMOD1 p M) (NUMPAIR (SUC (num_of_form (bumpform p))) l') l IN
                Dom M [sufficient9] by REWRITE_TAC [ADD1], sufficient10;
                Fun
                (SKOMOD1
                 (unbumpform (form_of_num (PRE (num_of_form (bumpform p) + 1))))
                M)
                (NUMPAIR (num_of_form (bumpform p) + 1) l')
                l IN
                Dom M [sufficient8] by REWRITE_TAC [GSYM ADD1; PRE; FORM_OF_NUM; UNBUMPFORM], sufficient9;
              qed by ASM_REWRITE_TAC [NUMPAIR_DEST; ARITH_RULE `~(x + 1 = 0)`], hyp, hyp2, hyp3, hyp4, hyp5, hyp5, hyp8, sufficient8;
            end;
            (exists k. f = NUMPAIR 0 k /\ k,LENGTH l IN functions_form p) \/
            (exists l. f = NUMPAIR (num_of_form (bumpform p) + 1) l)
            ==> (if NUMFST f = 0
                 then Fun M (NUMSND f) l
                 else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f
                      l) IN
                Dom M [sufficient6] by STRIP_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp5, first, second;
            f,LENGTH l IN functions_form (SKOLEMIZE p)
            ==> (if NUMFST f = 0
                 then Fun M (NUMSND f) l
                 else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f
                      l) IN
                Dom M [sufficient5] by DISCH_THEN ((o) MP_TAC (MATCH_MP FUNCTIONS_FORM_SKOLEMIZE)), hyp, hyp2, hyp3, hyp4, hyp5, hyp5, sufficient6;
          qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
        end;
      qed by DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th)), hyp, hyp2, hyp3, sufficient4;
      (forall f l.
           f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M)
      ==> (forall f l.
               f,LENGTH l IN functions_form (SKOLEMIZE p) /\
               ALL (\x. x IN Dom (SKOMOD M)) l
               ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M)) [sufficient2] by REWRITE_TAC [Dom_DEF; SKOMOD; Fun_DEF], sufficient3;
    qed by REWRITE_TAC [LANGUAGE_1; interpretation], sufficient2;
  end;
qed by DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC (CONJUNCT1 th))), sufficient;
|miz}));;

let SKOMOD_WORKS = Miz3_inline.prove
 (`interpretation(language {p}) M /\
   ~(Dom M = EMPTY)
   ==> ((!v:num->A. valuation(M) v ==> holds M v p) <=>
        (!v:num->A. valuation(SKOMOD M) v
                    ==> holds (SKOMOD M) v (SKOLEMIZE p)))`,
  ("@binding:Logic/skolem.ml:932:4:SKOMOD_WORKS:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter p be form;
interpretation (language {p}) M /\ ~(Dom M = {})
==> ((forall v. valuation M v ==> holds M v p) <=>
     (forall v.
          valuation (SKOMOD M) v ==> holds (SKOMOD M) v (SKOLEMIZE p)))
proof
  assume interpretation (language {p}) M /\ ~(Dom M = {}) [hyp];
  interpretation (language {p}) M [part] by MESON_TAC, hyp;
  ~(Dom M = {}) [part2] by MESON_TAC, hyp;
  now [forward]
    assume forall v. valuation M v ==> holds M v p [hyp2];
    thus forall v.
        valuation M v
        ==> holds
            (Dom M,
             (\g zs.
                  if NUMFST g = 0
                  then Fun M (NUMSND g) zs
                  else Fun
                       (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g))))
                       M)
                       g
                       zs),
             Pred M)
            v
            (SKOLEMIZE p)
    proof
      let v be num->A;
      assume valuation M v [hyp3];
      holds (SKOMOD1 p M) v (SKOLEMIZE p) [first]
      proof
        valuation (SKOMOD1 p M) v [first2]
        proof
          now [sufficient5]
            assume Dom (SKOMOD1 p M) = Dom (bumpmod M) [hyp4];
            thus valuation (SKOMOD1 p M) v
            proof
              valuation M v ==> valuation (SKOMOD1 p M) v [sufficient6] by ASM_REWRITE_TAC [Dom_DEF; valuation; bumpmod], hyp4;
            qed by MATCH_MP_TAC, sufficient6, hyp3;
          end;
          Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
          Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
          interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
          (forall g zs.
               ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
               ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
          (forall v.
               valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))
          ==> valuation (SKOMOD1 p M) v [sufficient4] by DISCH_THEN ((o) ASSUME_TAC CONJUNCT1), part, part2, hyp2, hyp3, sufficient5;
          (interpretation (language {p}) M /\ ~(Dom M = {})
           ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
               Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
               interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
               ((forall v. valuation M v ==> holds M v p)
                ==> (forall g zs.
                         ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                         ==> (exists l.
                                  g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                    (forall v.
                         valuation (SKOMOD1 p M) v
                         ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))))
          ==> valuation (SKOMOD1 p M) v [sufficient3] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, sufficient4;
        qed by MP_TAC (SPEC_ALL SKOMOD1_WORKS), part, part2, hyp2, hyp3, sufficient3;
        valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p) [second]
        proof
          Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
          Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
          interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
          (forall g zs.
               ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
               ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
          (forall v.
               valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))
          ==> (forall v.
                   valuation (SKOMOD1 p M) v
                   ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)) [sufficient9]
          proof
            assume Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
            Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
            interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
            (forall g zs.
                 ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                 ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
            (forall v.
                 valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)) [hyp5];
          qed by ASM_REWRITE_TAC [], hyp5;
          (interpretation (language {p}) M /\ ~(Dom M = {})
           ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
               Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
               interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
               ((forall v. valuation M v ==> holds M v p)
                ==> (forall g zs.
                         ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                         ==> (exists l.
                                  g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                    (forall v.
                         valuation (SKOMOD1 p M) v
                         ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))))
          ==> (forall v.
                   valuation (SKOMOD1 p M) v
                   ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)) [sufficient8] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, sufficient9;
          forall v.
              valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p) [sufficient7] by MP_TAC (SPEC_ALL SKOMOD1_WORKS), part, part2, hyp2, hyp3, sufficient8;
        qed by SPEC_TAC (`v:num->A`, `v:num->A`), part, part2, hyp2, hyp3, sufficient7;
      qed by SUBGOAL_THEN `valuation (SKOMOD1 p M) (v:num->A)` MP_TAC, part, part2, hyp2, hyp3, first2, second;
      holds (SKOMOD1 p M) v (SKOLEMIZE p)
      ==> holds
          (Dom M,
           (\g zs.
                if NUMFST g = 0
                then Fun M (NUMSND g) zs
                else Fun
                     (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                     g
                     zs),
           Pred M)
          v
          (SKOLEMIZE p) [second2]
      proof
        Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
        Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
        interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
        (forall g zs.
             ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
             ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
        (forall v.
             valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))
        ==> Dom (SKOMOD1 p M) =
            Dom
            (Dom M,
             (\g zs.
                  if NUMFST g = 0
                  then Fun M (NUMSND g) zs
                  else Fun
                       (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                       g
                       zs),
             Pred M) /\
            (forall P zs.
                 Pred (SKOMOD1 p M) P zs <=>
                 Pred
                 (Dom M,
                  (\g zs.
                       if NUMFST g = 0
                       then Fun M (NUMSND g) zs
                       else Fun
                            (SKOMOD1
                             (unbumpform (form_of_num (PRE (NUMFST g))))
                            M)
                            g
                            zs),
                  Pred M)
                 P
                 zs) /\
            (forall f zs.
                 f,LENGTH zs IN functions_form (SKOLEMIZE p)
                 ==> Fun (SKOMOD1 p M) f zs =
                     Fun
                     (Dom M,
                      (\g zs.
                           if NUMFST g = 0
                           then Fun M (NUMSND g) zs
                           else Fun
                                (SKOMOD1
                                 (unbumpform (form_of_num (PRE (NUMFST g))))
                                M)
                                g
                                zs),
                      Pred M)
                     f
                     zs) [sufficient14]
        proof
          assume Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
          Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
          interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
          (forall g zs.
               ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
               ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
          (forall v.
               valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p)) [hyp6];
          Dom (SKOMOD1 p M) = Dom (bumpmod M) [part3] by MESON_TAC, hyp6;
          Pred (SKOMOD1 p M) = Pred (bumpmod M) [part4] by MESON_TAC, hyp6;
          interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) [part5] by MESON_TAC, hyp6;
          forall g zs.
              ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
              ==> (exists l. g = NUMPAIR (num_of_form (bumpform p) + 1) l) [part6] by MESON_TAC, hyp6;
          forall v.
              valuation (SKOMOD1 p M) v ==> holds (SKOMOD1 p M) v (SKOLEMIZE p) [part7] by MESON_TAC, hyp6;
          forall f zs.
              f,LENGTH zs IN functions_form (SKOLEMIZE p)
              ==> Fun (SKOMOD1 p M) f zs =
                  (if NUMFST f = 0
                   then Fun M (NUMSND f) zs
                   else Fun
                        (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M)
                        f
                        zs) [sufficient16]
          proof
            let f be num;
            let zs be (A)list;
            now [first3]
              let k be num;
              assume f = NUMPAIR 0 k [hyp7];
              assume k,LENGTH zs IN functions_form p [hyp8];
              thus Fun (SKOMOD1 p M) f zs =
              (if NUMFST f = 0
               then Fun M (NUMSND f) zs
               else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f zs)
              proof
                ~(Fun (SKOMOD1 p M) (NUMPAIR 0 k) zs =
                  Fun (bumpmod M) (NUMPAIR 0 k) zs)
                ==> (exists l. NUMPAIR 0 k = NUMPAIR (num_of_form (bumpform p) + 1) l) [fact] by SPECL [`NUMPAIR 0 k`; `zs:A list`], part6;
                (~(Fun (SKOMOD1 p M) (NUMPAIR 0 k) zs =
                   Fun (bumpmod M) (NUMPAIR 0 k) zs)
                 ==> (exists l. NUMPAIR 0 k = NUMPAIR (num_of_form (bumpform p) + 1) l))
                ==> Fun (SKOMOD1 p M) (NUMPAIR 0 k) zs = Fun M k zs [sufficient19] by REWRITE_TAC [bumpmod; Fun_DEF; NUMPAIR_DEST; NUMPAIR_INJ; ARITH_RULE `~(0 = x + 1)`];
                Fun (SKOMOD1 p M) (NUMPAIR 0 k) zs = Fun M k zs [sufficient18] by MATCH_MP_TAC, sufficient19, fact;
              qed by ASM_REWRITE_TAC [NUMPAIR_DEST], part, part2, hyp2, hyp3, part3, part4, part5, part6, part7, hyp7, hyp8, sufficient18;
            end;
            now [second3]
              let l be num;
              assume f = NUMPAIR (num_of_form (bumpform p) + 1) l [hyp9];
              thus Fun (SKOMOD1 p M) f zs =
              (if NUMFST f = 0
               then Fun M (NUMSND f) zs
               else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f zs)
              proof
                Fun (SKOMOD1 p M) (NUMPAIR (num_of_form (bumpform p) + 1) l) zs =
                (if num_of_form (bumpform p) + 1 = 0
                 then Fun M l zs
                 else Fun
                      (SKOMOD1
                       (unbumpform (form_of_num (PRE (num_of_form (bumpform p) + 1))))
                      M)
                      (NUMPAIR (num_of_form (bumpform p) + 1) l)
                      zs) [sufficient20] by REWRITE_TAC [ARITH_RULE `~(x + 1 = 0)`; GSYM ADD1; PRE; FORM_OF_NUM; UNBUMPFORM];
              qed by ASM_REWRITE_TAC [NUMPAIR_DEST], part, part2, hyp2, hyp3, part3, part4, part5, part6, part7, hyp9, sufficient20;
            end;
            (exists k. f = NUMPAIR 0 k /\ k,LENGTH zs IN functions_form p) \/
            (exists l. f = NUMPAIR (num_of_form (bumpform p) + 1) l)
            ==> Fun (SKOMOD1 p M) f zs =
                (if NUMFST f = 0
                 then Fun M (NUMSND f) zs
                 else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f
                      zs) [sufficient17] by STRIP_TAC, part, part2, hyp2, hyp3, part3, part4, part5, part6, part7, first3, second3;
          qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FUNCTIONS_FORM_SKOLEMIZE)), part, part2, hyp2, hyp3, part3, part4, part5, part6, part7, sufficient17;
          forall f zs.
              f,LENGTH zs IN functions_form (SKOLEMIZE p)
              ==> Fun (SKOMOD1 p M) f zs =
                  Fun
                  (Dom M,
                   (\g zs.
                        if NUMFST g = 0
                        then Fun M (NUMSND g) zs
                        else Fun
                             (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g))))
                             M)
                             g
                             zs),
                   Pred M)
                  f
                  zs [sufficient15] by REWRITE_TAC [Fun_DEF], sufficient16;
        qed by ASM_REWRITE_TAC [Dom_DEF; Pred_DEF; bumpmod], part, part2, hyp2, hyp3, part3, part4, part5, part6, part7, sufficient15;
        (interpretation (language {p}) M /\ ~(Dom M = {})
         ==> Dom (SKOMOD1 p M) = Dom (bumpmod M) /\
             Pred (SKOMOD1 p M) = Pred (bumpmod M) /\
             interpretation (language {SKOLEMIZE p}) (SKOMOD1 p M) /\
             ((forall v. valuation M v ==> holds M v p)
              ==> (forall g zs.
                       ~(Fun (SKOMOD1 p M) g zs = Fun (bumpmod M) g zs)
                       ==> (exists l.
                                g = NUMPAIR (num_of_form (bumpform p) + 1) l)) /\
                  (forall v.
                       valuation (SKOMOD1 p M) v
                       ==> holds (SKOMOD1 p M) v (SKOLEMIZE p))))
        ==> Dom (SKOMOD1 p M) =
            Dom
            (Dom M,
             (\g zs.
                  if NUMFST g = 0
                  then Fun M (NUMSND g) zs
                  else Fun
                       (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                       g
                       zs),
             Pred M) /\
            (forall P zs.
                 Pred (SKOMOD1 p M) P zs <=>
                 Pred
                 (Dom M,
                  (\g zs.
                       if NUMFST g = 0
                       then Fun M (NUMSND g) zs
                       else Fun
                            (SKOMOD1
                             (unbumpform (form_of_num (PRE (NUMFST g))))
                            M)
                            g
                            zs),
                  Pred M)
                 P
                 zs) /\
            (forall f zs.
                 f,LENGTH zs IN functions_form (SKOLEMIZE p)
                 ==> Fun (SKOMOD1 p M) f zs =
                     Fun
                     (Dom M,
                      (\g zs.
                           if NUMFST g = 0
                           then Fun M (NUMSND g) zs
                           else Fun
                                (SKOMOD1
                                 (unbumpform (form_of_num (PRE (NUMFST g))))
                                M)
                                g
                                zs),
                      Pred M)
                     f
                     zs) [sufficient13] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp3, sufficient14;
        Dom (SKOMOD1 p M) =
        Dom
        (Dom M,
         (\g zs.
              if NUMFST g = 0
              then Fun M (NUMSND g) zs
              else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                   g
                   zs),
         Pred M) /\
        (forall P zs.
             Pred (SKOMOD1 p M) P zs <=>
             Pred
             (Dom M,
              (\g zs.
                   if NUMFST g = 0
                   then Fun M (NUMSND g) zs
                   else Fun
                        (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                        g
                        zs),
              Pred M)
             P
             zs) /\
        (forall f zs.
             f,LENGTH zs IN functions_form (SKOLEMIZE p)
             ==> Fun (SKOMOD1 p M) f zs =
                 Fun
                 (Dom M,
                  (\g zs.
                       if NUMFST g = 0
                       then Fun M (NUMSND g) zs
                       else Fun
                            (SKOMOD1
                             (unbumpform (form_of_num (PRE (NUMFST g))))
                            M)
                            g
                            zs),
                  Pred M)
                 f
                 zs) [sufficient12] by MP_TAC (SPEC_ALL SKOMOD1_WORKS), part, part2, hyp2, hyp3, sufficient13;
        forall v.
            holds (SKOMOD1 p M) v (SKOLEMIZE p) <=>
            holds
            (Dom M,
             (\g zs.
                  if NUMFST g = 0
                  then Fun M (NUMSND g) zs
                  else Fun
                       (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                       g
                       zs),
             Pred M)
            v
            (SKOLEMIZE p) [sufficient11] by MATCH_MP_TAC HOLDS_FUNCTIONS, sufficient12;
        holds (SKOMOD1 p M) v (SKOLEMIZE p) <=>
        holds
        (Dom M,
         (\g zs.
              if NUMFST g = 0
              then Fun M (NUMSND g) zs
              else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g)))) M)
                   g
                   zs),
         Pred M)
        v
        (SKOLEMIZE p) [sufficient10] by SPEC_TAC (`v:num->A`, `v:num->A`), part, part2, hyp2, hyp3, sufficient11;
      qed by MATCH_MP_TAC EQ_IMP, sufficient10;
    qed by SUBGOAL_THEN `holds (SKOMOD1 p M) (v:num->A) (SKOLEMIZE p)`
      MP_TAC, part, part2, hyp2, hyp3, first, second2;
  end;
  now [backward]
    assume forall v.
        valuation M v
        ==> holds
            (Dom M,
             (\g zs.
                  if NUMFST g = 0
                  then Fun M (NUMSND g) zs
                  else Fun
                       (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST g))))
                       M)
                       g
                       zs),
             Pred M)
            v
            (SKOLEMIZE p) [hyp10];
    thus forall v. valuation M v ==> holds M v p
    proof
      forall v. valuation (bumpmod M) v ==> holds (bumpmod M) v (bumpform p) [first4]
      proof
        now [sufficient21]
          assume forall v. valuation M v ==> holds (SKOMOD M) v (SKOLEMIZE p) [hyp11];
          thus forall v. valuation (bumpmod M) v ==> holds (bumpmod M) v (bumpform p)
          proof
            let v be num->A;
            assume valuation (bumpmod M) v [hyp12];
            interpretation (language {SKOLEMIZE p}) (SKOMOD M) /\
            ~(Dom (SKOMOD M) = {}) [first5]
            proof
              thus interpretation (language {SKOLEMIZE p}) (SKOMOD M) by MATCH_MP_TAC SKOMOD_INTERPRETATION, hyp;
              thus ~(Dom (SKOMOD M) = {}) by ASM_REWRITE_TAC [SKOMOD; Dom_DEF], part2;
            end;
            (forall v.
                 valuation (SKOMOD M) v /\ holds (SKOMOD M) v (SKOLEMIZE p)
                 ==> holds (SKOMOD M) v (bumpform p))
            ==> holds (bumpmod M) v (bumpform p) [second4]
            proof
              assume forall v.
                  valuation (SKOMOD M) v /\ holds (SKOMOD M) v (SKOLEMIZE p)
                  ==> holds (SKOMOD M) v (bumpform p) [hyp13];
              holds (SKOMOD M) v (bumpform p) [first6]
              proof
                valuation (SKOMOD M) v /\ holds (SKOMOD M) v (SKOLEMIZE p) [sufficient24]
                proof
                  thus valuation (SKOMOD M) v
                  proof
                    valuation (bumpmod M) v ==> valuation M v [sufficient29] by REWRITE_TAC [bumpmod; Dom_DEF; valuation];
                    valuation M v [sufficient28] by MATCH_MP_TAC, sufficient29, hyp12;
                    forall x. v x IN Dom M [sufficient27] by ASM_REWRITE_TAC [GSYM valuation], part, part2, hyp11, hyp12, hyp13, sufficient28;
                  qed by REWRITE_TAC [SKOMOD; valuation; Dom_DEF], sufficient27;
                  thus holds (SKOMOD M) v (SKOLEMIZE p)
                  proof
                    valuation (bumpmod M) v ==> valuation M v [sufficient26] by REWRITE_TAC [bumpmod; Dom_DEF; valuation];
                    valuation M v [sufficient25] by MATCH_MP_TAC, sufficient26, hyp12;
                  qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, hyp11, hyp12, hyp13, sufficient25;
                end;
              qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, hyp11, hyp12, hyp13, sufficient24;
              holds (SKOMOD M) v (bumpform p) ==> holds (bumpmod M) v (bumpform p) [second5]
              proof
                forall f zs.
                    f,LENGTH zs IN functions_form (bumpform p)
                    ==> (if NUMFST f = 0
                         then Fun M (NUMSND f) zs
                         else Fun
                              (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M)
                              f
                              zs) =
                        Fun M (NUMSND f) zs [sufficient33]
                proof
                  let f be num;
                  let zs be (A)list;
                  now [sufficient35]
                    let k be num;
                    assume f = NUMPAIR 0 k [hyp14];
                    assume k,LENGTH zs IN functions_form p [hyp15];
                    thus (if NUMFST f = 0
                     then Fun M (NUMSND f) zs
                     else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f zs) =
                    Fun M (NUMSND f) zs by ASM_REWRITE_TAC [NUMPAIR_DEST], part, part2, hyp11, hyp12, hyp13, hyp14, hyp15;
                  end;
                  (exists k. f = NUMPAIR 0 k /\ k,LENGTH zs IN functions_form p)
                  ==> (if NUMFST f = 0
                       then Fun M (NUMSND f) zs
                       else Fun (SKOMOD1 (unbumpform (form_of_num (PRE (NUMFST f)))) M) f
                            zs) =
                      Fun M (NUMSND f) zs [sufficient34] by STRIP_TAC, part, part2, hyp11, hyp12, hyp13, sufficient35;
                qed by DISCH_THEN ((o) MP_TAC (MATCH_MP FUNCTIONS_FORM_BUMPFORM)), part, part2, hyp11, hyp12, hyp13, sufficient34;
                Dom (SKOMOD M) = Dom (bumpmod M) /\
                (forall P zs. Pred (SKOMOD M) P zs <=> Pred (bumpmod M) P zs) /\
                (forall f zs.
                     f,LENGTH zs IN functions_form (bumpform p)
                     ==> Fun (SKOMOD M) f zs = Fun (bumpmod M) f zs) [sufficient32] by REWRITE_TAC [SKOMOD; Dom_DEF; Fun_DEF; Pred_DEF; bumpmod], sufficient33;
                forall v.
                    holds (SKOMOD M) v (bumpform p) <=>
                    holds (bumpmod M) v (bumpform p) [sufficient31] by MATCH_MP_TAC HOLDS_FUNCTIONS, sufficient32;
                holds (SKOMOD M) v (bumpform p) <=> holds (bumpmod M) v (bumpform p) [sufficient30] by SPEC_TAC (`v:num->A`, `v:num->A`), part, part2, hyp11, hyp12, hyp13, sufficient31;
              qed by MATCH_MP_TAC EQ_IMP, sufficient30;
            qed by SUBGOAL_THEN `holds (SKOMOD M) (v:num->A) (bumpform p)` MP_TAC, part, part2, hyp11, hyp12, hyp13, first6, second5;
            (interpretation (language {SKOLEMIZE p}) (SKOMOD M) /\
             ~(Dom (SKOMOD M) = {})
             ==> (forall v.
                      valuation (SKOMOD M) v /\ holds (SKOMOD M) v (SKOLEMIZE p)
                      ==> holds (SKOMOD M) v (bumpform p)))
            ==> holds (bumpmod M) v (bumpform p) [sufficient23] by W
              ((o) ((o) (C SUBGOAL_THEN (fun th -> REWRITE_TAC [th])) (funpow 2 lhand))
                 snd), part, part2, hyp11, hyp12, first5, second4;
            (!(N :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language {SKOLEMIZE p}) N /\ ~(Dom N = {})
             ==> (forall v.
                      valuation N v /\ holds N v (SKOLEMIZE p)
                      ==> holds N v (bumpform p)))
            ==> holds (bumpmod M) v (bumpform p) [sufficient22] by DISCH_THEN
              ((o) MP_TAC
                 (SPEC
                    `SKOMOD (M:(A->bool)#(num->A list->A)#(num->A list->bool))`)), part, part2, hyp11, hyp12, sufficient23;
          qed by MP_TAC
            (INST [(`@x:A. T`, `ty:A`)]
               (last (CONJUNCTS (SPEC_ALL SKOLEMIZE_WORKS)))), part, part2, hyp11, hyp12, sufficient22;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM SKOMOD]), part, part2, hyp10, sufficient21;
      (forall v.
           valuation (bumpmod M) v ==> holds (bumpmod M) v (bumpform p))
      ==> (forall v. valuation M v ==> holds M v p) [second6] by REWRITE_TAC [GSYM BUMPFORM; valuation; Dom_DEF; bumpmod];
    qed by SUBGOAL_THEN
      `!v. valuation (bumpmod M) (v:num->A)
              ==> holds (bumpmod M) v (bumpform p)`
      MP_TAC, part, part2, hyp10, first4, second6;
  end;
  (forall v. valuation M v ==> holds M v p) <=>
  (forall v.
       valuation M v
       ==> holds
           (Dom M,
            (\g zs.
                 if NUMFST g = 0
                 then Fun M (NUMSND g) zs
                 else Fun
                      (SKOMOD1
                       (unbumpform (form_of_num (PRE (NUMFST g))))
                      M)
                      g
                      zs),
            Pred M)
           v
           (SKOLEMIZE p)) [sufficient2] by EQ_TAC, forward, backward;
  (forall v. (forall x. v x IN Dom M) ==> holds M v p) <=>
  (forall v.
       (forall x. v x IN Dom M)
       ==> holds
           (Dom M,
            (\g zs.
                 if NUMFST g = 0
                 then Fun M (NUMSND g) zs
                 else Fun
                      (SKOMOD1
                       (unbumpform (form_of_num (PRE (NUMFST g))))
                      M)
                      g
                      zs),
            Pred M)
           v
           (SKOLEMIZE p)) [sufficient] by REWRITE_TAC [GSYM valuation], sufficient2;
qed by REWRITE_TAC [SKOMOD; valuation; Dom_DEF], sufficient;
|miz}));;

let SKOLEMIZE_SATISFIABLE = Miz3_inline.prove
 (`(?M. ~(Dom M :A->bool = EMPTY) /\
        interpretation (language s) M /\
        M satisfies s) <=>
   (?M. ~(Dom M :A->bool = EMPTY) /\
        interpretation (language {SKOLEMIZE p | p IN s}) M /\
        M satisfies {SKOLEMIZE p | p IN s})`,
  ("@binding:Logic/skolem.ml:999:4:SKOLEMIZE_SATISFIABLE:0", {miz|parameter s be form->bool;
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 ~(Dom M = {}) /\ interpretation (language s) M /\ M satisfies s) =
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 ~(Dom M = {}) /\
 interpretation (language {SKOLEMIZE p | p IN s}) M /\
 M satisfies {SKOLEMIZE p | p IN s}) [1]
proof
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   (!v p. valuation M v /\ p IN s ==> holds M v p)
   ==> interpretation (language s) M
   ==> ~(Dom M = {})
   ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~(Dom M = {}) /\
        interpretation (language {SKOLEMIZE p | p IN s}) M /\
        (!v p.
             valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
             ==> holds M v p))) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume !v p. valuation M v /\ p IN s ==> holds M v p [3];
    assume interpretation (language s) M [4];
    assume ~(Dom M = {}) [5];
    ~(Dom (SKOMOD M) = {}) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [Dom_DEF; SKOMOD]),5,4,3;
    !t f' p f l.
    ALL (\x. x IN Dom (SKOMOD M)) l
    ==> f,LENGTH l IN t
    ==> t = functions_form f'
    ==> f' = SKOLEMIZE p
    ==> p IN s
    ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [7]
    proof
      let t be num#num->bool;
      let f' p be form;
      let f be num;
      let l be (A)list;
      assume ALL (\x. x IN Dom (SKOMOD M)) l [8];
      assume f,LENGTH l IN t [9];
      assume t = functions_form f' [10];
      assume f' = SKOLEMIZE p [11];
      assume p IN s [12];
      !f'' l'.
          ALL (\x. x IN Dom M) l'
          ==> f'',LENGTH l' IN functions {p}
          ==> (!f l.
                   f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
                   ==> Fun M f l IN Dom M)
          ==> Fun M f'' l' IN Dom M [13]
      proof
        let f'' be num;
        let l' be (A)list;
        assume ALL (\x. x IN Dom M) l' [14];
        assume f'',LENGTH l' IN functions {p} [15];
        assume !f l.
                   f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
                   ==> Fun M f l IN Dom M [16];
        p IN s
        ==> (!x.
                 (?t. (?f. f = p /\ t = functions_form f) /\ x IN t)
                 ==> (?t.
                          (?f. f IN s /\ t = functions_form f) /\
                          x IN t)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,3,11,10,9,8,16,15,14;
        p IN s
        ==> UNIONS {functions_form f | f IN {p}} SUBSET
            UNIONS {functions_form f | f IN s} [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),5,3,11,10,9,8,16,15,14,17;
        p IN s ==> functions {p} SUBSET functions s [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions]),5,3,11,10,9,8,16,15,14,18;
        functions {p} SUBSET functions s [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN s")),5,3,12,11,10,9,8,16,15,14,19;
        f'',LENGTH l' IN functions s [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "functions {p} SUBSET functions s")
  ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,3,12,11,10,9,8,16,15,14,20,15;
        f'',LENGTH l' IN functions s /\ ALL (\x. x IN Dom M) l' [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,12,11,10,9,8,16,15,14,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,3,12,11,10,9,8,16,15,14,22;
      (!f l.
           f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M)
      ==> (!f l.
               f,LENGTH l IN functions {p} /\ ALL (\x. x IN Dom M) l
               ==> Fun M f l IN Dom M) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,3,12,11,10,9,8,13;
      interpretation (language s) M ==> interpretation (language {p}) M [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language]),5,3,12,11,10,9,8,23;
      interpretation (language {p}) M [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n         (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),5,4,3,12,11,10,9,8,24;
      interpretation (language {p}) M /\ ~(Dom M = {}) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,12,11,10,9,8,25;
      ?t.
          (?f. f = SKOLEMIZE p /\ t = functions_form f) /\
          f,LENGTH l IN t [27]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,12,11,10,9,8;
      f,LENGTH l IN UNIONS {functions_form f | f = SKOLEMIZE p} [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM]),5,4,3,12,11,10,9,8,27;
      f,LENGTH l IN functions {SKOLEMIZE p} /\
      ALL (\x. x IN Dom (SKOMOD M)) l [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; functions]),5,4,3,12,11,10,9,8,28;
      (!f l.
           f,LENGTH l IN functions {SKOLEMIZE p} /\
           ALL (\x. x IN Dom (SKOMOD M)) l
           ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M))
      ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,3,12,11,10,9,8,29;
      interpretation (language {SKOLEMIZE p}) (SKOMOD M)
      ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language]),5,4,3,12,11,10,9,8,30;
      (interpretation (language {p}) M /\ ~(Dom M = {})
       ==> interpretation (language {SKOLEMIZE p}) (SKOMOD M))
      ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),5,4,3,12,11,10,9,8,26,31;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC_ALL SKOMOD_INTERPRETATION)),5,4,3,12,11,10,9,8,32;
    !f l.
    (?t.
    (?f. (?p. p IN s /\ f = SKOLEMIZE p) /\ t = functions_form f) /\
    f,LENGTH l IN t) /\
    ALL (\x. x IN Dom (SKOMOD M)) l
    ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,7;
    !f l.
    f,LENGTH l IN UNIONS {functions_form f | f IN {SKOLEMIZE p | p IN s}} /\
    ALL (\x. x IN Dom (SKOMOD M)) l
    ==> Fun (SKOMOD M) f l IN Dom (SKOMOD M) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM]),5,4,3,33;
    interpretation (language {SKOLEMIZE p | p IN s}) (SKOMOD M) [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [interpretation; language; functions]),5,4,3,34;
    !p' p v.
    p = SKOLEMIZE p'
    ==> p' IN s
    ==> valuation (SKOMOD M) v
    ==> holds (SKOMOD M) v p [36]
    proof
      let p' p be form;
      let v be num->A;
      assume p = SKOLEMIZE p' [37];
      assume p' IN s [38];
      assume valuation (SKOMOD M) v [39];
      p' IN s
      ==> (!x.
               (?t. (?f. f = p' /\ t = functions_form f) /\ x IN t)
               ==> (?t. (?f. f IN s /\ t = functions_form f) /\ x IN t)) [40]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,3,39,37;
      !x.
          (?t. (?f. f = p' /\ t = functions_form f) /\ x IN t)
          ==> (?t. (?f. f IN s /\ t = functions_form f) /\ x IN t) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p':form IN s")),5,3,39,38,37,40;
      !x.
          (?t. (?f. f IN {p'} /\ t = functions_form f) /\ x IN t)
          ==> (?t. (?f. f IN s /\ t = functions_form f) /\ x IN t) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]),5,3,39,38,37,41;
      functions {p'} SUBSET functions s [43]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; SUBSET; IN_UNIONS; IN_ELIM_THM]),5,3,39,38,37,42;
      interpretation (functions s,predicates s) M
      ==> interpretation (functions {p'},predicates {p'}) M [44]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),5,3,39,38,37,43;
      interpretation (language s) M
      ==> interpretation (language {p'}) M [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),5,3,39,38,37,44;
      interpretation (language {p'}) M [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n       (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),5,4,3,39,38,37,45;
      interpretation (language {p'}) M /\ ~(Dom M = {}) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,39,38,37,46;
      (!v. valuation M v ==> holds M v p') =
      (!v.
           valuation (SKOMOD M) v ==> holds (SKOMOD M) v (SKOLEMIZE p'))
      ==> holds (SKOMOD M) v (SKOLEMIZE p') [48]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,39,38,37;
      holds (SKOMOD M) v (SKOLEMIZE p') [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language {p'}) M /\\\n                    ~(Dom M :A->bool = EMPTY)")
  ((o) MP_TAC (MATCH_MP SKOMOD_WORKS))),5,4,3,39,38,37,47,48;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,39,38,37,49;
    !v p.
    valuation (SKOMOD M) v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
    ==> holds (SKOMOD M) v p [50]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,36;
    ~(Dom (SKOMOD M) = {}) /\
    interpretation (language {SKOLEMIZE p | p IN s}) (SKOMOD M) /\
    (!v p.
    valuation (SKOMOD M) v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
    ==> holds (SKOMOD M) v p) [51]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,6,35,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "SKOMOD (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),5,4,3,51;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language s) M /\
   (!v p. valuation M v /\ p IN s ==> holds M v p))
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       ~(Dom M = {}) /\
       interpretation (language {SKOLEMIZE p | p IN s}) M /\
       (!v p.
            valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
            ==> holds M v p)) [52]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   (!v p.
        valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
        ==> holds M v p)
   ==> interpretation (language {SKOLEMIZE p | p IN s}) M
   ==> ~(Dom M = {})
   ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        ~(Dom M = {}) /\
        interpretation (language s) M /\
        (!v p. valuation M v /\ p IN s ==> holds M v p))) [53]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume !v p.
               valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
               ==> holds M v p [54];
    assume interpretation (language {SKOLEMIZE p | p IN s}) M [55];
    assume ~(Dom M = {}) [56];
    ~(Dom (unbumpmod M) = {}) [57]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [unbumpmod; Dom_DEF]),56,55,54;
    (!p x.
    x IN functions_form (bumpform p) ==> x IN functions_form (SKOLEMIZE p))
    ==> (!x.
    (?t.
        (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
        x IN t)
    ==> (?t.
            (?f.
                 (?p. p IN s /\ f = SKOLEMIZE p) /\
                 t = functions_form f) /\
            x IN t)) [58]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),56,54;
    (!p. functions_form (bumpform p) SUBSET functions_form (SKOLEMIZE p))
    ==> (!x.
    (?t.
        (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
        x IN t)
    ==> (?t.
            (?f.
                 (?p. p IN s /\ f = SKOLEMIZE p) /\
                 t = functions_form f) /\
            x IN t)) [59]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET]),56,54,58;
    !x.
    (?t.
    (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
    x IN t)
    ==> (?t.
       (?f. (?p. p IN s /\ f = SKOLEMIZE p) /\ t = functions_form f) /\
       x IN t) [60] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (GEN (parse_term "p:form")
     (el 3
        (CONJUNCTS
           (SPEC (parse_term "p:form")
              (INST [((parse_term "@x:A. T"), (parse_term "ty:A"))]
                 SKOLEMIZE_WORKS)))))),56,54,59;
    functions {bumpform p | p IN s} SUBSET functions {SKOLEMIZE p | p IN s} [61]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [functions; SUBSET; IN_ELIM_THM; IN_UNIONS]),56,54,60;
    interpretation (language {bumpform p | p IN s}) M [62] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (then_ (UNDISCH_TAC (concl th)) (REWRITE_TAC [language]))
       (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE))),56,55,54,61;
    !P.
    (!a1.
    (!f l.
        f,LENGTH l IN LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
        ALL P l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
            f,LENGTH l IN LIST_UNION (MAP functions_term a1) /\ ALL P l
            ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
         f,LENGTH l IN functions_form (bumpform a0) /\ ALL P l
         ==> Fun M f l IN Dom M)
    ==> (!f l.
             f,LENGTH l IN functions_form a0 /\ ALL P l
             ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    ((!f l.
         f,LENGTH l IN functions_form (bumpform a1) /\ ALL P l
         ==> Fun M f l IN Dom M)
    ==> (!f l.
             f,LENGTH l IN functions_form a1 /\ ALL P l
             ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
            (f,LENGTH l IN functions_form (bumpform a0) \/
             f,LENGTH l IN functions_form (bumpform a1)) /\
            ALL P l
            ==> Fun M f l IN Dom M)
    ==> (!f l.
            (f,LENGTH l IN functions_form a0 \/
             f,LENGTH l IN functions_form a1) /\
            ALL P l
            ==> Fun M (NUMPAIR 0 f) l IN Dom M)) [63]
    proof
      let P be A->bool;
      !a1 f l.
          ALL P l
          ==> f,LENGTH l IN LIST_UNION (MAP functions_term a1)
          ==> (!f l.
                   f,LENGTH l IN
                   LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
                   ALL P l
                   ==> Fun M f l IN Dom M)
          ==> Fun M (NUMPAIR 0 f) l IN Dom M [64]
      proof
        let a1 be (term)list;
        let f be num;
        let l be (A)list;
        assume ALL P l [65];
        assume f,LENGTH l IN LIST_UNION (MAP functions_term a1) [66];
        assume !f l.
                   f,LENGTH l IN
                   LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
                   ALL P l
                   ==> Fun M f l IN Dom M [67];
        !k.
            f,k IN LIST_UNION (MAP functions_term [])
            ==> NUMPAIR 0 f,k IN
                LIST_UNION (MAP functions_term (MAP bumpterm [])) [68]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),56,55,54,67,65;
        !h t.
            (!k.
                 f,k IN LIST_UNION (MAP functions_term t)
                 ==> NUMPAIR 0 f,k IN
                     LIST_UNION (MAP functions_term (MAP bumpterm t)))
            ==> (!k.
                     f,k IN LIST_UNION (MAP functions_term (CONS h t))
                     ==> NUMPAIR 0 f,k IN
                         LIST_UNION
                         (MAP functions_term (MAP bumpterm (CONS h t)))) [69]
        proof
          let h be term;
          let t be (term)list;
          assume !k.
                     f,k IN LIST_UNION (MAP functions_term t)
                     ==> NUMPAIR 0 f,k IN
                         LIST_UNION
                         (MAP functions_term (MAP bumpterm t)) [70];
          !k.
              f,k IN functions_term h
              ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                  NUMPAIR 0 f,k IN
                  LIST_UNION (MAP functions_term (MAP bumpterm t)) [71]
          proof
            let k be num;
            assume f,k IN functions_term h [72];
            !s l.
                k = LENGTH l
                ==> f = s
                ==> ALL
                    (\t.
                         f,k IN functions_term t
                         ==> NUMPAIR 0 f,k IN
                             functions_term (bumpterm t))
                    l
                ==> f = s /\ k = LENGTH l \/
                    NUMPAIR 0 f,k IN
                    LIST_UNION (MAP functions_term (MAP bumpterm l)) [73]
            proof
              let s be num;
              let l be (term)list;
              assume k = LENGTH (l :(term)list) [74];
              assume f = (s :num) [75];
              assume ALL
                     (\t.
                          f,k IN functions_term t
                          ==> NUMPAIR 0 f,k IN
                              functions_term (bumpterm t))
                     (l :(term)list) [76];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),76,75,74;
            !s l.
                f,k IN LIST_UNION (MAP functions_term l)
                ==> ALL
                    (\t.
                         f,k IN functions_term t
                         ==> NUMPAIR 0 f,k IN
                             functions_term (bumpterm t))
                    l
                ==> f = s /\ k = LENGTH l \/
                    NUMPAIR 0 f,k IN
                    LIST_UNION (MAP functions_term (MAP bumpterm l)) [77]
            proof
              let s be num;
              let l be (term)list;
              assume f,k IN
                     LIST_UNION (MAP functions_term (l :(term)list)) [78];
              assume ALL
                     (\t.
                          f,k IN functions_term t
                          ==> NUMPAIR 0 f,k IN
                              functions_term (bumpterm t))
                     (l :(term)list) [79];
              f,k IN LIST_UNION (MAP functions_term []) /\
              ALL
              (\t.
                   f,k IN functions_term t
                   ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
              []
              ==> NUMPAIR 0 f,k IN
                  LIST_UNION (MAP functions_term (MAP bumpterm [])) [80]
                from REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY];
              !h t.
                  (f,k IN LIST_UNION (MAP functions_term t) /\
                   ALL
                   (\t.
                        f,k IN functions_term t
                        ==> NUMPAIR 0 f,k IN
                            functions_term (bumpterm t))
                   t
                   ==> NUMPAIR 0 f,k IN
                       LIST_UNION (MAP functions_term (MAP bumpterm t)))
                  ==> f,k IN LIST_UNION (MAP functions_term (CONS h t)) /\
                      ALL
                      (\t.
                           f,k IN functions_term t
                           ==> NUMPAIR 0 f,k IN
                               functions_term (bumpterm t))
                      (CONS h t)
                  ==> NUMPAIR 0 f,k IN
                      LIST_UNION
                      (MAP functions_term (MAP bumpterm (CONS h t))) [81]
              proof
                let h be term;
                let t be (term)list;
                assume f,k IN LIST_UNION (MAP functions_term t) /\
                       ALL
                       (\t.
                            f,k IN functions_term t
                            ==> NUMPAIR 0 f,k IN
                                functions_term (bumpterm t))
                       t
                       ==> NUMPAIR 0 f,k IN
                           LIST_UNION
                           (MAP functions_term (MAP bumpterm t)) [82];
                !P.
                    (f,k IN LIST_UNION (MAP functions_term t) /\
                     ALL P t
                     ==> NUMPAIR 0 f,k IN
                         LIST_UNION
                         (MAP functions_term (MAP bumpterm t)))
                    ==> (f,k IN functions_term h \/
                         f,k IN LIST_UNION (MAP functions_term t)) /\
                        (f,k IN functions_term h
                         ==> NUMPAIR 0 f,k IN
                             functions_term (bumpterm h)) /\
                        ALL P t
                    ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                        NUMPAIR 0 f,k IN
                        LIST_UNION
                        (MAP functions_term (MAP bumpterm t)) [83]
                  from MESON_TAC [];
                (f,k IN LIST_UNION (MAP functions_term t) /\
                 ALL
                 (\t.
                      f,k IN functions_term t
                      ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                 t
                 ==> NUMPAIR 0 f,k IN
                     LIST_UNION (MAP functions_term (MAP bumpterm t)))
                ==> (f,k IN functions_term h \/
                     f,k IN LIST_UNION (MAP functions_term t)) /\
                    (f,k IN functions_term h
                     ==> NUMPAIR 0 f,k IN functions_term (bumpterm h)) /\
                    ALL
                    (\t.
                         f,k IN functions_term t
                         ==> NUMPAIR 0 f,k IN
                             functions_term (bumpterm t))
                    t
                ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                    NUMPAIR 0 f,k IN
                    LIST_UNION (MAP functions_term (MAP bumpterm t)) [84] by MIZ3_HOL_BRANCHES [] 1 (W
  ((o)
     ((o) (fun t -> SPEC_TAC (t, (parse_term "P:term->bool")))
        (find_term is_abs)) snd)),83;
                (f,k IN functions_term h \/
                 f,k IN LIST_UNION (MAP functions_term t)) /\
                (f,k IN functions_term h
                 ==> NUMPAIR 0 f,k IN functions_term (bumpterm h)) /\
                ALL
                (\t.
                     f,k IN functions_term t
                     ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                t
                ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                    NUMPAIR 0 f,k IN
                    LIST_UNION (MAP functions_term (MAP bumpterm t)) [85]
                  by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),82,84;
                f,k IN
                functions_term h UNION
                LIST_UNION (MAP functions_term t) /\
                ALL
                (\t.
                     f,k IN functions_term t
                     ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                (CONS h t)
                ==> NUMPAIR 0 f,k IN
                    functions_term (bumpterm h) UNION
                    LIST_UNION (MAP functions_term (MAP bumpterm t)) [86]
                  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL; IN_UNION]),82,85;
              qed
                by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),82,86;
              !l.
                  f,k IN LIST_UNION (MAP functions_term l) /\
                  ALL
                  (\t.
                       f,k IN functions_term t
                       ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                  l
                  ==> NUMPAIR 0 f,k IN
                      LIST_UNION (MAP functions_term (MAP bumpterm l)) [87]
                by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),80,81;
              f,k IN LIST_UNION (MAP functions_term (l :(term)list)) /\
              ALL
              (\t.
                   f,k IN functions_term t
                   ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
              (l :(term)list)
              ==> NUMPAIR 0 f,k IN
                  LIST_UNION
                  (MAP functions_term (MAP bumpterm (l :(term)list))) [88]
                by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "l:term list"), (parse_term "l:term list"))),87;
              NUMPAIR 0 f,k IN
              LIST_UNION
              (MAP functions_term (MAP bumpterm (l :(term)list))) [89]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),79,78,88;
            qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),79,78,89;
            !s l.
                ALL
                (\t.
                     f,k IN functions_term t
                     ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                l
                ==> f = s /\ k = LENGTH l \/
                    f,k IN LIST_UNION (MAP functions_term l)
                ==> f = s /\ k = LENGTH l \/
                    NUMPAIR 0 f,k IN
                    LIST_UNION (MAP functions_term (MAP bumpterm l)) [90]
              by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),73,77;
            !s l.
                ALL
                (\t.
                     f,k IN functions_term t
                     ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                l
                ==> f,k IN
                    (s,LENGTH l) INSERT
                    LIST_UNION (MAP functions_term l)
                ==> NUMPAIR 0 f,k IN
                    (NUMPAIR 0 s,LENGTH (MAP bumpterm l)) INSERT
                    LIST_UNION (MAP functions_term (MAP bumpterm l)) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NUMPAIR_INJ; PAIR_EQ; LENGTH_MAP]),56,55,54,67,65,70,90;
            (!v.
                 f,k IN functions_term (V v)
                 ==> NUMPAIR 0 f,k IN functions_term (bumpterm (V v))) /\
            (!s l.
                 ALL
                 (\t.
                      f,k IN functions_term t
                      ==> NUMPAIR 0 f,k IN functions_term (bumpterm t))
                 l
                 ==> f,k IN functions_term (Fn s l)
                 ==> NUMPAIR 0 f,k IN
                     functions_term (bumpterm (Fn s l))) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [bumpterm; functions_term; NOT_IN_EMPTY]),56,55,54,67,65,70,91;
            !t.
                f,k IN functions_term t
                ==> NUMPAIR 0 f,k IN functions_term (bumpterm t) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),56,55,54,67,65,70,92;
            f,k IN functions_term h
            ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "h:term"), (parse_term "t:term"))),56,55,54,67,65,70,93;
            NUMPAIR 0 f,k IN functions_term (bumpterm h) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "f,k IN functions_term h")),56,55,54,67,65,70,72,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),56,55,54,67,65,70,72,95;
          !k.
              f,k IN LIST_UNION (MAP functions_term t)
              ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                  NUMPAIR 0 f,k IN
                  LIST_UNION (MAP functions_term (MAP bumpterm t)) [96]
          proof
            let k be num;
            assume f,k IN LIST_UNION (MAP functions_term t) [97];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),56,55,54,67,65,70,97;
          !k.
              f,k IN functions_term h \/
              f,k IN LIST_UNION (MAP functions_term t)
              ==> NUMPAIR 0 f,k IN functions_term (bumpterm h) \/
                  NUMPAIR 0 f,k IN
                  LIST_UNION (MAP functions_term (MAP bumpterm t)) [98]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),56,55,54,67,65,70,71,96;
          !k.
              f,k IN
              functions_term h UNION LIST_UNION (MAP functions_term t)
              ==> NUMPAIR 0 f,k IN
                  functions_term (bumpterm h) UNION
                  LIST_UNION (MAP functions_term (MAP bumpterm t)) [99]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),56,55,54,67,65,70,98;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP; LIST_UNION; NOT_IN_EMPTY]),56,55,54,67,65,70,99;
        !l k.
            f,k IN LIST_UNION (MAP functions_term l)
            ==> NUMPAIR 0 f,k IN
                LIST_UNION (MAP functions_term (MAP bumpterm l)) [100]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),56,55,54,67,65,68,69;
        !k.
            f,k IN LIST_UNION (MAP functions_term a1)
            ==> NUMPAIR 0 f,k IN
                LIST_UNION (MAP functions_term (MAP bumpterm a1)) [101]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "a1:term list"), (parse_term "l:term list"))),56,55,54,67,65,100;
        f,LENGTH l IN LIST_UNION (MAP functions_term a1)
        ==> NUMPAIR 0 f,LENGTH l IN
            LIST_UNION (MAP functions_term (MAP bumpterm a1)) [102]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "LENGTH(l:A list)"), (parse_term "k:num"))),56,55,54,67,65,101;
        NUMPAIR 0 f,LENGTH l IN
        LIST_UNION (MAP functions_term (MAP bumpterm a1)) [103]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "f,LENGTH(l:A list) IN LIST_UNION (MAP functions_term a1)")),56,55,54,67,66,65,102;
        NUMPAIR 0 f,LENGTH l IN
        LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
        ALL P l [104]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),56,55,54,67,66,65,103;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),56,55,54,67,66,65,104;
      !a1.
          (!f l.
               f,LENGTH l IN
               LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
               ALL P l
               ==> Fun M f l IN Dom M)
          ==> (!f l.
                   f,LENGTH l IN LIST_UNION (MAP functions_term a1) /\
                   ALL P l
                   ==> Fun M (NUMPAIR 0 f) l IN Dom M) [105]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),56,55,54,64;
      !a0 a1.
          ((!f l.
                f,LENGTH l IN functions_form (bumpform a0) /\ ALL P l
                ==> Fun M f l IN Dom M)
           ==> (!f l.
                    f,LENGTH l IN functions_form a0 /\ ALL P l
                    ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
          ((!f l.
                f,LENGTH l IN functions_form (bumpform a1) /\ ALL P l
                ==> Fun M f l IN Dom M)
           ==> (!f l.
                    f,LENGTH l IN functions_form a1 /\ ALL P l
                    ==> Fun M (NUMPAIR 0 f) l IN Dom M))
          ==> (!f l.
                   (f,LENGTH l IN functions_form (bumpform a0) \/
                    f,LENGTH l IN functions_form (bumpform a1)) /\
                   ALL P l
                   ==> Fun M f l IN Dom M)
          ==> (!f l.
                   (f,LENGTH l IN functions_form a0 \/
                    f,LENGTH l IN functions_form a1) /\
                   ALL P l
                   ==> Fun M (NUMPAIR 0 f) l IN Dom M) [106]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),56,55,54;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),56,55,54,105,106;
    (!a1.
    (!f l.
    f,LENGTH l IN LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN LIST_UNION (MAP functions_term a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a0) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a0 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a1) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a1 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
        (f,LENGTH l IN functions_form (bumpform a0) \/
         f,LENGTH l IN functions_form (bumpform a1)) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
        (f,LENGTH l IN functions_form a0 \/
         f,LENGTH l IN functions_form a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) [107]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "\\x:A. x IN Dom M"), (parse_term "P:A->bool"))),56,55,54,63;
    (!a1.
    (!f l.
    f,LENGTH l IN LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN LIST_UNION (MAP functions_term a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a0) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a0 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a1) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a1 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
        f,LENGTH l IN
        functions_form (bumpform a0) UNION functions_form (bumpform a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN functions_form a0 UNION functions_form a1 /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) [108]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNION]),56,55,54,107;
    ((!f l. f,LENGTH l IN {} /\ ALL (\x. x IN Dom M) l ==> Fun M f l IN Dom M)
    ==> (!f l.
    f,LENGTH l IN {} /\ ALL (\x. x IN Dom M) l
    ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a1.
    (!f l.
    f,LENGTH l IN LIST_UNION (MAP functions_term (MAP bumpterm a1)) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN LIST_UNION (MAP functions_term a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a0) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a0 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a1) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a1 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
        f,LENGTH l IN
        functions_form (bumpform a0) UNION functions_form (bumpform a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN functions_form a0 UNION functions_form a1 /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) [109]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY]),56,55,54,108;
    ((!f l.
    f,LENGTH l IN functions_form (bumpform False) /\ ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
    f,LENGTH l IN functions_form False /\ ALL (\x. x IN Dom M) l
    ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    (!f l.
    f,LENGTH l IN functions_form (bumpform (Atom a0 a1)) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN functions_form (Atom a0 a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a0) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a0 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a1) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a1 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
        f,LENGTH l IN functions_form (bumpform (a0 --> a1)) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN functions_form (a0 --> a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) /\
    (!a0 a1.
    ((!f l.
     f,LENGTH l IN functions_form (bumpform a1) /\
     ALL (\x. x IN Dom M) l
     ==> Fun M f l IN Dom M)
    ==> (!f l.
         f,LENGTH l IN functions_form a1 /\ ALL (\x. x IN Dom M) l
         ==> Fun M (NUMPAIR 0 f) l IN Dom M))
    ==> (!f l.
        f,LENGTH l IN functions_form (bumpform (!! a0 a1)) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN functions_form (!! a0 a1) /\
        ALL (\x. x IN Dom M) l
        ==> Fun M (NUMPAIR 0 f) l IN Dom M)) [110]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [functions_form; bumpform]),56,55,54,109;
    !p.
    (!f l.
    f,LENGTH l IN functions_form (bumpform p) /\ ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
       f,LENGTH l IN functions_form p /\ ALL (\x. x IN Dom M) l
       ==> Fun M (NUMPAIR 0 f) l IN Dom M) [111]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),56,55,54,110;
    !p.
    (!f l.
    f,LENGTH l IN functions_form (bumpform p) /\ ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
       f,LENGTH l IN functions_form p /\
       ALL (\x. x IN Dom (unbumpmod M)) l
       ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)) [112]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; unbumpmod; Fun_DEF]),56,55,54,111;
    !p.
    interpretation (language {bumpform p}) M
    ==> interpretation (language {p}) (unbumpmod M) [113]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LANGUAGE_1; interpretation]),56,55,54,112;
    !t f' f l.
    ALL (\x. x IN Dom M) l
    ==> f,LENGTH l IN t
    ==> t = functions_form f'
    ==> f' IN s
    ==> (!f l.
       (?t.
            (?f.
                 (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
            f,LENGTH l IN t) /\
       ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M)
    ==> (!p.
       (!f l.
            (?t.
                 (?f. f = bumpform p /\ t = functions_form f) /\
                 f,LENGTH l IN t) /\
            ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M)
       ==> (!f l.
                (?t.
                     (?f. f = p /\ t = functions_form f) /\
                     f,LENGTH l IN t) /\
                ALL (\x. x IN Dom M) l
                ==> Fun (unbumpmod M) f l IN Dom M))
    ==> Fun (unbumpmod M) f l IN Dom M [114]
    proof
      let t be num#num->bool;
      let f' be form;
      let f be num;
      let l be (A)list;
      assume ALL (\x. x IN Dom M) l [115];
      assume f,LENGTH l IN t [116];
      assume t = functions_form f' [117];
      assume f' IN s [118];
      assume !f l.
                 (?t.
                      (?f.
                           (?p. p IN s /\ f = bumpform p) /\
                           t = functions_form f) /\
                      f,LENGTH l IN t) /\
                 ALL (\x. x IN Dom M) l
                 ==> Fun M f l IN Dom M [119];
      assume !p.
                 (!f l.
                      (?t.
                           (?f. f = bumpform p /\ t = functions_form f) /\
                           f,LENGTH l IN t) /\
                      ALL (\x. x IN Dom M) l
                      ==> Fun M f l IN Dom M)
                 ==> (!f l.
                          (?t.
                               (?f. f = p /\ t = functions_form f) /\
                               f,LENGTH l IN t) /\
                          ALL (\x. x IN Dom M) l
                          ==> Fun (unbumpmod M) f l IN Dom M) [120];
      !p. p IN s ==> interpretation (language {p}) (unbumpmod M) [121]
      proof
        let p be form;
        assume p IN s [122];
        !t' f''' f'' l'.
            ALL (\x. x IN Dom M) l'
            ==> f'',LENGTH l' IN t'
            ==> t' = functions_form f'''
            ==> f''' = bumpform p
            ==> Fun M f'' l' IN Dom M [123]
        proof
          let t' be num#num->bool;
          let f''' be form;
          let f'' be num;
          let l' be (A)list;
          assume ALL (\x. x IN Dom M) l' [124];
          assume f'',LENGTH l' IN t' [125];
          assume t' = functions_form f''' [126];
          assume f''' = bumpform p [127];
          ?t.
              (?f.
                   (?p. p IN s /\ f = bumpform p) /\
                   t = functions_form f) /\
              f'',LENGTH l' IN t [128]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),119,118,117,116,115,122,127,126,125,124;
          (?t.
               (?f.
                    (?p. p IN s /\ f = bumpform p) /\
                    t = functions_form f) /\
               f'',LENGTH l' IN t) /\
          ALL (\x. x IN Dom M) l' [129]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),119,118,117,116,115,122,127,126,125,124,128;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),119,118,117,116,115,122,127,126,125,124,129;
        !f l.
            (?t.
                 (?f. f = bumpform p /\ t = functions_form f) /\
                 f,LENGTH l IN t) /\
            ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),119,118,117,116,115,122,123;
        (!f l.
             (?t.
                  (?f. f = p /\ t = functions_form f) /\
                  f,LENGTH l IN t) /\
             ALL (\x. x IN Dom M) l
             ==> Fun (unbumpmod M) f l IN Dom M)
        ==> (!f l.
                 f,LENGTH l IN UNIONS {functions_form f | f IN {p}} /\
                 ALL (\x. x IN Dom M) l
                 ==> Fun (unbumpmod M) f l IN Dom M) [131]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_UNIONS; IN_INSERT; IN_ELIM_THM; NOT_IN_EMPTY]),119,118,117,116,115,122;
        (!f l.
             (?t.
                  (?f. f = p /\ t = functions_form f) /\
                  f,LENGTH l IN t) /\
             ALL (\x. x IN Dom M) l
             ==> Fun (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) f l IN
                 Dom M)
        ==> (!f l.
                 f,LENGTH l IN UNIONS {functions_form f | f IN {p}} /\
                 ALL (\x. x IN Dom M) l
                 ==> Fun (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M)
                     f
                     l IN
                     Dom M) [132]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM unbumpmod]),119,118,117,116,115,122,131;
        (!f l.
             (?t.
                  (?f. f = p /\ t = functions_form f) /\
                  f,LENGTH l IN t) /\
             ALL (\x. x IN Dom M) l
             ==> Fun (unbumpmod M) f l IN Dom M)
        ==> (!f l.
                 f,LENGTH l IN UNIONS {functions_form f | f IN {p}} /\
                 ALL (\x. x IN Dom (unbumpmod M)) l
                 ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)) [133]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; unbumpmod]),119,118,117,116,115,122,132;
        (!f l.
             (?t.
                  (?f. f = p /\ t = functions_form f) /\
                  f,LENGTH l IN t) /\
             ALL (\x. x IN Dom M) l
             ==> Fun (unbumpmod M) f l IN Dom M)
        ==> interpretation (language {p}) (unbumpmod M) [134]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language; functions]),119,118,117,116,115,122,133;
        ((!f l.
              (?t.
                   (?f. f = bumpform p /\ t = functions_form f) /\
                   f,LENGTH l IN t) /\
              ALL (\x. x IN Dom M) l
              ==> Fun M f l IN Dom M)
         ==> (!f l.
                  (?t.
                       (?f. f = p /\ t = functions_form f) /\
                       f,LENGTH l IN t) /\
                  ALL (\x. x IN Dom M) l
                  ==> Fun (unbumpmod M) f l IN Dom M))
        ==> interpretation (language {p}) (unbumpmod M) [135]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),119,118,117,116,115,122,130,134;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "p:form")))),120,119,118,117,116,115,122,135;
      ?t. (?f. f = f' /\ t = functions_form f) /\ f,LENGTH l IN t [136]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),120,119,118,117,116,115;
      (?t. (?f. f = f' /\ t = functions_form f) /\ f,LENGTH l IN t) /\
      ALL (\x. x IN Dom M) l [137]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),120,119,118,117,116,115,136;
      (!f l.
           (?t.
                (?f. f = f' /\ t = functions_form f) /\ f,LENGTH l IN t) /\
           ALL (\x. x IN Dom M) l
           ==> Fun (unbumpmod M) f l IN Dom M)
      ==> Fun (unbumpmod M) f l IN Dom M [138]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),120,119,118,117,116,115,137;
      (f' IN s
       ==> (!f l.
                (?t.
                     (?f. f = f' /\ t = functions_form f) /\
                     f,LENGTH l IN t) /\
                ALL (\x. x IN Dom M) l
                ==> Fun (unbumpmod M) f l IN Dom M))
      ==> Fun (unbumpmod M) f l IN Dom M [139]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),120,119,118,117,116,115,138;
      (!p.
           p IN s
           ==> (!f l.
                    (?t.
                         (?f. f = p /\ t = functions_form f) /\
                         f,LENGTH l IN t) /\
                    ALL (\x. x IN Dom M) l
                    ==> Fun (unbumpmod M) f l IN Dom M))
      ==> Fun (unbumpmod M) f l IN Dom M [140]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "f':form")))),120,119,118,117,116,115,139;
      (!p.
           p IN s
           ==> (!f l.
                    (?t.
                         (?f. f = p /\ t = functions_form f) /\
                         f,LENGTH l IN t) /\
                    ALL (\x. x IN Dom M) l
                    ==> Fun
                        (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M)
                        f
                        l IN
                        Dom M))
      ==> Fun (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) f l IN
          Dom M [141]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM unbumpmod]),120,119,118,117,116,115,140;
      (!p.
           p IN s
           ==> (!f l.
                    (?t.
                         (?f. f = p /\ t = functions_form f) /\
                         f,LENGTH l IN t) /\
                    ALL (\x. x IN Dom (unbumpmod M)) l
                    ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)))
      ==> Fun (unbumpmod M) f l IN Dom M [142]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; unbumpmod]),120,119,118,117,116,115,141;
      (!p.
           p IN s
           ==> (!f l.
                    f,LENGTH l IN UNIONS {functions_form f | f IN {p}} /\
                    ALL (\x. x IN Dom (unbumpmod M)) l
                    ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)))
      ==> Fun (unbumpmod M) f l IN Dom M [143]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_ELIM_THM; NOT_IN_EMPTY; IN_UNIONS]),120,119,118,117,116,115,142;
      (!p. p IN s ==> interpretation (language {p}) (unbumpmod M))
      ==> Fun (unbumpmod M) f l IN Dom M [144]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language; functions]),120,119,118,117,116,115,143;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. p IN s ==> interpretation (language {p}) (unbumpmod\n        (M:(A->bool)#(num->A list->A)#(num->A list->bool)))")
  MP_TAC),120,119,118,117,116,115,121,144;
    (!p.
    (!f l.
    (?t.
         (?f. f = bumpform p /\ t = functions_form f) /\
         f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        (?t. (?f. f = p /\ t = functions_form f) /\ f,LENGTH l IN t) /\
        ALL (\x. x IN Dom M) l
        ==> Fun (unbumpmod M) f l IN Dom M))
    ==> (!f l.
    (?t.
        (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
        f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
    (?t. (?f. f IN s /\ t = functions_form f) /\ f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun (unbumpmod M) f l IN Dom M) [145]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),114;
    (!p.
    (!f l.
    (?t.
         (?f. f = bumpform p /\ t = functions_form f) /\
         f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        (?t. (?f. f = p /\ t = functions_form f) /\ f,LENGTH l IN t) /\
        ALL (\x. x IN Dom M) l
        ==> Fun (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) f l IN
            Dom M))
    ==> (!f l.
    (?t.
        (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
        f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
    (?t. (?f. f IN s /\ t = functions_form f) /\ f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun (Dom M,(\k zs. Fun M (NUMPAIR 0 k) zs),Pred M) f l IN Dom M) [146]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM unbumpmod]),56,55,54,145;
    (!p.
    (!f l.
    (?t.
         (?f. f = bumpform p /\ t = functions_form f) /\
         f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        (?t. (?f. f = p /\ t = functions_form f) /\ f,LENGTH l IN t) /\
        ALL (\x. x IN Dom (unbumpmod M)) l
        ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)))
    ==> (!f l.
    (?t.
        (?f. (?p. p IN s /\ f = bumpform p) /\ t = functions_form f) /\
        f,LENGTH l IN t) /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
    (?t. (?f. f IN s /\ t = functions_form f) /\ f,LENGTH l IN t) /\
    ALL (\x. x IN Dom (unbumpmod M)) l
    ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)) [147]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; unbumpmod]),56,55,54,146;
    (!p.
    (!f l.
    f,LENGTH l IN UNIONS {functions_form f | f IN {bumpform p}} /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
        f,LENGTH l IN UNIONS {functions_form f | f IN {p}} /\
        ALL (\x. x IN Dom (unbumpmod M)) l
        ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)))
    ==> (!f l.
    f,LENGTH l IN UNIONS {functions_form f | f IN {bumpform p | p IN s}} /\
    ALL (\x. x IN Dom M) l
    ==> Fun M f l IN Dom M)
    ==> (!f l.
    f,LENGTH l IN UNIONS {functions_form f | f IN s} /\
    ALL (\x. x IN Dom (unbumpmod M)) l
    ==> Fun (unbumpmod M) f l IN Dom (unbumpmod M)) [148]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),56,55,54,147;
    (!p.
    interpretation (language {bumpform p}) M
    ==> interpretation (language {p}) (unbumpmod M))
    ==> interpretation (language {bumpform p | p IN s}) M
    ==> interpretation (language s) (unbumpmod M) [149]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [interpretation; language; functions]),56,55,54,148;
    interpretation (language {bumpform p | p IN s}) M
    ==> interpretation (language s) (unbumpmod M) [150] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p. interpretation (language {(bumpform p)})\n                      (M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                    ==> interpretation (language {p}) (unbumpmod M)")
  MP_TAC),56,55,54,113,149;
    interpretation (language s) (unbumpmod M) [151] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language {bumpform p | p IN s})\n     (M:(A->bool)#(num->A list->A)#(num->A list->bool))")
  MP_TAC),56,55,54,62,150;
    !v p. p IN s ==> valuation (unbumpmod M) v ==> holds M v (bumpform p) [152]
    proof
      let v be num->A;
      let p be form;
      assume p IN s [153];
      assume valuation (unbumpmod M) v [154];
      !x.
          (?t. (?f. f = SKOLEMIZE p /\ t = functions_form f) /\ x IN t)
          ==> (?t.
                   (?f.
                        (?p. p IN s /\ f = SKOLEMIZE p) /\
                        t = functions_form f) /\
                   x IN t) [155]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),56,54,154,153;
      !x.
          x IN UNIONS {functions_form f | f IN {SKOLEMIZE p}}
          ==> x IN
              UNIONS {functions_form f | ?p. p IN s /\ f = SKOLEMIZE p} [156]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),56,54,154,153,155;
      functions {SKOLEMIZE p} SUBSET functions {SKOLEMIZE p | p IN s} [157]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [functions; SUBSET; IN_ELIM_THM]),56,54,154,153,156;
      interpretation (language {SKOLEMIZE p}) M [158] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (then_ (UNDISCH_TAC (concl th)) (REWRITE_TAC [language]))
       (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE))),56,55,54,154,153,157;
      interpretation (language {SKOLEMIZE p}) M /\ ~(Dom M = {}) [159]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),56,55,54,154,153,158;
      valuation (unbumpmod M) v ==> valuation M v [160]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [valuation; Dom_DEF; unbumpmod]),56,55,54,153;
      valuation M v [161]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation (unbumpmod M) (v:num->A)")),56,55,54,154,153,160;
      (!x. v x IN Dom M)
      ==> (!x. v x IN Dom M) /\
          (?p'. p' IN s /\ SKOLEMIZE p = SKOLEMIZE p') [162]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),56,55,54,153;
      valuation (unbumpmod M) v
      ==> valuation M v /\ (?p'. p' IN s /\ SKOLEMIZE p = SKOLEMIZE p') [163]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF; unbumpmod]),56,55,54,153,162;
      valuation M v /\ (?p'. p' IN s /\ SKOLEMIZE p = SKOLEMIZE p') [164]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation (unbumpmod M) (v:num->A)")),56,55,54,154,153,163;
      holds M v (SKOLEMIZE p) [165]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),56,55,54,154,153,164;
      valuation M v /\ holds M v (SKOLEMIZE p) [166]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),56,55,54,154,153,161,165;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "interpretation (language ({(SKOLEMIZE p)})) M /\\\n      ~(Dom M :A->bool = EMPTY)")
  ((o) MATCH_MP_TAC (MATCH_MP (last (CONJUNCTS (SPEC_ALL SKOLEMIZE_WORKS)))))),56,55,54,154,153,159,166;
    !v p. valuation (unbumpmod M) v /\ p IN s ==> holds M v (bumpform p) [167]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),56,55,54,152;
    ~(Dom (unbumpmod M) = {}) /\
    interpretation (language s) (unbumpmod M) /\
    (!v p. valuation (unbumpmod M) v /\ p IN s ==> holds M v (bumpform p)) [168]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT CONJ_TAC),56,55,54,57,151,167;
    ~(Dom (unbumpmod M) = {}) /\
    interpretation (language s) (unbumpmod M) /\
    (!v p. valuation (unbumpmod M) v /\ p IN s ==> holds (unbumpmod M) v p) [169]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM UNBUMPMOD]),56,55,54,168;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "unbumpmod (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),56,55,54,169;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEMIZE p | p IN s}) M /\
   (!v p.
        valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
        ==> holds M v p))
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       ~(Dom M = {}) /\
       interpretation (language s) M /\
       (!v p. valuation M v /\ p IN s ==> holds M v p)) [170]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),53;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language s) M /\
   (!v p. valuation M v /\ p IN s ==> holds M v p)) =
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEMIZE p | p IN s}) M /\
   (!v p.
        valuation M v /\ (?p'. p' IN s /\ p = SKOLEMIZE p')
        ==> holds M v p)) [171]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),52,170;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [satisfies; IN_ELIM_THM]),171;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Skolemization right down to quantifier-free formula.                      *)
(* ------------------------------------------------------------------------- *)

let specialize = new_recursive_definition form_RECURSION
  `(specialize False = False) /\
   (specialize (Atom p l) = Atom p l) /\
   (specialize (q --> r) = q --> r) /\
   (specialize (!!x r) = specialize r)`;;

let SPECIALIZE_SATISFIES = Miz3_inline.prove
 (`!M s. ~(Dom M:A->bool = EMPTY)
         ==> (M satisfies s <=> M satisfies {specialize p | p IN s})`,
  ("@binding:Logic/skolem.ml:1151:4:SPECIALIZE_SATISFIES:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) s. (~(Dom M = {})
==> (M satisfies s <=> M satisfies {specialize p | p IN s}))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let s be form->bool;
  assume ~(Dom M = {}) [hyp];
  ((forall v. valuation M v ==> holds M v False) <=>
   (forall v. valuation M v ==> holds M v (specialize False))) /\
  (forall a0 a1.
       (forall v. valuation M v ==> holds M v (Atom a0 a1)) <=>
       (forall v. valuation M v ==> holds M v (specialize (Atom a0 a1)))) /\
  (forall a0 a1.
       ((forall v. valuation M v ==> holds M v a0) <=>
        (forall v. valuation M v ==> holds M v (specialize a0))) /\
       ((forall v. valuation M v ==> holds M v a1) <=>
        (forall v. valuation M v ==> holds M v (specialize a1)))
       ==> ((forall v. valuation M v ==> holds M v (a0 --> a1)) <=>
            (forall v.
                 valuation M v ==> holds M v (specialize (a0 --> a1))))) /\
  (forall a0 a1.
       ((forall v. valuation M v ==> holds M v a1) <=>
        (forall v. valuation M v ==> holds M v (specialize a1)))
       ==> ((forall v. valuation M v ==> holds M v (!! a0 a1)) <=>
            (forall v.
                 valuation M v ==> holds M v (specialize (!! a0 a1))))) [sufficient3] by (REWRITE_TAC [specialize] THEN ASM_REWRITE_TAC [HOLDS_UCLOSE]), hyp;
  forall p.
      (forall v. valuation M v ==> holds M v p) <=>
      (forall v. valuation M v ==> holds M v (specialize p)) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  (forall v p. valuation M v /\ p IN s ==> holds M v p) <=>
  (forall v p.
       valuation M v /\ (exists p'. p' IN s /\ p = specialize p')
       ==> holds M v p) [sufficient] by SUBGOAL_THEN
    `!p. (!v:num->A. valuation M v ==> holds M v p) <=>
          (!v:num->A. valuation M v ==> holds M v (specialize p))`
    (fun th -> MESON_TAC [th]), hyp, sufficient2;
qed by REWRITE_TAC [satisfies; IN_ELIM_THM], sufficient;
|miz}));;

let SPECIALIZE_QFREE = Miz3_inline.prove
 (`!p. universal p ==> qfree(specialize p)`,
  ("@binding:Logic/skolem.ml:1162:4:SPECIALIZE_QFREE:0", {miz|forall p. universal p ==> qfree (specialize p)
proof
  (qfree False ==> qfree (specialize False)) /\
  (forall a0 a1. qfree (Atom a0 a1) ==> qfree (specialize (Atom a0 a1))) /\
  (forall a0 a1.
       (qfree a0 ==> qfree (specialize a0)) /\
       (qfree a1 ==> qfree (specialize a1))
       ==> qfree (a0 --> a1)
       ==> qfree (specialize (a0 --> a1))) /\
  (forall a0 a1.
       (qfree a1 ==> qfree (specialize a1))
       ==> qfree (!! a0 a1)
       ==> qfree (specialize (!! a0 a1))) [sufficient3] by REWRITE_TAC [qfree; specialize];
  forall p. qfree p ==> qfree (specialize p) [sufficient2] by MATCH_MP_TAC form_INDUCTION, sufficient3;
  (forall p. qfree p ==> qfree (specialize p)) /\
  (forall x p. qfree (specialize p) ==> qfree (specialize (!! x p))) [sufficient] by REWRITE_TAC [specialize], sufficient2;
qed by MATCH_MP_TAC universal_INDUCT, sufficient;
|miz}));;

let SPECIALIZE_LANGUAGE = Miz3_inline.prove
 (`!s. language {specialize p | p IN s} = language s`,
  ("@binding:Logic/skolem.ml:1167:4:SPECIALIZE_LANGUAGE:0", {miz|forall s. language {specialize p | p IN s} = language s
proof
  (forall p. functions_form (specialize p) = functions_form p) /\
  (forall p. predicates_form (specialize p) = predicates_form p) [sufficient3]
  proof
    thus forall p. functions_form (specialize p) = functions_form p
    proof
      functions_form (specialize False) = functions_form False /\
      (forall a0 a1.
           functions_form (specialize (Atom a0 a1)) =
           functions_form (Atom a0 a1)) /\
      (forall a0 a1.
           functions_form (specialize a0) = functions_form a0 /\
           functions_form (specialize a1) = functions_form a1
           ==> functions_form (specialize (a0 --> a1)) =
               functions_form (a0 --> a1)) /\
      (forall a0 a1.
           functions_form (specialize a1) = functions_form a1
           ==> functions_form (specialize (!! a0 a1)) =
               functions_form (!! a0 a1)) [sufficient5] by REWRITE_TAC [specialize; predicates_form; functions_form];
    qed by MATCH_MP_TAC form_INDUCTION, sufficient5;
    thus forall p. predicates_form (specialize p) = predicates_form p
    proof
      predicates_form (specialize False) = predicates_form False /\
      (forall a0 a1.
           predicates_form (specialize (Atom a0 a1)) =
           predicates_form (Atom a0 a1)) /\
      (forall a0 a1.
           predicates_form (specialize a0) = predicates_form a0 /\
           predicates_form (specialize a1) = predicates_form a1
           ==> predicates_form (specialize (a0 --> a1)) =
               predicates_form (a0 --> a1)) /\
      (forall a0 a1.
           predicates_form (specialize a1) = predicates_form a1
           ==> predicates_form (specialize (!! a0 a1)) =
               predicates_form (!! a0 a1)) [sufficient4] by REWRITE_TAC [specialize; predicates_form; functions_form];
    qed by MATCH_MP_TAC form_INDUCTION, sufficient4;
  end;
  forall s.
      (forall x.
           (exists t.
                (exists f.
                     (exists p. p IN s /\ f = specialize p) /\
                     (forall x. x IN t <=> x IN functions_form f)) /\
                x IN t) <=>
           (exists t.
                (exists f.
                     f IN s /\
                     (forall x. x IN t <=> x IN functions_form f)) /\
                x IN t)) /\
      (forall x.
           (exists t.
                (exists f.
                     (exists p. p IN s /\ f = specialize p) /\
                     (forall x. x IN t <=> x IN predicates_form f)) /\
                x IN t) <=>
           (exists t.
                (exists f.
                     f IN s /\
                     (forall x. x IN t <=> x IN predicates_form f)) /\
                x IN t)) [sufficient2] by SUBGOAL_THEN
    `(!p. functions_form(specialize p) = functions_form p) /\
      (!p. predicates_form(specialize p) = predicates_form p)`
    (fun th -> GEN_MESON_TAC 16 40 1 [th]), sufficient3;
  forall s.
      UNIONS {functions_form f | f IN {specialize p | p IN s}} =
      UNIONS {functions_form f | f IN s} /\
      UNIONS {predicates_form f | f IN {specialize p | p IN s}} =
      UNIONS {predicates_form f | f IN s} [sufficient] by REWRITE_TAC [EXTENSION; IN_UNIONS; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [language; functions; predicates; PAIR_EQ], sufficient;
|miz}));;

let SKOLEM = new_definition
  `SKOLEM p = specialize(SKOLEMIZE p)`;;

let SKOLEM_QFREE = Miz3_inline.prove
 (`!p. qfree(SKOLEM p)`,
  ("@binding:Logic/skolem.ml:1181:4:SKOLEM_QFREE:0", {miz|forall p. qfree (SKOLEM p)
proof
  let p be form;
  universal (SKOLEMIZE p) [sufficient2] by REWRITE_TAC [SKOLEMIZE_WORKS];
  qfree (specialize (SKOLEMIZE p)) [sufficient] by MATCH_MP_TAC SPECIALIZE_QFREE, sufficient2;
qed by REWRITE_TAC [SKOLEM], sufficient;
|miz}));;

let SKOLEM_SATISFIABLE = Miz3_inline.prove
 (`(?M. ~(Dom M :A->bool = EMPTY) /\
        interpretation (language s) M /\
        M satisfies s) =
   (?M. ~(Dom M :A->bool = EMPTY) /\
        interpretation (language {SKOLEM p | p IN s}) M /\
        M satisfies {SKOLEM p | p IN s})`,
  ("@binding:Logic/skolem.ml:1187:4:SKOLEM_SATISFIABLE:0", {miz|parameter s be form->bool;
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 ~(Dom M = {}) /\ interpretation (language s) M /\ M satisfies s) <=>
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 ~(Dom M = {}) /\
 interpretation (language {SKOLEM p | p IN s}) M /\
 M satisfies {SKOLEM p | p IN s})
proof
  now [sufficient3]
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    thus ~(Dom M = {}) /\
    interpretation (language {SKOLEMIZE p | p IN s}) M /\
    M satisfies {SKOLEMIZE p | p IN s} <=>
    ~(Dom M = {}) /\
    interpretation (language {SKOLEM p | p IN s}) M /\
    M satisfies {SKOLEM p | p IN s}
    proof
      ~(Dom M = {})
      ==> (interpretation (language {SKOLEMIZE p | p IN s}) M /\
           M satisfies {SKOLEMIZE p | p IN s} <=>
           interpretation (language {SKOLEM p | p IN s}) M /\
           M satisfies {SKOLEM p | p IN s}) [sufficient4]
      proof
        assume ~(Dom M = {}) [hyp];
        interpretation (language {SKOLEMIZE p | p IN s}) M <=>
        interpretation (language {SKOLEM p | p IN s}) M [first]
        proof
          forall x.
              x IN {specialize p | p IN {SKOLEMIZE p | p IN s}} <=>
              x IN {specialize (SKOLEMIZE p) | p IN s} [sufficient9] by (REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC []), hyp;
          {specialize p | p IN {SKOLEMIZE p | p IN s}} = {SKOLEM p | p IN s} [sufficient8] by REWRITE_TAC [EXTENSION; SKOLEM], sufficient9;
          language {specialize p | p IN {SKOLEMIZE p | p IN s}} =
          language {SKOLEM p | p IN s} [sufficient7] by AP_TERM_TAC, sufficient8;
          language {SKOLEMIZE p | p IN s} = language {SKOLEM p | p IN s} [sufficient6] by GEN_REWRITE_TAC LAND_CONV [GSYM SPECIALIZE_LANGUAGE], hyp, sufficient7;
          (interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          (language {SKOLEMIZE p | p IN s}) =
          (interpretation :(num#num->bool)#(num#num->bool)->(A->bool)#(num->(A)list->A)#(num->(A)list->bool)->bool)
          (language {SKOLEM p | p IN s}) [sufficient5] by AP_TERM_TAC, sufficient6;
        qed by AP_THM_TAC, hyp, sufficient5;
        M satisfies {SKOLEMIZE p | p IN s} <=> M satisfies {SKOLEM p | p IN s} [second]
        proof
          forall x.
              x IN {specialize p | p IN {SKOLEMIZE p | p IN s}} <=>
              x IN {specialize (SKOLEMIZE p) | p IN s} [sufficient13] by (REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC []), hyp;
          {specialize p | p IN {SKOLEMIZE p | p IN s}} =
          {specialize (SKOLEMIZE p) | p IN s} [sufficient12] by REWRITE_TAC [EXTENSION; SKOLEM], sufficient13;
          M satisfies {specialize p | p IN {SKOLEMIZE p | p IN s}} <=>
          M satisfies {specialize (SKOLEMIZE p) | p IN s} [sufficient11] by AP_TERM_TAC, sufficient12;
          M satisfies {SKOLEMIZE p | p IN s} <=>
          M satisfies {specialize (SKOLEMIZE p) | p IN s} [sufficient10] by FIRST_ASSUM
            (fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP SPECIALIZE_SATISFIES th]), hyp, sufficient11;
        qed by REWRITE_TAC [SKOLEM], sufficient10;
      qed by BINOP_TAC, hyp, first, second;
    qed by MATCH_MP_TAC (TAUT `(a ==> (b = c)) ==> (a /\ b <=> a /\ c)`), sufficient4;
  end;
  (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEMIZE p | p IN s}) M /\
   M satisfies {SKOLEMIZE p | p IN s}) =
  (\(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEM p | p IN s}) M /\
   M satisfies {SKOLEM p | p IN s}) [sufficient2] by ABS_TAC, sufficient3;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEMIZE p | p IN s}) M /\
   M satisfies {SKOLEMIZE p | p IN s}) <=>
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   ~(Dom M = {}) /\
   interpretation (language {SKOLEM p | p IN s}) M /\
   M satisfies {SKOLEM p | p IN s}) [sufficient] by AP_TERM_TAC, sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [SKOLEMIZE_SATISFIABLE], sufficient;
|miz}));;

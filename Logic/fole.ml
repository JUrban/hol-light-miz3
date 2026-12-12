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
  ("@binding:Logic/fole.ml:70:4:HOLDS_UCLOSE_ALL:0", {miz|forall M (x :?202495) p.
    (!(v :num->A). valuation M v ==> holds M v p)
    ==> (!(v :num->A). valuation M v ==> holds M v (uclose p))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let x be ?202495;
  let p be form;
  (forall v. valuation M v ==> holds M v p)
  ==> (forall v. valuation M v ==> holds M v (ITLIST !! [] p)) [base] by REWRITE_TAC [uclose; ITLIST];
  now [step]
    let h be num;
    let t be (num)list;
    assume (forall v. valuation M v ==> holds M v p)
    ==> (forall v. valuation M v ==> holds M v (ITLIST !! t p)) [hyp];
    thus (forall v. valuation M v ==> holds M v p)
    ==> (forall v. valuation M v ==> holds M v (ITLIST !! (CONS h t) p))
    proof
      (forall v. valuation M v ==> holds M v p)
      ==> (forall v. valuation M v ==> holds M v (!! h (ITLIST !! t p))) [sufficient3] by (REWRITE_TAC [holds] THEN ASM_SIMP_TAC [VALUATION_VALMOD]), hyp;
    qed by REWRITE_TAC [uclose; ITLIST], sufficient3;
  end;
  forall l.
      (forall v. valuation M v ==> holds M v p)
      ==> (forall v. valuation M v ==> holds M v (ITLIST !! l p)) [sufficient2] by LIST_INDUCT_TAC, base, step;
  (forall v. valuation M v ==> holds M v p)
  ==> (forall v.
           valuation M v ==> holds M v (ITLIST !! (list_of_set (FV p)) p)) [sufficient] by SPEC_TAC (`list_of_set(FV p)`, `l:num list`), sufficient2;
qed by REWRITE_TAC [uclose], sufficient;
|miz}));;

let HOLDS_UCLOSE_ALL_EQ = Miz3_inline.prove
 (`!M. ~(Dom M :A->bool = {})
       ==> !p. (!v. valuation(M) v ==> holds M v (uclose p)) <=>
               (!v. valuation(M) v ==> holds M v p)`,
  ("@binding:Logic/fole.ml:78:4:HOLDS_UCLOSE_ALL_EQ:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)). (~(Dom M = {})
==> (forall p.
         (forall v. valuation M v ==> holds M v (uclose p)) <=>
         (forall v. valuation M v ==> holds M v p)))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  assume ~(Dom M = {}) [hyp];
  let p be form;
  (forall v. valuation M v ==> holds M v (ITLIST !! [] p)) <=>
  (forall v. valuation M v ==> holds M v p) [base] by REWRITE_TAC [uclose; ITLIST];
  now [step]
    let h be num;
    let t be (num)list;
    assume (forall v. valuation M v ==> holds M v (ITLIST !! t p)) <=>
    (forall v. valuation M v ==> holds M v p) [hyp2];
    thus (forall v. valuation M v ==> holds M v (ITLIST !! (CONS h t) p)) <=>
    (forall v. valuation M v ==> holds M v p) by (REWRITE_TAC [uclose; ITLIST] THEN ASM_REWRITE_TAC [HOLDS_UCLOSE]), hyp, hyp2;
  end;
  forall l.
      (forall v. valuation M v ==> holds M v (ITLIST !! l p)) <=>
      (forall v. valuation M v ==> holds M v p) [sufficient2] by LIST_INDUCT_TAC, base, step;
  (forall v.
       valuation M v ==> holds M v (ITLIST !! (list_of_set (FV p)) p)) <=>
  (forall v. valuation M v ==> holds M v p) [sufficient] by SPEC_TAC (`list_of_set(FV p)`, `l:num list`), hyp, sufficient2;
qed by REWRITE_TAC [uclose], sufficient;
|miz}));;

let UCLOSE_FV_LEMMA = Miz3_inline.prove
 (`!l p. FV(ITLIST !! l p) = FV(p) DIFF (set_of_list l)`,
  ("@binding:Logic/fole.ml:87:4:UCLOSE_FV_LEMMA:0", {miz|forall l p. FV (ITLIST !! l p) = FV p DIFF set_of_list l
proof
  (forall p. FV (ITLIST !! [] p) = FV p DIFF set_of_list []) [base] by (ASM_REWRITE_TAC [ITLIST; FV; set_of_list] THEN SET_TAC []);
  now [step]
    let h be num;
    let t be (num)list;
    assume forall p. FV (ITLIST !! t p) = FV p DIFF set_of_list t [hyp];
    thus forall p.
        FV (ITLIST !! (CONS h t) p) = FV p DIFF set_of_list (CONS h t) by (ASM_REWRITE_TAC [ITLIST; FV; set_of_list] THEN SET_TAC []), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let UCLOSE_CLOSED = Miz3_inline.prove
 (`!p. FV(uclose p) = EMPTY`,
  ("@binding:Logic/fole.ml:92:4:UCLOSE_CLOSED:0", {miz|forall p. FV (uclose p) = {}
proof
  let p be form;
  FV p DIFF set_of_list (list_of_set (FV p)) = {} [sufficient] by (SIMP_TAC [SET_OF_LIST_OF_SET; FV_FINITE] THEN SET_TAC []);
qed by REWRITE_TAC [uclose; UCLOSE_FV_LEMMA], sufficient;
|miz}));;

let HOLDS_UCLOSE_ANY = Miz3_inline.prove
 (`!M (v:num->A) p.
       holds M v (uclose p)
       ==> ~(Dom M = EMPTY)
           ==> !w. valuation(M) w ==> holds M w p`,
  ("@binding:Logic/fole.ml:97:4:HOLDS_UCLOSE_ANY:0", {miz|!(M:(A->bool)#(num->(A)list->A)#(num->(A)list->bool)) v p. (holds M v (uclose p)
==> ~(Dom M = {})
==> (forall w. valuation M w ==> holds M w p))
proof
  let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
  let v be num->A;
  let p be form;
  assume holds M v (uclose p) [hyp];
  assume ~(Dom M = {}) [hyp2];
  forall w. valuation M w ==> holds M w (uclose p) [first]
  proof
    let w be num->A;
    assume valuation M w [hyp3];
    forall x. x IN FV (uclose p) ==> v x = w x [sufficient3] by REWRITE_TAC [UCLOSE_CLOSED; NOT_IN_EMPTY];
    holds M v (uclose p) <=> holds M w (uclose p) [sufficient2] by MATCH_MP_TAC HOLDS_VALUATION, sufficient3;
    holds M v (uclose p) ==> holds M w (uclose p) [sufficient] by MATCH_MP_TAC EQ_IMP, sufficient2;
  qed by MATCH_MP_TAC, sufficient, hyp;
  (forall w. valuation M w ==> holds M w (uclose p))
  ==> (forall w. valuation M w ==> holds M w p) [second]
  proof
    (forall w. valuation M w ==> holds M w (ITLIST !! [] p))
    ==> (forall w. valuation M w ==> holds M w p) [base] by REWRITE_TAC [ITLIST];
    now [step]
      let h be num;
      let t be (num)list;
      assume (forall w. valuation M w ==> holds M w (ITLIST !! t p))
      ==> (forall w. valuation M w ==> holds M w p) [hyp4];
      thus (forall w. valuation M w ==> holds M w (ITLIST !! (CONS h t) p))
      ==> (forall w. valuation M w ==> holds M w p) by (REWRITE_TAC [ITLIST] THEN ASM_REWRITE_TAC [HOLDS_UCLOSE]), hyp, hyp2, hyp4;
    end;
    forall l.
        (forall w. valuation M w ==> holds M w (ITLIST !! l p))
        ==> (forall w. valuation M w ==> holds M w p) [sufficient5] by LIST_INDUCT_TAC, base, step;
    (forall w.
         valuation M w ==> holds M w (ITLIST !! (list_of_set (FV p)) p))
    ==> (forall w. valuation M w ==> holds M w p) [sufficient4] by SPEC_TAC (`list_of_set(FV p)`, `l:num list`), hyp, hyp2, sufficient5;
  qed by REWRITE_TAC [uclose], sufficient4;
qed by SUBGOAL_THEN
  `!w:num->A. valuation(M) w ==> holds M w (uclose p)` MP_TAC, hyp, hyp2, first, second;
|miz}));;

let SATISFIES_NOT = Miz3_inline.prove
 (`~(Dom M :A->bool = {})
   ==> (M satisfies E /\ ~(M satisfies {p}) <=>
        M satisfies (Not (uclose p) INSERT E))`,
  ("@binding:Logic/fole.ml:115:4:SATISFIES_NOT:0", {miz|parameter M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
parameter p be form;
parameter E be form->bool;
~(Dom M = {})
==> (M satisfies E /\ ~(M satisfies {p}) <=>
     M satisfies Not (uclose p) INSERT E)
proof
  assume ~(Dom M = {}) [hyp];
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v. valuation M v ==> holds M v (uclose p)) <=>
  (forall v p'. valuation M v /\ p' IN E ==> holds M v p') /\
  (forall v. valuation M v ==> holds M v (Not (uclose p))) [sufficient6] by (REWRITE_TAC [HOLDS] THEN ASM_MESON_TAC
    [VALUATION_EXISTS; HOLDS_VALUATION; UCLOSE_CLOSED; NOT_IN_EMPTY]), hyp;
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v. valuation M v ==> holds M v p) <=>
  (forall v p'. valuation M v /\ p' IN E ==> holds M v p') /\
  (forall v. valuation M v ==> holds M v (Not (uclose p))) [sufficient5] by FIRST_ASSUM
    (fun th ->
       GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV)
         [GSYM (MATCH_MP HOLDS_UCLOSE_ALL_EQ th)]), hyp, sufficient6;
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v. valuation M v /\ (exists p'. p' = p) ==> holds M v p) <=>
  (forall v p'. valuation M v /\ p' IN E ==> holds M v p') /\
  (forall v.
       valuation M v /\ (exists p'. p' = Not (uclose p))
       ==> holds M v (Not (uclose p))) [sufficient4] by REWRITE_TAC [EXISTS_REFL], sufficient5;
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v p'. valuation M v /\ p' = p ==> holds M v p') <=>
  (forall v p'. valuation M v /\ p' IN E ==> holds M v p') /\
  (forall v p'. valuation M v /\ p' = Not (uclose p) ==> holds M v p') [sufficient3] by SIMP_TAC [LEFT_FORALL_IMP_THM; RIGHT_EXISTS_AND_THM], hyp, sufficient4;
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v p'. valuation M v /\ p' = p ==> holds M v p') <=>
  (forall v p'.
       (valuation M v /\ p' IN E ==> holds M v p') /\
       (valuation M v /\ p' = Not (uclose p) ==> holds M v p')) [sufficient2] by REWRITE_TAC [FORALL_AND_THM], sufficient3;
  (forall v p. valuation M v /\ p IN E ==> holds M v p) /\
  ~(forall v p'. valuation M v /\ p' = p ==> holds M v p') <=>
  (forall v p'.
       valuation M v /\ (p' = Not (uclose p) \/ p' IN E) ==> holds M v p') [sufficient] by REWRITE_TAC
    [TAUT
       `(a /\ (b \/ c) ==> d) <=> (a /\ c ==> d) /\ (a /\ b ==> d)`], sufficient2;
qed by REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY], sufficient;
|miz}));;

let FUNCTIONS_FORM_UCLOSE = Miz3_inline.prove
 (`functions_form(uclose p) = functions_form p`,
  ("@binding:Logic/fole.ml:132:4:FUNCTIONS_FORM_UCLOSE:0", {miz|parameter p be form;
functions_form (uclose p) = functions_form p
proof
  functions_form (ITLIST !! [] p) = functions_form p [base] by ASM_REWRITE_TAC [ITLIST; functions_form];
  now [step]
    let h be num;
    let t be (num)list;
    assume functions_form (ITLIST !! t p) = functions_form p [hyp];
    thus functions_form (ITLIST !! (CONS h t) p) = functions_form p by ASM_REWRITE_TAC [ITLIST; functions_form], hyp;
  end;
  forall l. functions_form (ITLIST !! l p) = functions_form p [sufficient2] by LIST_INDUCT_TAC, base, step;
  functions_form (ITLIST !! (list_of_set (FV p)) p) = functions_form p [sufficient] by SPEC_TAC (`list_of_set (FV p)`, `l:num list`), sufficient2;
qed by REWRITE_TAC [uclose], sufficient;
|miz}));;

let PREDICATES_FORM_UCLOSE = Miz3_inline.prove
 (`predicates_form(uclose p) = predicates_form p`,
  ("@binding:Logic/fole.ml:138:4:PREDICATES_FORM_UCLOSE:0", {miz|parameter p be form;
predicates_form (uclose p) = predicates_form p
proof
  predicates_form (ITLIST !! [] p) = predicates_form p [base] by ASM_REWRITE_TAC [ITLIST; predicates_form];
  now [step]
    let h be num;
    let t be (num)list;
    assume predicates_form (ITLIST !! t p) = predicates_form p [hyp];
    thus predicates_form (ITLIST !! (CONS h t) p) = predicates_form p by ASM_REWRITE_TAC [ITLIST; predicates_form], hyp;
  end;
  forall l. predicates_form (ITLIST !! l p) = predicates_form p [sufficient2] by LIST_INDUCT_TAC, base, step;
  predicates_form (ITLIST !! (list_of_set (FV p)) p) = predicates_form p [sufficient] by SPEC_TAC (`list_of_set (FV p)`, `l:num list`), sufficient2;
qed by REWRITE_TAC [uclose], sufficient;
|miz}));;

let HOLDS_ANDS = Miz3_inline.prove
 (`!l. holds M v (ITLIST (&&) l True) <=> ALL (holds M v) l`,
  ("@binding:Logic/fole.ml:144:4:HOLDS_ANDS:0", {miz|parameter M be (?202770->bool)#(num->(?202770)list->?202770)#(num->(?202770)list->bool);
parameter v be num->?202770;
forall l. holds M v (ITLIST (&&) l True) <=> ALL (holds M v) l
proof
  (holds M v (ITLIST (&&) [] True) <=> ALL (holds M v) []) [base] by ASM_REWRITE_TAC [ITLIST; ALL; HOLDS];
  now [step]
    let h be form;
    let t be (form)list;
    assume holds M v (ITLIST (&&) t True) <=> ALL (holds M v) t [hyp];
    thus holds M v (ITLIST (&&) (CONS h t) True) <=> ALL (holds M v) (CONS h t) by ASM_REWRITE_TAC [ITLIST; ALL; HOLDS], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let LENGTH_VARPAIRS = Miz3_inline.prove
 (`!n. LENGTH (Varpairs n) = n`,
  ("@binding:Logic/fole.ml:148:4:LENGTH_VARPAIRS:0", {miz|forall n. LENGTH (Varpairs n) = n
proof
  LENGTH (Varpairs 0) = 0 [base] by ASM_REWRITE_TAC [Varpairs_DEF; LENGTH];
  now [step]
    let n be num;
    assume LENGTH (Varpairs n) = n [hyp];
    thus LENGTH (Varpairs (SUC n)) = SUC n by ASM_REWRITE_TAC [Varpairs_DEF; LENGTH], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MAP_FST_VARPAIRS = Miz3_inline.prove
 (`!n. MAP FST (Varpairs n) = MAP (\n. V(2 * n)) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:152:4:MAP_FST_VARPAIRS:0", {miz|forall n. MAP FST (Varpairs n) = MAP (\n. V (2 * n)) (DOWNFROM n)
proof
  MAP FST (Varpairs 0) = MAP (\n. V (2 * n)) (DOWNFROM 0) [base] by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP];
  now [step]
    let n be num;
    assume MAP FST (Varpairs n) = MAP (\n. V (2 * n)) (DOWNFROM n) [hyp];
    thus MAP FST (Varpairs (SUC n)) = MAP (\n. V (2 * n)) (DOWNFROM (SUC n)) by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MAP_SND_VARPAIRS = Miz3_inline.prove
 (`!n. MAP SND (Varpairs n) = MAP (\n. V(2 * n + 1)) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:156:4:MAP_SND_VARPAIRS:0", {miz|forall n. MAP SND (Varpairs n) = MAP (\n. V (2 * n + 1)) (DOWNFROM n)
proof
  MAP SND (Varpairs 0) = MAP (\n. V (2 * n + 1)) (DOWNFROM 0) [base] by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP];
  now [step]
    let n be num;
    assume MAP SND (Varpairs n) = MAP (\n. V (2 * n + 1)) (DOWNFROM n) [hyp];
    thus MAP SND (Varpairs (SUC n)) = MAP (\n. V (2 * n + 1)) (DOWNFROM (SUC n)) by ASM_REWRITE_TAC [Varpairs_DEF; DOWNFROM; MAP], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MULT_DIV_LEMMA = Miz3_inline.prove
 (`(!n. (2 * n) DIV 2 = n) /\
   (!n. (2 * n + 1) DIV 2 = n)`,
  ("@binding:Logic/fole.ml:160:4:MULT_DIV_LEMMA:0", {miz|(forall n. (2 * n) DIV 2 = n) /\ (forall n. (2 * n + 1) DIV 2 = n)
proof
  forall n. (2 * n + 1) DIV 2 = n [sufficient]
  proof
    let n be num;
    exists r. 2 * n + 1 = n * 2 + r /\ r < 2 [sufficient2]
    proof
      take 1;
    qed by REWRITE_TAC [MULT_AC; ARITH];
  qed by MATCH_MP_TAC DIV_UNIQ, sufficient2;
qed by SIMP_TAC [DIV_MULT; ARITH_EQ], sufficient;
|miz}));;

let PAIR_LEMMA = Miz3_inline.prove
 (`!z. (\(x,y). P x y) z = P (FST z) (SND z)`,
  ("@binding:Logic/fole.ml:167:4:PAIR_LEMMA:0", {miz|parameter P be ?202895->?202894->?202884;
forall z. (\(x,y). P x y) z = P (FST z) (SND z) by REWRITE_TAC [FORALL_PAIR_THM];
|miz}));;

let FORALL_VARPAIRS = Miz3_inline.prove
 (`!n. ALL P (Varpairs n) <=>
        ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM n)`,
  ("@binding:Logic/fole.ml:171:4:FORALL_VARPAIRS:0", {miz|parameter P be term#term->bool;
!n. (ALL P (Varpairs n) <=>
ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM n))
proof
  ALL P (Varpairs 0) <=>
  ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM 0) [base] by ASM_REWRITE_TAC [ALL; Varpairs_DEF; DOWNFROM];
  now [step]
    let n be num;
    assume ALL P (Varpairs n) <=>
    ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM n) [hyp];
    thus ALL P (Varpairs (SUC n)) <=>
    ALL (\n. P (V (2 * n),V (2 * n + 1))) (DOWNFROM (SUC n)) by ASM_REWRITE_TAC [ALL; Varpairs_DEF; DOWNFROM], hyp;
  end;
qed by INDUCT_TAC, base, step;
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
!n. (ALL (\p. Pred M a [termval M v (FST p); termval M v (SND p)])
(Varpairs n) <=>
ALL2 (\x y. Pred M a [x; y]) (MAP (termval M v) (MAP FST (Varpairs n)))
(MAP (termval M v) (MAP SND (Varpairs n))))
proof
  ALL (\p. Pred M a [termval M v (FST p); termval M v (SND p)])
  (Varpairs 0) <=>
  ALL2 (\x y. Pred M a [x; y]) (MAP (termval M v) (MAP FST (Varpairs 0)))
  (MAP (termval M v) (MAP SND (Varpairs 0))) [base] by ASM_REWRITE_TAC [Varpairs_DEF; ALL; ALL2; MAP];
  now [step]
    let n be num;
    assume ALL (\p. Pred M a [termval M v (FST p); termval M v (SND p)])
    (Varpairs n) <=>
    ALL2 (\x y. Pred M a [x; y]) (MAP (termval M v) (MAP FST (Varpairs n)))
    (MAP (termval M v) (MAP SND (Varpairs n))) [hyp];
    thus ALL (\p. Pred M a [termval M v (FST p); termval M v (SND p)])
    (Varpairs (SUC n)) <=>
    ALL2 (\x y. Pred M a [x; y])
    (MAP (termval M v) (MAP FST (Varpairs (SUC n))))
    (MAP (termval M v) (MAP SND (Varpairs (SUC n)))) by ASM_REWRITE_TAC [Varpairs_DEF; ALL; ALL2; MAP], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FORALL2_FORALL = Miz3_inline.prove
 (`!l. ALL2 (\x y. P x y) (MAP f l) (MAP g l) <=>
       ALL (\x. P (f x) (g x)) l`,
  ("@binding:Logic/fole.ml:184:4:FORALL2_FORALL:0", {miz|parameter P be ?203053->?203052->bool;
parameter f be ?203055->?203053;
parameter g be ?203055->?203052;
forall l.
    ALL2 (\x y. P x y) (MAP f l) (MAP g l) <=>
    ALL (\x. P (f x) (g x)) l
proof
  (ALL2 (\x y. P x y) (MAP f []) (MAP g []) <=> ALL (\x. P (f x) (g x)) []) [base] by ASM_REWRITE_TAC [ALL; MAP; ALL2];
  now [step]
    let h be ?203055;
    let t be (?203055)list;
    assume ALL2 (\x y. P x y) (MAP f t) (MAP g t) <=> ALL (\x. P (f x) (g x)) t [hyp];
    thus ALL2 (\x y. P x y) (MAP f (CONS h t)) (MAP g (CONS h t)) <=>
    ALL (\x. P (f x) (g x)) (CONS h t) by ASM_REWRITE_TAC [ALL; MAP; ALL2], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;

let FORALL_DOWNFROM = Miz3_inline.prove
 (`!n. ALL P (DOWNFROM n) <=> !k. k < n ==> P k`,
  ("@binding:Logic/fole.ml:189:4:FORALL_DOWNFROM:0", {miz|parameter P be num->bool;
forall n. ALL P (DOWNFROM n) <=> (forall k. k < n ==> P k)
proof
  ALL P (DOWNFROM 0) <=> (forall k. k < 0 ==> P k) [base] by ASM_REWRITE_TAC [DOWNFROM; ALL; LT];
  now [step]
    let n be num;
    assume ALL P (DOWNFROM n) <=> (forall k. k < n ==> P k) [hyp];
    thus ALL P (DOWNFROM (SUC n)) <=> (forall k. k < SUC n ==> P k) by (ASM_REWRITE_TAC [DOWNFROM; ALL; LT] THEN MESON_TAC []), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let MAP_INDEXED = Miz3_inline.prove
 (`!l:A list. MAP (\n. EL ((LENGTH l - 1) - n) l) (DOWNFROM (LENGTH l)) = l`,
  ("@binding:Logic/fole.ml:193:4:MAP_INDEXED:0", {miz|(!(l :(A)list).
 MAP (\n. EL (LENGTH l - 1 - n) l) (DOWNFROM (LENGTH l)) = l) [1]
proof
  MAP (\n. EL (LENGTH ([] :(A)list) - 1 - n) ([] :(A)list))
  (DOWNFROM (LENGTH ([] :(A)list))) =
  ([] :(A)list) [2] by REWRITE_TAC [MAP; LENGTH; DOWNFROM; EL];
  !h (t :(A)list).
      MAP (\n. EL (LENGTH (t :(A)list) - 1 - n) (t :(A)list))
      (DOWNFROM (LENGTH (t :(A)list))) =
      (t :(A)list)
      ==> MAP
          (\n.
               EL (LENGTH (CONS h (t :(A)list)) - 1 - n)
               (CONS h (t :(A)list)))
          (DOWNFROM (LENGTH (CONS h (t :(A)list)))) =
          CONS h (t :(A)list) [3]
  proof
    let h be A;
    let t be (A)list;
    assume MAP (\n. EL (LENGTH t - 1 - n) t) (DOWNFROM (LENGTH t)) = t [4];
    !k.
    k < LENGTH t
    ==> EL (SUC (LENGTH t) - 1 - k) (CONS h t) = EL (LENGTH t - 1 - k) t [5]
    proof
      let k be num;
      !n. k < n ==> EL (SUC n - 1 - k) (CONS h t) = EL (n - 1 - k) t [6]
        from exec_tactic "let lemma =\n  prove\n    ((parse_term \"!k n. k < n ==> (SUC n - 1 - k = SUC (n - 1 - k))\"),\n      (then_\n         (then_\n            (then_\n               (then_ (REPEAT GEN_TAC)\n                  (REWRITE_TAC [ARITH_RULE (parse_term \"SUC n - 1 = n\")]))\n               (REWRITE_TAC [LT_EXISTS])) STRIP_TAC)\n         (ASM_REWRITE_TAC\n            [ARITH_RULE (parse_term \"(m + SUC n) - 1 = m + n\"); ADD_SUB2]))) in\nMESON_TAC [EL; TL; lemma]";
    qed
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "LENGTH (t:A list)"), (parse_term "n:num"))),6;
    ALL
    (\x.
    (\n. EL (SUC (LENGTH t) - 1 - n) (CONS h t)) x =
    (\n. EL (LENGTH t - 1 - n) t) x)
    (DOWNFROM (LENGTH t)) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_DOWNFROM])),5;
    MAP (\n. EL (SUC (LENGTH t) - 1 - n) (CONS h t)) (DOWNFROM (LENGTH t)) =
    MAP (\n. EL (LENGTH t - 1 - n) t) (DOWNFROM (LENGTH t)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MAP_EQ),7;
    MAP (\n. EL (SUC (LENGTH t) - 1 - n) (CONS h t)) (DOWNFROM (LENGTH t)) = t [9]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])),4,8;
    CONS h
    (MAP (\n. EL (SUC (LENGTH t) - 1 - n) (CONS h t)) (DOWNFROM (LENGTH t))) =
    CONS h t [10] by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,9;
    CONS (EL (SUC (LENGTH t) - 1 - LENGTH t) (CONS h t))
    (MAP (\n. EL (SUC (LENGTH t) - 1 - n) (CONS h t)) (DOWNFROM (LENGTH t))) =
    CONS h t [11]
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
!(M:(?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool)) a f1 f2. (MAP
(termval M
(\n.
     if 2 * LENGTH l <= n
     then a
     else if EVEN n
          then f1 (EL (LENGTH l - 1 - n DIV 2) l)
          else f2 (EL (LENGTH l - 1 - n DIV 2) l)))
(MAP FST (Varpairs (LENGTH l))) =
MAP f1 l /\
MAP
(termval M
(\n.
     if 2 * LENGTH l <= n
     then a
     else if EVEN n
          then f1 (EL (LENGTH l - 1 - n DIV 2) l)
          else f2 (EL (LENGTH l - 1 - n DIV 2) l)))
(MAP SND (Varpairs (LENGTH l))) =
MAP f2 l)
proof
  let M be (?203402->bool)#(num->(?203402)list->?203402)#(num->(?203402)list->bool);
  let a be ?203402;
  let f1 f2 be ?203376->?203402;
  MAP (\x. f1 (EL (LENGTH l - 1 - x) l)) (DOWNFROM (LENGTH l)) = MAP f1 l /\
  MAP (\x. f2 (EL (LENGTH l - 1 - x) l)) (DOWNFROM (LENGTH l)) = MAP f2 l [sufficient6] by (ONCE_REWRITE_TAC [GSYM o_DEF] THEN REWRITE_TAC [MAP_o; MAP_INDEXED]);
  MAP (\x. if LENGTH l <= x then a else f1 (EL (LENGTH l - 1 - x) l))
  (DOWNFROM (LENGTH l)) =
  MAP f1 l /\
  MAP (\x. if LENGTH l <= x then a else f2 (EL (LENGTH l - 1 - x) l))
  (DOWNFROM (LENGTH l)) =
  MAP f2 l [sufficient5] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!L K. L <= K\\n           ==> (MAP (\\\\n. if K <= n then a else f n) (DOWNFROM L) =\\n                MAP f (DOWNFROM L))\"),\n      (then_\n         (then_\n            (then_\n               (then_ (then_ INDUCT_TAC (REWRITE_TAC [MAP; DOWNFROM]))\n                  GEN_TAC)\n               (DISCH_THEN\n                  ((o) MP_TAC\n                     (MATCH_MP\n                        (ARITH_RULE\n                           (parse_term \"SUC L <= K ==> L <= K /\\\\ ~(K <= L)\"))))))\n            (DISCH_THEN\n               (CONJUNCTS_THEN2 (ANTE_RES_THEN SUBST1_TAC) ASSUME_TAC)))\n         (ASM_REWRITE_TAC []))) in\nSIMP_TAC [lemma; LE_REFL]", sufficient6;
  MAP (\x. if LENGTH l <= x then a else f1 (EL (LENGTH l - 1 - x) l))
  (DOWNFROM (LENGTH l)) =
  MAP f1 l /\
  MAP
  (\x.
       if 2 * LENGTH l <= 2 * x + 1
       then a
       else f2 (EL (LENGTH l - 1 - x) l))
  (DOWNFROM (LENGTH l)) =
  MAP f2 l [sufficient4] by REWRITE_TAC [ARITH_RULE `2 * x <= 2 * y + 1 <=> x <= y`], sufficient5;
  MAP
  (\x.
       if LENGTH l <= x
       then a
       else if EVEN (2 * x)
            then f1 (EL (LENGTH l - 1 - (2 * x) DIV 2) l)
            else f2 (EL (LENGTH l - 1 - (2 * x) DIV 2) l))
  (DOWNFROM (LENGTH l)) =
  MAP f1 l /\
  MAP
  (\x.
       if 2 * LENGTH l <= 2 * x + 1
       then a
       else if EVEN (2 * x + 1)
            then f1 (EL (LENGTH l - 1 - (2 * x + 1) DIV 2) l)
            else f2 (EL (LENGTH l - 1 - (2 * x + 1) DIV 2) l))
  (DOWNFROM (LENGTH l)) =
  MAP f2 l [sufficient3] by REWRITE_TAC [EVEN_MULT; EVEN_ADD; MULT_DIV_LEMMA; ARITH], sufficient4;
  MAP
  (\x.
       if 2 * LENGTH l <= 2 * x
       then a
       else if EVEN (2 * x)
            then f1 (EL (LENGTH l - 1 - (2 * x) DIV 2) l)
            else f2 (EL (LENGTH l - 1 - (2 * x) DIV 2) l))
  (DOWNFROM (LENGTH l)) =
  MAP f1 l /\
  MAP
  (\x.
       if 2 * LENGTH l <= 2 * x + 1
       then a
       else if EVEN (2 * x + 1)
            then f1 (EL (LENGTH l - 1 - (2 * x + 1) DIV 2) l)
            else f2 (EL (LENGTH l - 1 - (2 * x + 1) DIV 2) l))
  (DOWNFROM (LENGTH l)) =
  MAP f2 l [sufficient2] by REWRITE_TAC [LE_MULT_LCANCEL; ARITH], sufficient3;
  MAP
  (termval M
  (\n.
       if 2 * LENGTH l <= n
       then a
       else if EVEN n
            then f1 (EL (LENGTH l - 1 - n DIV 2) l)
            else f2 (EL (LENGTH l - 1 - n DIV 2) l)))
  (MAP (\n. V (2 * n)) (DOWNFROM (LENGTH l))) =
  MAP f1 l /\
  MAP
  (termval M
  (\n.
       if 2 * LENGTH l <= n
       then a
       else if EVEN n
            then f1 (EL (LENGTH l - 1 - n DIV 2) l)
            else f2 (EL (LENGTH l - 1 - n DIV 2) l)))
  (MAP (\n. V (2 * n + 1)) (DOWNFROM (LENGTH l))) =
  MAP f2 l [sufficient] by REWRITE_TAC [GSYM MAP_o; o_DEF; termval], sufficient2;
qed by REWRITE_TAC [MAP_FST_VARPAIRS; MAP_SND_VARPAIRS], sufficient;
|miz}));;

let FORALL_TERMS_STRONG = Miz3_inline.prove
 (`!s t. terms (functions s) t <=> functions_term t SUBSET (functions s)`,
  ("@binding:Logic/fole.ml:241:4:FORALL_TERMS_STRONG:0", {miz|forall s t.
    terms (functions s) t <=> functions_term t SUBSET functions s
proof
  let s be form->bool;
  (forall v. terms (functions s) (V v)) /\
  (forall s' l.
       ALL
       (\t.
            terms (functions s) t <=> functions_term t SUBSET functions s)
       l
       ==> (terms (functions s) (Fn s' l) <=>
            (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
            functions s)) [sufficient2]
  proof
    thus forall v. terms (functions s) (V v)
    proof
      forall (v :num). exists x. (v :num) = x [sufficient14] by MESON_TAC [];
      forall v.
          (exists x. V v = V x) \/
          (exists f l.
               V v = Fn f l /\
               f,LENGTH l IN functions s /\
               ALL (terms (functions s)) l) [sufficient13] by REWRITE_TAC [term_INJ; term_DISTINCT], sufficient14;
    qed by ONCE_REWRITE_TAC [terms_CASES], sufficient13;
    thus forall s' l.
        ALL
        (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
        l
        ==> (terms (functions s) (Fn s' l) <=>
             (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
             functions s)
    proof
      now [sufficient3]
        let s' be num;
        let l be (term)list;
        assume ALL (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
        l [hyp];
        thus terms (functions s) (Fn s' l) <=>
        (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
        functions s
        proof
          ALL (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
          []
          ==> (ALL (terms (functions s)) [] <=>
               ALL (\x. functions_term x SUBSET functions s) []) [base] by REWRITE_TAC [ALL];
          now [step]
            let h be term;
            let t be (term)list;
            assume ALL (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
            t
            ==> (ALL (terms (functions s)) t <=>
                 ALL (\x. functions_term x SUBSET functions s) t) [hyp2];
            thus ALL (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
            (CONS h t)
            ==> (ALL (terms (functions s)) (CONS h t) <=>
                 ALL (\x. functions_term x SUBSET functions s) (CONS h t)) by (REWRITE_TAC [ALL] THEN ASM_MESON_TAC []), hyp2;
          end;
          forall l.
              ALL
              (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
              l
              ==> (ALL (terms (functions s)) l <=>
                   ALL (\x. functions_term x SUBSET functions s) l) [sufficient12] by LIST_INDUCT_TAC, base, step;
          ALL (\t. terms (functions s) t <=> functions_term t SUBSET functions s)
          l
          ==> (ALL (terms (functions s)) l <=>
               ALL (\x. functions_term x SUBSET functions s) l) [sufficient11] by SPEC_TAC (`l:term list`, `l:term list`), sufficient12;
          ALL (terms (functions s)) l <=>
          ALL (\x. functions_term x SUBSET functions s) l [sufficient10] by MATCH_MP_TAC, sufficient11, hyp;
          ALL (terms (functions s)) l <=>
          ALL (\x. x SUBSET functions s) (MAP functions_term l) [sufficient9] by REWRITE_TAC [ALL_MAP; o_DEF], sufficient10;
          ALL (terms (functions s)) l <=>
          LIST_UNION (MAP functions_term l) SUBSET functions s [sufficient8] by exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"s UNION t SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. LIST_UNION l SUBSET s <=> ALL (\\\\x. x SUBSET s) l\"),\n      (then_\n         (then_\n            (then_ LIST_INDUCT_TAC\n               (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n            (REPEAT STRIP_TAC)) (ASM_REWRITE_TAC [lemma1]))) in\nREWRITE_TAC [lemma2]", hyp, sufficient9;
          s',LENGTH l IN functions s /\ ALL (terms (functions s)) l <=>
          s',LENGTH l IN functions s /\
          LIST_UNION (MAP functions_term l) SUBSET functions s [sufficient7] by AP_TERM_TAC, sufficient8;
          (exists f.
               s' = f /\
               (exists l'.
                    l = l' /\
                    f,LENGTH l' IN functions s /\
                    ALL (terms (functions s)) l')) <=>
          (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          functions s [sufficient6] by exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"(a INSERT b) SUBSET s <=> a IN s /\\\\ b SUBSET s\"),\n      (SET_TAC [])) in\nREWRITE_TAC [UNWIND_THM1; lemma0]", hyp, sufficient7;
          (exists f l'.
               (s' = f /\ l = l') /\
               f,LENGTH l' IN functions s /\
               ALL (terms (functions s)) l') <=>
          (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          functions s [sufficient5] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient6;
          (exists x. Fn s' l = V x) \/
          (exists f l'.
               Fn s' l = Fn f l' /\
               f,LENGTH l' IN functions s /\
               ALL (terms (functions s)) l') <=>
          (s',LENGTH l) INSERT LIST_UNION (MAP functions_term l) SUBSET
          functions s [sufficient4] by REWRITE_TAC [term_INJ; term_DISTINCT], sufficient5;
        qed by ONCE_REWRITE_TAC [terms_CASES], sufficient4;
      end;
    qed by REPEAT STRIP_TAC, sufficient3;
  end;
  (forall v.
       terms (functions s) (V v) <=>
       functions_term (V v) SUBSET functions s) /\
  (forall s' l.
       ALL
       (\t.
            terms (functions s) t <=> functions_term t SUBSET functions s)
       l
       ==> (terms (functions s) (Fn s' l) <=>
            functions_term (Fn s' l) SUBSET functions s)) [sufficient] by REWRITE_TAC [EMPTY_SUBSET; functions_term], sufficient2;
qed by MATCH_MP_TAC term_INDUCT, sufficient;
|miz}));;

let FORALL_TERMS_RAW = Miz3_inline.prove
 (`!s t. terms (functions s) t ==> functions_term t SUBSET (functions s)`,
  ("@binding:Logic/fole.ml:268:4:FORALL_TERMS_RAW:0", {miz|forall s t.
    terms (functions s) t ==> functions_term t SUBSET functions s by REWRITE_TAC [FORALL_TERMS_STRONG];
|miz}));;

let FORALL_TERMS_INDEXED = Miz3_inline.prove
 (`!l n. ALL (terms (functions s)) l /\ n < LENGTH l
         ==> functions_term (EL n l) SUBSET functions s`,
  ("@binding:Logic/fole.ml:272:4:FORALL_TERMS_INDEXED:0", {miz|parameter s be form->bool;
forall l n.
    ALL (terms (functions s)) l /\ n < LENGTH l
    ==> functions_term (EL n l) SUBSET functions s
proof
  forall n.
      ALL (terms (functions s)) ([] :(term)list) /\
      n < LENGTH ([] :(term)list)
      ==> functions_term (EL n ([] :(term)list)) SUBSET functions s [base] by REWRITE_TAC [ALL; LENGTH; CONJUNCT1 LT];
  now [step]
    let h be term;
    let t be (term)list;
    assume forall n.
        ALL (terms (functions s)) t /\ n < LENGTH t
        ==> functions_term (EL n t) SUBSET functions s [hyp];
    thus forall n.
        ALL (terms (functions s)) (CONS h t) /\ n < LENGTH (CONS h t)
        ==> functions_term (EL n (CONS h t)) SUBSET functions s
    proof
      (terms (functions s) h /\ ALL (terms (functions s)) t) /\
      0 < SUC (LENGTH t)
      ==> functions_term (EL 0 (CONS h t)) SUBSET functions s [base2] by (REWRITE_TAC [LT_SUC; LT_0; EL; HD] THEN MESON_TAC [FORALL_TERMS_RAW]), hyp;
      now [step2]
        let n be num;
        assume (terms (functions s) h /\ ALL (terms (functions s)) t) /\
        n < SUC (LENGTH t)
        ==> functions_term (EL n (CONS h t)) SUBSET functions s [hyp2];
        thus (terms (functions s) h /\ ALL (terms (functions s)) t) /\
        SUC n < SUC (LENGTH t)
        ==> functions_term (EL (SUC n) (CONS h t)) SUBSET functions s
        proof
          (terms (functions s) h /\ ALL (terms (functions s)) t) /\ n < LENGTH t
          ==> functions_term (EL n (TL (CONS h t))) SUBSET functions s [sufficient2] by (REWRITE_TAC [TL] THEN ASM_MESON_TAC []), hyp, hyp2;
        qed by REWRITE_TAC [LT_SUC; LT_0; EL; HD], sufficient2;
      end;
      forall n.
          (terms (functions s) h /\ ALL (terms (functions s)) t) /\
          n < SUC (LENGTH t)
          ==> functions_term (EL n (CONS h t)) SUBSET functions s [sufficient] by INDUCT_TAC, base2, step2;
    qed by REWRITE_TAC [ALL; LENGTH; CONJUNCT1 LT], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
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
 interpretation (language s) M /\
 ~(Dom M = {}) /\
 normal (functions s) M /\
 M satisfies s) =
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 interpretation (language s) M /\
 ~(Dom M = {}) /\
 M satisfies s UNION Eqaxioms (language s)) [1]
proof
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   M satisfies s
   ==> normal (functions s) M
   ==> ~(Dom M = {})
   ==> interpretation (language s) M
   ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        interpretation (language s) M /\
        ~(Dom M = {}) /\
        M satisfies s /\
        M satisfies {!! 0 (V 0 === V 0)} /\
        M satisfies
        {!! 0
         (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
        M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
        M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)})) [2]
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
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [holds; IN; terms_RULES; VALUATION_VALMOD]),6,5,14,13,12,11;
      holds M v (!! 0 (V 0 === V 0)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [normal])),6,5,4,3,9,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,9,8,15;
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
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; IN]),6,5,23,22,21,20,24;
      holds M v
      (!! 0
      (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [normal])),6,5,4,3,18,17,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,18,17,25;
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
              ALL (terms (functions s)) (MAP FST (Varpairs 0)) [43]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42;
              !n.
                  ALL (terms (functions s)) (MAP FST (Varpairs n))
                  ==> ALL (terms (functions s))
                      (MAP FST (Varpairs (SUC n))) [44]
              proof
                let n be num;
                assume ALL (terms (functions s)) (MAP FST (Varpairs n)) [45];
                terms (functions s) (V (2 * n)) [46]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),39,38,37,36,35,34,42,45;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42,45,46;
              !n. ALL (terms (functions s)) (MAP FST (Varpairs n)) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,43,44;
              ALL (terms (functions s)) (MAP FST (Varpairs (SND fa))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,47;
              FST fa,LENGTH (MAP FST (Varpairs (SND fa))) IN
              functions s /\
              ALL (terms (functions s)) (MAP FST (Varpairs (SND fa))) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP; LENGTH_VARPAIRS]),39,38,37,36,35,34,42,48;
              terms (functions s)
              (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES))),39,38,37,36,35,34,42,49;
              ALL (terms (functions s)) (MAP SND (Varpairs 0)) [51]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42;
              !n.
                  ALL (terms (functions s)) (MAP SND (Varpairs n))
                  ==> ALL (terms (functions s))
                      (MAP SND (Varpairs (SUC n))) [52]
              proof
                let n be num;
                assume ALL (terms (functions s)) (MAP SND (Varpairs n)) [53];
                terms (functions s) (V (2 * n + 1)) [54]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [terms_RULES]),39,38,37,36,35,34,42,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ALL; Varpairs_DEF; MAP]),39,38,37,36,35,34,42,53,54;
              !n. ALL (terms (functions s)) (MAP SND (Varpairs n)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,51,52;
              ALL (terms (functions s)) (MAP SND (Varpairs (SND fa))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,55;
              FST fa,LENGTH (MAP SND (Varpairs (SND fa))) IN
              functions s /\
              ALL (terms (functions s)) (MAP SND (Varpairs (SND fa))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP; LENGTH_VARPAIRS]),39,38,37,36,35,34,42,56;
              terms (functions s)
              (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 (SPEC_ALL terms_RULES))),39,38,37,36,35,34,42,57;
              terms (functions s)
              (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) /\
              terms (functions s)
              (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),39,38,37,36,35,34,42,50,58;
              valuation M v /\
              Fn (FST fa) (MAP FST (Varpairs (SND fa))) IN
              terms (functions s) /\
              Fn (FST fa) (MAP SND (Varpairs (SND fa))) IN
              terms (functions s) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN]),39,38,37,36,35,34,42,59;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs 0)
              ==> MAP (termval M v o FST) (Varpairs 0) =
                  MAP (termval M v o SND) (Varpairs 0) [61]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),39,38,37,36,35,34,42;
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
                    (MAP (termval M v o SND) (Varpairs n)) [64]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [terms_RULES; IN]),39,38,37,36,35,34,42,63;
                (holds M v o (\(s,t). s === t))
                (V (2 * n),V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS
                    ((termval M v o FST) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS
                    ((termval M v o SND) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [65]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),39,38,37,36,35,34,42,63,64;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),39,38,37,36,35,34,42,63,65;
              !n.
                  ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                  ==> MAP (termval M v o FST) (Varpairs n) =
                      MAP (termval M v o SND) (Varpairs n) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),39,38,37,36,35,34,42,61,62;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> MAP (termval M v o FST) (Varpairs (SND fa)) =
                  MAP (termval M v o SND) (Varpairs (SND fa)) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(fa:num#num)"), (parse_term "n:num"))),39,38,37,36,35,34,42,66;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> Fun M (FST fa)
                  (MAP (termval M v o FST) (Varpairs (SND fa))) =
                  Fun M (FST fa)
                  (MAP (termval M v o SND) (Varpairs (SND fa))) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ AP_TERM_TAC (MP_TAC th))),39,38,37,36,35,34,42,67;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> Fun M (FST fa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND fa)))) =
                  Fun M (FST fa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND fa)))) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),39,38,37,36,35,34,42,68;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND fa))
              ==> termval M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) =
                  termval M v
                  (Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),39,38,37,36,35,34,42,69;
              holds M v
              (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
               Fn (FST fa) (MAP SND (Varpairs (SND fa)))) =
              termval M v (Fn (FST fa) (MAP FST (Varpairs (SND fa)))) =
              termval M v (Fn (FST fa) (MAP SND (Varpairs (SND fa))))
              ==> ALL (holds M v o (\(s,t). s === t))
                  (Varpairs (SND fa))
              ==> holds M v
                  (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),39,38,37,36,35,34,42,70;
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
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (W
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
                   Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),39,38,37,36,35,34,42,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ANDS]),39,38,37,36,35,34,42,74;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),39,38,37,36,35,34,41;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),39,38,37,36,35,34,40;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                True)
            ==> holds M v
                (Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [75]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [language; normal])),6,5,4,3,32,31,33;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                 True -->
                 Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa)))) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds]),6,5,4,3,32,31,75;
        !v.
            valuation M v
            ==> holds M v
                (uclose
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND fa)))
                 True -->
                 Fn (FST fa) (MAP FST (Varpairs (SND fa))) ===
                 Fn (FST fa) (MAP SND (Varpairs (SND fa))))) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_UCLOSE_ALL),6,5,4,3,32,31,76;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [Eqaxiom_Func]),6,5,4,3,32,31,77;
      !v. valuation M v ==> holds M v (Eqaxiom_Func fa) [78]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST_ALL_TAC (SYM (ISPEC (parse_term "fa:num#num") PAIR))),6,5,4,3,28,27,30;
      valuation M v ==> holds M v (Eqaxiom_Func fa) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,28,27,78;
      holds M v (Eqaxiom_Func fa) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M (v:num->A)")),6,5,4,3,29,28,27,79;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,29,28,27,80;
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
                  MAP (termval M v o SND) (Varpairs 0) [98]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),94,93,92,91,90,89,97;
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
                    (MAP (termval M v o SND) (Varpairs n)) [101]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [terms_RULES; IN]),94,93,92,91,90,89,97,100;
                (holds M v o (\(s,t). s === t))
                (V (2 * n),V (2 * n + 1)) /\
                ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                ==> CONS
                    ((termval M v o FST) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o FST) (Varpairs n)) =
                    CONS
                    ((termval M v o SND) (V (2 * n),V (2 * n + 1)))
                    (MAP (termval M v o SND) (Varpairs n)) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),94,93,92,91,90,89,97,100,101;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Varpairs_DEF; ALL; MAP]),94,93,92,91,90,89,97,100,102;
              !n.
                  ALL (holds M v o (\(s,t). s === t)) (Varpairs n)
                  ==> MAP (termval M v o FST) (Varpairs n) =
                      MAP (termval M v o SND) (Varpairs n) [103]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),94,93,92,91,90,89,97,98,99;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> MAP (termval M v o FST) (Varpairs (SND pa)) =
                  MAP (termval M v o SND) (Varpairs (SND pa)) [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "SND(pa:num#num)"), (parse_term "n:num"))),94,93,92,91,90,89,97,103;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> Pred M (FST pa)
                  (MAP (termval M v o FST) (Varpairs (SND pa))) =
                  Pred M (FST pa)
                  (MAP (termval M v o SND) (Varpairs (SND pa))) [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ AP_TERM_TAC (MP_TAC th))),94,93,92,91,90,89,97,104;
              ALL (holds M v o (\(s,t). s === t)) (Varpairs (SND pa))
              ==> Pred M (FST pa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                  Pred M (FST pa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [106]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MAP_o]),94,93,92,91,90,89,97,105;
              ALL (holds M v)
              (MAP (\(s,t). s === t) (Varpairs (SND pa)))
              ==> Pred M (FST pa)
                  (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                  Pred M (FST pa)
                  (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),94,93,92,91,90,89,97,106;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS_ANDS]),94,93,92,91,90,89,97,107;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),94,93,92,91,90,89,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_TAC),94,93,92,91,90,89,95;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                True)
            ==> Pred M (FST pa)
                (MAP (termval M v) (MAP FST (Varpairs (SND pa)))) =
                Pred M (FST pa)
                (MAP (termval M v) (MAP SND (Varpairs (SND pa)))) [108]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [language; normal])),6,5,4,3,87,86,88;
        !v.
            valuation M v
            ==> holds M v
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                 True -->
                 (Atom (FST pa) (MAP FST (Varpairs (SND pa))) <->
                  Atom (FST pa) (MAP SND (Varpairs (SND pa))))) [109]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS]),6,5,4,3,87,86,108;
        !v.
            valuation M v
            ==> holds M v
                (uclose
                (ITLIST (&&)
                 (MAP (\(s,t). s === t) (Varpairs (SND pa)))
                 True -->
                 (Atom (FST pa) (MAP FST (Varpairs (SND pa))) <->
                  Atom (FST pa) (MAP SND (Varpairs (SND pa)))))) [110]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_UCLOSE_ALL),6,5,4,3,87,86,109;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [Eqaxiom_Pred]),6,5,4,3,87,86,110;
      !v. valuation M v ==> holds M v (Eqaxiom_Pred pa) [111]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SUBST_ALL_TAC (SYM (ISPEC (parse_term "pa:num#num") PAIR))),6,5,4,3,83,82,85;
      valuation M v ==> holds M v (Eqaxiom_Pred pa) [112]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,83,82,111;
      holds M v (Eqaxiom_Pred pa) [113]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M (v:num->A)")),6,5,4,3,84,83,82,112;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,84,83,82,113;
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
    ==> holds M v p) [114]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT STRIP_TAC),6,5,4,3,7,16,26,81;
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
    ==> holds M v p) [115]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]),6,5,4,3,114;
    M satisfies {!! 0 (V 0 === V 0)} /\
    M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
    M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)} [116]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),6,5,4,3,115;
    interpretation (language s) M /\
    ~(Dom M = {}) /\
    M satisfies s /\
    M satisfies {!! 0 (V 0 === V 0)} /\
    M satisfies
    {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
    M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
    M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)} [117]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,116;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M:(A->bool)#(num->A list->A)#(num->A list->bool)")),6,5,4,3,117;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   interpretation (language s) M /\
   ~(Dom M = {}) /\
   normal (functions s) M /\
   M satisfies s)
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s) M /\
       ~(Dom M = {}) /\
       M satisfies s /\
       M satisfies {!! 0 (V 0 === V 0)} /\
       M satisfies
       {!! 0
        (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
       M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
       M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)}) [118]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)}
   ==> M satisfies {Eqaxiom_Func fa | fa IN FST (language s)}
   ==> M satisfies
       {!! 0
        (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
   ==> M satisfies {!! 0 (V 0 === V 0)}
   ==> M satisfies s
   ==> ~(Dom M = {})
   ==> interpretation (language s) M
   ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        interpretation (language s) M /\
        ~(Dom M = {}) /\
        normal (functions s) M /\
        M satisfies s)) [119]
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
    interpretation (language s) M /\
    ~(Dom M = {}) /\
    normal (functions s) M /\
    M satisfies s) [127]
    proof
      let equiv be A->A->bool;
      assume (\a b. a IN Dom M /\ b IN Dom M /\ Pred M 0 [a; b]) =
             equiv [128];
      !canonize.
          (\a. @b. equiv a b) = canonize
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language s) M /\
               ~(Dom M = {}) /\
               normal (functions s) M /\
               M satisfies s) [129]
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
                 interpretation (language s) M /\
                 ~(Dom M = {}) /\
                 normal (functions s) M /\
                 M satisfies s) [131]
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
              ==> Pred M 0 [a; a]) [136]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MAP; termval; valmod]),126,125,124,122,121,120,128,130,132,135;
              ((!a'.
                   a' IN Dom M
                   ==> Pred M 0
                       (MAP (termval M (valmod (0,a') (\x. a)))
                       [V 0; V 0]))
              ==> Pred M 0 [a; a]) [137]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),126,125,124,122,121,120,128,130,132,135,136;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,122,121,120,128,130,132,135,137;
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
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,122,121,120,128,130,132,139;
            (a IN Dom M
             ==> (!a'.
                      a' IN Dom M
                      ==> Pred M 0
                          (MAP (termval M (valmod (0,a') (\x. a)))
                          [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [140]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "a:A IN Dom(M)")),126,125,124,122,121,120,128,130,132,134,138;
            (a IN Dom M /\
             !! 0 (Atom 0 [V 0; V 0]) = !! 0 (Atom 0 [V 0; V 0])
             ==> (!a'.
                      a' IN Dom M
                      ==> Pred M 0
                          (MAP (termval M (valmod (0,a') (\x. a)))
                          [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,122,121,120,128,130,132,140;
            (!p.
                 a IN Dom M /\ p = !! 0 (Atom 0 [V 0; V 0])
                 ==> (!a'.
                          a' IN Dom M
                          ==> Pred M 0
                              (MAP (termval M (valmod (0,a') (\x. a)))
                              [V 0; V 0])))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [142]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "!!0 (Atom 0 [V 0; V 0])")))),126,125,124,122,121,120,128,130,132,141;
            (!p.
                 a IN Dom M /\ p = !! 0 (V 0 === V 0)
                 ==> (!a'.
                          a' IN Dom M
                          ==> holds M (valmod (0,a') (\x. a))
                              (V 0 === V 0)))
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [143]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; holds]),126,125,124,122,121,120,128,130,132,142;
            (!p.
                 a IN Dom M /\ p = !! 0 (V 0 === V 0)
                 ==> holds M (\x. a) p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [144]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [holds]),126,125,124,122,121,120,128,130,132,143;
            (!p.
                 valuation M (\x. a) /\ p = !! 0 (V 0 === V 0)
                 ==> holds M (\x. a) p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [145]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,122,121,120,128,130,132,144;
            (!v p.
                 valuation M v /\ p = !! 0 (V 0 === V 0)
                 ==> holds M v p)
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [146]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:num. a:A")))),126,125,124,122,121,120,128,130,132,145;
            M satisfies {!! 0 (V 0 === V 0)}
            ==> (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
                (a IN Dom M) [147]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,122,121,120,128,130,132,146;
            (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) =
            (a IN Dom M) [148]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies { (!!0 (V 0 === V 0)) }")),126,125,124,123,122,121,120,128,130,132,147;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,148;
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
              (?b. equiv a b) = (a IN Dom M) [152]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV SELECT_CONV)),126,125,124,123,122,121,120,128,130,132,150,152;
            !a. equiv a (canonize a) = (a IN Dom M) [153]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,125,124,123,122,121,120,128,130,132,150,151;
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
                    ==> Pred M 0 [a; c]) [164]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162;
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
                    ==> Pred M 0 [a; c]) [165]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; valmod; Equal_DEF; MAP; termval; ARITH_EQ]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,164;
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
                    ==> Pred M 0 [a; c]) [166]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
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
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [167]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [VALUATION_VALMOD; valuation]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,166;
                    ((!v p.
                         valuation M v /\
                         p =
                         !! 0
                         (!! 1
                         (!! 2
                         (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))
                         ==> holds M v p)
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [168]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "valmod (0,a) (valmod (1,b) (\\n. c:A))")))),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,167;
                    (M satisfies
                    {!! 0
                     (!! 1
                     (!! 2
                     (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))}
                    ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [169]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,121,120,128,130,132,150,155,160,159,158,163,162,168;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies\n                 { (!!0 (!!1 (!!2\n                      (V 0 === V 1 --> (V 2 === V 1 --> V 0 === V 2))))) }")),126,125,124,123,122,121,120,128,130,132,150,155,160,159,158,163,162,169;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,160,159,158,161;
                (a IN Dom M /\ b IN Dom M /\ Pred M 0 [a; b]
                ==> c IN Dom M /\ b IN Dom M /\ Pred M 0 [c; b]
                ==> a IN Dom M /\ c IN Dom M /\ Pred M 0 [a; c]) [170]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,157;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,170;
              !a b c. equiv a b ==> equiv c b ==> equiv a c [171]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,156;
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
                !a b. equiv a b ==> equiv b a [174]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173;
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
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178;
                    (\b. equiv a b) = (\b'. equiv b b') [180]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,179;
                    (@b. equiv a b) = (@b'. equiv b b') [181]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,180;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,178,181;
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
                      ==> Pred M 0 [a; a]) [186]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),126,124,122,121,120,128,130,132,150,155,173,176,183,185,185;
                      (holds M (\n. a) (!! 0 (V 0 === V 0))
                      ==> Pred M 0 [a; a]) [187]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; Equal_DEF; MAP; termval; valmod]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,186;
                      ((valuation M (\n. a) /\
                       !! 0 (V 0 === V 0) = !! 0 (V 0 === V 0)
                       ==> holds M (\n. a) (!! 0 (V 0 === V 0)))
                      ==> Pred M 0 [a; a]) [188]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,187;
                      ((!v p.
                           valuation M v /\ p = !! 0 (V 0 === V 0)
                           ==> holds M v p)
                      ==> Pred M 0 [a; a]) [189]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "\\n:num. a:A"; parse_term "!! 0 (V 0 === V 0)"]))),126,124,122,121,120,128,130,132,150,155,173,176,183,185,188;
                      (M satisfies {!! 0 (V 0 === V 0)}
                      ==> Pred M 0 [a; a]) [190]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,124,122,121,120,128,130,132,150,155,173,176,183,185,189;
                      (Pred M 0 [a; a]) [191]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies\n               { (!!0 (V 0 === V 0)) }")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,190;
                      (a IN Dom M /\ a IN Dom M /\ Pred M 0 [a; a]) [192]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,191;
                      equiv a a [193]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,192;
                      ?b. equiv a b [194]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,193;
                      equiv a (@b. equiv a b) [195]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,194;
                      equiv a (canonize a) [196]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,195;
                      canonize a IN Dom M /\
                      canonize a = canonize (canonize a) [197]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "(equiv:A->A->bool) a (canonize a)")
  (fun th -> ASM_MESON_TAC [th])),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,196;
                      canonize a IN {a | a IN Dom M /\ a = canonize a} [198]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,197;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(canonize:A->A) a")),126,124,123,122,121,120,128,130,132,150,155,173,176,183,185,198;
                    (?x. x IN Dom M)
                    ==> (?x. x IN {a | a IN Dom M /\ a = canonize a}) [199]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "a:A"))),126,124,123,122,121,120,128,130,132,150,155,173,176,183,184;
                    ~(Dom M = {})
                    ==> ~({a | a IN Dom M /\ a = canonize a} = {}) [200]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; NOT_FORALL_THM]),126,124,123,122,121,120,128,130,132,150,155,173,176,183,199;
                    ~({a | a IN Dom M /\ a = canonize a} = {}) [201]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(Dom M :A->bool = EMPTY)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,200;
                    ~(Dom
                      ({a | a IN Dom M /\ a = canonize a},
                       (\f l. canonize (Fun M f l)),
                       Pred M) =
                      {}) [202]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,201;
                    ~(Dom M' = {}) [203]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,202;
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
                            ==> x IN Dom M [209]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207;
                        !x.
                            MEM x l /\
                            (\x.
                                 x IN
                                 {a | a IN Dom M /\ a = canonize a})
                            x
                            ==> (\x. x IN Dom M) x [210]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,209;
                        ?P.
                            (!x. MEM x l /\ P x ==> (\x. x IN Dom M) x) /\
                            ALL P l [211]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,210;
                        ALL (\x. x IN Dom M) l [212]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,211;
                        f,LENGTH l IN functions s /\
                        ALL (\x. x IN Dom M) l [213]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,212;
                        Fun M f l IN Dom M [214]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,213;
                        equiv (Fun M f l) (canonize (Fun M f l)) [215]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,214;
                        canonize (Fun M f l) IN Dom M /\
                        canonize (Fun M f l) =
                        canonize (canonize (Fun M f l)) [216]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "(equiv:A->A->bool) (Fun M f l) (canonize (Fun M f l))")
  (fun th -> ASM_MESON_TAC [th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,215;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,208,207,216;
                      !f l.
                          f,LENGTH l IN functions s /\
                          ALL
                          (\x. x IN {a | a IN Dom M /\ a = canonize a})
                          l
                          ==> canonize (Fun M f l) IN
                              {a | a IN Dom M /\ a = canonize a} [217]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,206;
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
                               Pred M) [218]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Fun_DEF; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,217;
                      !f l.
                          f,LENGTH l IN functions s /\
                          ALL (\x. x IN Dom M') l
                          ==> Fun M' f l IN Dom M' [219]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,218;
                      interpretation (language s) M' [220]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [interpretation; language]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,219;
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
                                qed by ACCEPT_TAC,231;
                                terms (functions s) (Fn f l) [246]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,230;
                                functions_term (Fn f l) SUBSET
                                functions s [247]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,246;
                                interpretation
                                (functions s,predicates s)
                                M
                                ==> interpretation
                                    (functions_term (Fn f l),
                                     functions s)
                                    M [248]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,247;
                                interpretation (language s) M
                                ==> interpretation
                                    (functions_term (Fn f l),
                                     functions s)
                                    M [249]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,248;
                                interpretation
                                (functions_term (Fn f l),functions s)
                                M [250]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                   (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,249;
                                interpretation
                                (functions_term (Fn f l),functions s)
                                M /\
                                valuation M v [251]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,250;
                                ?any.
                                    interpretation
                                    (functions_term (Fn f l),any)
                                    M /\
                                    valuation M v [252]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,251;
                                termval M v (Fn f l) IN Dom M [253]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,252;
                                Fun M f (MAP (termval M v) l) IN Dom M [254]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 termval)]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,253;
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
                                                                tt [278]
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ALL; MEM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276;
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
                                                                  tt [281]
                                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,280;
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL; MEM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,280,281;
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
                                                                tt [282]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (LIST_INDUCT_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,278,279;
                                                            ALL
                                                            (terms fns)
                                                            l'
                                                            ==> MEM tt
                                                                l'
                                                            ==> terms
                                                                fns
                                                                tt [283]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "l':term list"), (parse_term "ll:term list"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,276,282;
                                                            MEM tt l'
                                                            ==> terms
                                                                fns
                                                                tt [284]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "ALL (terms fns) l'")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,276,283;
                                                            terms fns
                                                            tt [285]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "MEM (tt:term) l'")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,277,276,284;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,277,276,285;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,275;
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
                                                                fns [286]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "tt:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,274;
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
                                                                x [287]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,286;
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
                                                        l' [288]
                                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,287;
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
                                                            ALL P l' [289]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "\\u. !fns. terms fns u ==> functions_term u SUBSET fns")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,288;
                                                        ALL
                                                        ((\x.
                                                              x SUBSET
                                                              fns) o
                                                         functions_term)
                                                        l' [290]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,289;
                                                        ALL
                                                        (\x.
                                                             x SUBSET
                                                             fns)
                                                        (MAP
                                                         functions_term
                                                        l') [291]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,290;
                                                        LIST_UNION
                                                        (MAP
                                                         functions_term
                                                        l') SUBSET
                                                        fns [292]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma0 =\n  prove\n    ((parse_term \"a SUBSET s /\\\\ b SUBSET s ==> (a UNION b) SUBSET s\"),\n      (SET_TAC [])) in\nlet lemma2 =\n  prove\n    ((parse_term \"!l. ALL (\\\\x. x SUBSET s) l ==> LIST_UNION l SUBSET s\"),\n      (then_\n         (then_\n            (then_\n               (then_ LIST_INDUCT_TAC\n                  (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n               (REPEAT STRIP_TAC)) (MATCH_MP_TAC lemma0)) (ASM_MESON_TAC []))) in\nMATCH_MP_TAC lemma2"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,291;
                                                        s',LENGTH l' IN
                                                        fns /\
                                                        LIST_UNION
                                                        (MAP
                                                         functions_term
                                                        l') SUBSET
                                                        fns [293]
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,292;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"a IN s /\\\\ b SUBSET s ==> (a INSERT b) SUBSET s\"),\n      (SET_TAC [])) in\nMATCH_MP_TAC lemma1"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,273,272,293;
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
                                                          fns [294]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,271;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,294;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,270;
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
                                                      fns [295]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,269;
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
                                                      fns [296]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,295;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [terms_CASES]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,296;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,267,268;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,266;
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
                                                             fns) [297]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,265;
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
                                                              fns)) [298]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions_term; EMPTY_SUBSET]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,297;
                                            !u fns.
                                                terms fns u
                                                ==> functions_term u SUBSET
                                                    fns [299]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,298;
                                            !fns.
                                                terms fns u
                                                ==> functions_term u SUBSET
                                                    fns [300]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "u:term"), (parse_term "u:term"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,299;
                                            terms (functions s) u
                                            ==> functions_term u SUBSET
                                                functions s [301]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "functions s"), (parse_term "fns:num#num->bool"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,300;
                                            functions_term u SUBSET
                                            functions s [302]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "terms (functions s) u")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,301;
                                            interpretation
                                            (functions s,predicates s)
                                            M'
                                            ==> interpretation
                                                (functions_term u,ppp)
                                                M' [303]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,302;
                                            interpretation (language s)
                                            M'
                                            ==> interpretation
                                                (functions_term u,ppp)
                                                M' [304]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,225,229,259,258,263,262,303;
                                            interpretation
                                            (functions_term u,ppp)
                                            M' [305]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                 (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,304;
                                            !x.
                                                canonize (v x) IN
                                                Dom M' [306]
                                            proof
                                              let x be num;
                                              canonize (v x) IN Dom M /\
                                              canonize (v x) =
                                              canonize (canonize (v x)) [307]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262;
                                              canonize (v x) IN
                                              {a | a IN Dom M /\
                                                   a = canonize a} [308]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,307;
                                              canonize (v x) IN
                                              Dom
                                              ({a | a IN Dom M /\
                                                    a = canonize a},
                                               (\f l.
                                                    canonize
                                                    (Fun M f l)),
                                               Pred M) [309]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,308;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,309;
                                            valuation M' (canonize o v) [310]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,306;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,305,310;
                                          ?any.
                                              interpretation
                                              (functions_term u,any)
                                              M' /\
                                              valuation M'
                                              (canonize o v) [311]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,264;
                                          termval M' (canonize o v) u IN
                                          Dom M' [312]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,311;
                                          termval M' (canonize o v) u IN
                                          Dom M /\
                                          termval M' (canonize o v) u =
                                          canonize
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [313]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262;
                                          {a | a IN Dom M /\
                                               a = canonize a}
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [314]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,313;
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
                                              u) [315]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,314;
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
                                              u) [316]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,315;
                                          Dom M'
                                          (termval M' (canonize o v) u)
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [317]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,316;
                                          termval M' (canonize o v) u IN
                                          Dom M'
                                          ==> Dom M
                                              (termval M'
                                               (canonize o v)
                                              u) [318]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,317;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(termval M' ((canonize:A->A) o v) u) IN (Dom M')")
  MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,263,262,312,318;
                                        MEM u l /\
                                        terms (functions s) u
                                        ==> Dom M
                                            (termval M' (canonize o v)
                                            u) [319]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,261;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,319;
                                      !x.
                                          MEM x l /\
                                          terms (functions s) x
                                          ==> ((\x. Dom M x) o
                                               termval M'
                                               (canonize o v))
                                              x [320]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,260;
                                      ?P.
                                          (!x.
                                               MEM x l /\ P x
                                               ==> ((\x. Dom M x) o
                                                    termval M'
                                                    (canonize o v))
                                                   x) /\
                                          ALL P l [321]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     thenl_ (then_ (EXISTS_TAC (lhand (concl th))) CONJ_TAC)
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,320;
                                      ALL
                                      ((\x. Dom M x) o
                                       termval M' (canonize o v))
                                      l [322]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,321;
                                      ALL (\x. Dom M x)
                                      (MAP (termval M' (canonize o v))
                                      l) [323]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,322;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,259,258,323;
                                    functions s (f,LENGTH l) /\
                                    ALL (terms (functions s)) l
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [324]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,257;
                                    f,LENGTH l IN functions s /\
                                    ALL (terms (functions s)) l
                                    ==> functions s (f,LENGTH l) /\
                                        ALL (\x. Dom M x)
                                        (MAP
                                         (termval M' (canonize o v))
                                        l) [325]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,324;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,325;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,256;
                                (?f' l'.
                                     (f = f' /\ l = l') /\
                                     f',LENGTH l' IN functions s /\
                                     ALL (terms (functions s)) l')
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [326]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,255;
                                (?x. Fn f l = V x) \/
                                (?f' l'.
                                     Fn f l = Fn f' l' /\
                                     f',LENGTH l' IN functions s /\
                                     ALL (terms (functions s)) l')
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [327]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,326;
                                terms (functions s) (Fn f l)
                                ==> functions s (f,LENGTH l) /\
                                    ALL (\x. Dom M x)
                                    (MAP (termval M' (canonize o v)) l) [328]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [terms_CASES]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,327;
                                Fn f l IN terms (functions s)
                                ==> f,
                                    LENGTH
                                    (MAP (termval M' (canonize o v)) l) IN
                                    functions s /\
                                    ALL (\x. x IN Dom M)
                                    (MAP (termval M' (canonize o v)) l) [329]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; LENGTH_MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,328;
                                f,
                                LENGTH
                                (MAP (termval M' (canonize o v)) l) IN
                                functions s /\
                                ALL (\x. x IN Dom M)
                                (MAP (termval M' (canonize o v)) l) [330]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn f l IN terms (functions s)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,329;
                                Fun M f
                                (MAP (termval M' (canonize o v)) l) IN
                                Dom M [331]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [interpretation; language]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,330;
                                ?a. a IN Dom M [332]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228;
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
                                          qed
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,342;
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
                                                    LENGTH l [348]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,346;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [349]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,348;
                                                ALL
                                                (terms (functions s))
                                                l /\
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [350]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,349;
                                                functions_term
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) SUBSET
                                                functions s [351]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,350;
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
                                                    M [352]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,351;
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
                                                    M [353]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,352;
                                                interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M [354]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n              (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,353;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,354;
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
                                                  valuation M v [355]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,347;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,346,355;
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
                                                    LENGTH l [359]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,357;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [360]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,359;
                                                ALL
                                                (terms (functions s))
                                                l /\
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [361]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,360;
                                                functions_term
                                                (EL
                                                 (LENGTH l -
                                                  1 -
                                                  k DIV 2)
                                                l) SUBSET
                                                functions s [362]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,361;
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
                                                    M' [363]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,362;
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
                                                    M' [364]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,225,229,334,339,338,344,357,363;
                                                interpretation
                                                (functions_term
                                                 (EL
                                                  (LENGTH l -
                                                   1 -
                                                   k DIV 2)
                                                 l),
                                                 ppp)
                                                M' [365]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,364;
                                                !x.
                                                    canonize (v x) IN
                                                    Dom M /\
                                                    canonize (v x) =
                                                    canonize
                                                    (canonize (v x)) [366]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357;
                                                !x.
                                                    canonize (v x) IN
                                                    {a | a IN Dom M /\
                                                         a = canonize a} [367]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,366;
                                                !x.
                                                    (canonize o v) x IN
                                                    Dom
                                                    ({a | a IN Dom M /\
                                                          a =
                                                          canonize a},
                                                     (\f l.
                                                          canonize
                                                          (Fun M f l)),
                                                     Pred M) [368]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; o_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,367;
                                                !x.
                                                    (canonize o v) x IN
                                                    Dom M' [369]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,368;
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
                                                     Dom M') [370]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,365,369;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,370;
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
                                                  (canonize o v) [371]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,358;
                                              termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M' [372]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,371;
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
                                                  Dom M [373]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357;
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
                                                  Dom M [374]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,373;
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
                                                  Dom M [375]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,374;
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
                                                  Dom M [376]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,357,375;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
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
                                            Dom M [377]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,345,356;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,344,377;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "2 * LENGTH (l:term list) <= k")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,341,343;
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
                                            Dom M [378]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,340;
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
                                                       l)) [379]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,378;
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
                                              ==> equiv b a [384]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          termval M' (canonize o v) x =
                                          canonize (termval M v x) [385]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          functions_term x SUBSET
                                          functions s [386]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,382;
                                          interpretation
                                          (functions s,predicates s)
                                          M
                                          ==> interpretation
                                              (functions_term x,
                                               functions s)
                                              M [387]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,386;
                                          interpretation (language s) M
                                          ==> interpretation
                                              (functions_term x,
                                               functions s)
                                              M [388]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,387;
                                          interpretation
                                          (functions_term x,
                                           functions s)
                                          M [389]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                     (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,388;
                                          interpretation
                                          (functions_term x,
                                           functions s)
                                          M /\
                                          valuation M v [390]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,389;
                                          ?any.
                                              interpretation
                                              (functions_term x,any)
                                              M /\
                                              valuation M v [391]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,390;
                                          termval M v x IN Dom M [392]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,391;
                                          termval M' (canonize o v) x =
                                          canonize (termval M v x) /\
                                          termval M v x IN Dom M [393]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,385,392;
                                          equiv (termval M v x)
                                          (termval M' (canonize o v) x) [394]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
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
                                               x]) [395]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381;
                                          (equiv (termval M v x)
                                          (termval M' (canonize o v) x)
                                          ==> Pred M 0
                                              [termval M v x;
                                               termval M'
                                               (canonize o v)
                                               x]) [396]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,383,382,381,395;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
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
                                                 x]) [397]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,380;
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
                                        l [398]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,397;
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
                                        l [399]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,398;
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
                                        l [400]
                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM AND_ALL])),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,399;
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
                                            ALL P l [401]
                                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\t. terms (functions s) t /\\\n                        (t IN terms (functions s)\n                         ==> (termval M' (canonize o v) t =\n                              (canonize:A->A) (termval M v t)))"))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,400;
                                        ALL
                                        (\x.
                                             Pred M 0
                                             [termval M v x;
                                              termval M' (canonize o v)
                                              x])
                                        l [402]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,401;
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
                                        l [403]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,379,402;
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
                                        l) [404]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,403;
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
                                             l)]) [405]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,404;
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
                                             l)]) [406]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) ONCE_DEPTH_CONV) [o_DEF]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,405;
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
                                             l)]) [407]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,406;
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
                                             (l:(term)list))]) [408]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,407;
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
                                             l)]) [409]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,408;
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
                                             l)]) [410]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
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
                                             l)]) [411]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_VARPAIRS]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,410;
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
                                             l)]) [412]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,411;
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
                                             l)]) [413]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP; o_DEF; PAIR_LEMMA; holds]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,412;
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
                                             l)]) [414]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [termval]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,413;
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
                                             l)]) [415]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; HOLDS_ANDS; Equal_DEF; MAP; GSYM MAP_o]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,414;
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
                                             l)]) [416]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,415;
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
                                             l)]) [417]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLDS_UCLOSE_ANY))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,416;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,339,338,417;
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
                                           l)]) [418]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,337;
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
                                           l)]) [419]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language; IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,418;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (CONJUNCT2 th)) (REWRITE_TAC [GSYM (CONJUNCT1 th)]))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,419;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "L:term list") MP_TAC)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,336;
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
                                       l)]) [420]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "g:num") MP_TAC)),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,335;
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
                                       l)]) [421]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_INJ; term_DISTINCT]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,420;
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
                                       l)]) [422]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [terms_CASES]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,421;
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
                                       l)]) [423]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,334,422;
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
                                       l)]) [424]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn f l IN terms (functions s)")),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,423;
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
                                       l)]) [425]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,424;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n:num. a:A")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,334,425;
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
                                     l)]) [426]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a:A. a IN Dom(M)") CHOOSE_TAC),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,332,333;
                                ((!v.
                                     valuation M v /\
                                     f,LENGTH l IN FST (language s)
                                     ==> holds M v
                                         (Eqaxiom_Func (f,LENGTH l)))
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [427]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Eqaxiom_Func]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,426;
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
                                     l)]) [428]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,427;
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
                                     l)]) [429]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(f:num,LENGTH(l:term list))")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,428;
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
                                     l)]) [430]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,429;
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
                                     l)]) [431]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,430;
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
                                     l)]) [432]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "Eqaxiom_Func (f,LENGTH (l:term list))")))),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,431;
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
                                     l)]) [433]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,432;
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
                                     l)]) [434]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,433;
                                (M satisfies
                                {Eqaxiom_Func fa | fa IN
                                                   FST (language s)}
                                ==> Pred M 0
                                    [Fun M f (MAP (termval M v) l);
                                     Fun M f
                                     (MAP (termval M' (canonize o v))
                                     l)]) [435]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,122,120,128,130,132,150,155,173,176,183,205,222,225,229,228,434;
                                (Pred M 0
                                [Fun M f (MAP (termval M v) l);
                                 Fun M f
                                 (MAP (termval M' (canonize o v)) l)]) [436]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                   satisfies {Eqaxiom_Func fa | fa IN FST (language s)}")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,435;
                                (Fun M f (MAP (termval M v) l) IN Dom M /\
                                Fun M f
                                (MAP (termval M' (canonize o v)) l) IN
                                Dom M /\
                                Pred M 0
                                [Fun M f (MAP (termval M v) l);
                                 Fun M f
                                 (MAP (termval M' (canonize o v)) l)]) [437]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,254,331,436;
                                equiv (Fun M f (MAP (termval M v) l))
                                (Fun M f
                                (MAP (termval M' (canonize o v)) l)) [438]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,437;
                                equiv
                                (Fun M f
                                (MAP (termval M' (canonize o v)) l))
                                (Fun M f (MAP (termval M v) l)) [439]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,438;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,229,228,439;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,227;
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
                                    (Fun M s' (MAP (termval M v) l)) [440]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:num")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,226;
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
                                     (Fun M s' (MAP (termval M v) l))) [441]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,440;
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
                                     canonize (termval M v (Fn s' l))) [442]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [termval; Fun_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,441;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC term_INDUCT),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,225,442;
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
                                       canonize (termval M v t)) [443]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) ASSUME_TAC GSYM) (REWRITE_RULE [valuation; Dom_DEF; IN_ELIM_THM]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,224;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,443;
                        !v t.
                            valuation M v
                            ==> t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [444]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,223;
                        !v t.
                            valuation M v /\ t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [445]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,444;
                        !t v.
                            valuation M v /\ t IN terms (functions s)
                            ==> termval M' (canonize o v) t =
                                canonize (termval M v t) [446]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,445;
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
                            M' satisfies s [447]
                        proof
                          assume !t v.
                                     valuation M v /\
                                     t IN terms (functions s)
                                     ==> termval M' (canonize o v) t =
                                         canonize (termval M v t) [448];
                          !p a1 v.
                              valuation M v /\
                              LIST_UNION (MAP functions_term a1) SUBSET
                              functions s /\
                              {(p,LENGTH a1)} SUBSET predicates s
                              ==> Pred M' p
                                  (MAP (termval M' (canonize o v)) a1) =
                                  Pred M p (MAP (termval M v) a1) [449]
                          proof
                            let p be num;
                            !l v.
                                valuation M v /\
                                LIST_UNION (MAP functions_term l) SUBSET
                                functions s /\
                                {(p,LENGTH l)} SUBSET predicates s
                                ==> Pred M' p
                                    (MAP (termval M' (canonize o v)) l) =
                                    Pred M p (MAP (termval M v) l) [450]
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
                                      Pred M p (MAP (termval M v) l) [451]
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
                                    Pred M p (MAP (termval M v) l) [452]
                                proof
                                  assume p,LENGTH l IN predicates s [453];
                                  assume ALL
                                         (\x.
                                              functions_term x SUBSET
                                              functions s)
                                         l [454];
                                  assume valuation M v [455];
                                  ?a. a IN Dom M [456]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453;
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
                                          (MAP (termval M v) l) [457]
                                  proof
                                    let a be A;
                                    assume a IN Dom M [458];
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
                                        Dom M [459]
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
                                          Dom M [460]
                                      proof
                                        assume 2 * LENGTH l <= k [461];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,461;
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
                                          Dom M [462]
                                      proof
                                        assume ~(2 * LENGTH l <= k) [463];
                                        EVEN k
                                        ==> termval M v
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) IN
                                            Dom M [464]
                                        proof
                                          assume EVEN k [465];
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
                                              valuation M v [466]
                                          proof
                                            let ppp be num#num->bool;
                                            !x.
                                                MEM x l /\
                                                functions_term x SUBSET
                                                functions s
                                                ==> terms (functions s)
                                                    x [467]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [FORALL_TERMS_STRONG]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465;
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
                                            l [468]
                                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,467;
                                            ?P.
                                                (!x.
                                                     MEM x l /\ P x
                                                     ==> terms
                                                         (functions s)
                                                         x) /\
                                                ALL P l [469]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x. functions_term x SUBSET functions s")),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,468;
                                            ALL (terms (functions s)) l [470]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,469;
                                            ~(2 * LENGTH l <= k)
                                            ==> LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [471]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,465;
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [472]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,471;
                                            ALL (terms (functions s)) l /\
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [473]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,470,472;
                                            functions_term
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) SUBSET
                                            functions s [474]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,473;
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
                                                M [475]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,474;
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
                                                M [476]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,475;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M [477]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n            (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,476;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,477;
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
                                              valuation M v [478]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,466;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,465,478;
                                        ~EVEN k
                                        ==> termval M' (canonize o v)
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) IN
                                            Dom M [479]
                                        proof
                                          assume ~EVEN k [480];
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
                                              (canonize o v) [481]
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
                                                LENGTH l [482]
                                            proof
                                              assume ~EVEN k [483];
                                              assume ~(2 * LENGTH l <=
                                                       k) [484];
                                              assume a IN Dom M [485];
                                              assume p,LENGTH l IN
                                                     predicates s [486];
                                              assume ALL
                                                     (\x.
                                                          terms
                                                          (functions s)
                                                          x)
                                                     l [487];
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
                                                  LENGTH l [488]
                                              proof
                                                assume ~EVEN k [489];
                                                assume ~(2 * LENGTH l <=
                                                         k) [490];
                                                assume a IN Dom M [491];
                                                assume p,LENGTH l IN
                                                       predicates s [492];
                                                assume ALL
                                                       (terms
                                                       (functions s))
                                                       l [493];
                                                assume valuation M v [494];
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
                                                               t) [495];
                                                assume ~(Dom M' = {}) [496];
                                                assume !a b.
                                                           equiv a b
                                                           ==> canonize
                                                               a =
                                                               canonize
                                                               b [497];
                                                assume !a b.
                                                           equiv a b
                                                           ==> equiv b
                                                               a [498];
                                                assume !a b c.
                                                           equiv a b
                                                           ==> equiv c
                                                               b
                                                           ==> equiv a
                                                               c [499];
                                                assume !a.
                                                           equiv a
                                                           (canonize a) =
                                                           (a IN Dom M) [500];
                                                assume !a.
                                                           equiv a a =
                                                           (a IN Dom M) [501];
                                                assume {a | a IN Dom M /\
                                                            a =
                                                            canonize a},
                                                       (\f l.
                                                            canonize
                                                            (Fun M f l)),
                                                       Pred M =
                                                       M' [502];
                                                assume (\a.
                                                            (@)
                                                            (equiv a)) =
                                                       canonize [503];
                                                ~(2 * LENGTH l <= k)
                                                ==> LENGTH l -
                                                    1 -
                                                    k DIV 2 <
                                                    LENGTH l [504]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ARITH_RULE (parse_term "~(2 * n <= k) ==> n - 1 - m < n")]),126,125,124,123,122,121,128,503,502,501,500,499,498,497,496,495,494,493,492,491,489;
                                                LENGTH l - 1 - k DIV 2 <
                                                LENGTH l [505]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(2 * LENGTH (l:term list) <= k)")),126,125,124,123,122,121,128,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,504;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,503,502,501,500,499,498,497,496,495,494,493,492,491,490,489,505;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV ETA_CONV))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,448,455,487,486,485,484,483,488;
                                            ALL (terms (functions s)) l /\
                                            LENGTH l - 1 - k DIV 2 <
                                            LENGTH l [506]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM FORALL_TERMS_STRONG])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,448,455,454,453,458,463,480,482;
                                            functions_term
                                            (EL
                                             (LENGTH l - 1 - k DIV 2)
                                            l) SUBSET
                                            functions s [507]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_INDEXED),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,448,455,454,453,458,463,480,506;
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
                                                M' [508]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,448,455,454,453,458,463,480,507;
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
                                                M' [509]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,448,455,454,453,458,463,480,508;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M' [510]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n              (M':(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,509;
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
                                                          canonize a}) [511]
                                            proof
                                              assume ~EVEN k [512];
                                              assume ~(2 * LENGTH l <=
                                                       k) [513];
                                              assume a IN Dom M [514];
                                              assume p,LENGTH l IN
                                                     predicates s [515];
                                              assume ALL
                                                     (\x.
                                                          functions_term
                                                          x SUBSET
                                                          functions s)
                                                     l [516];
                                              assume !x. v x IN Dom M [517];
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
                                                             t) [518];
                                              !x.
                                                  canonize (v x) IN
                                                  Dom M /\
                                                  canonize (v x) =
                                                  canonize
                                                  (canonize (v x)) [519]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,518,517,516,515,514,513,512;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,518,517,516,515,514,513,512,519;
                                            !x.
                                                canonize (v x) IN
                                                {a | a IN Dom M /\
                                                     a = canonize a} [520]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [valuation])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,511;
                                            !x.
                                                (canonize o v) x IN
                                                Dom
                                                ({a | a IN Dom M /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M) [521]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; o_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,520;
                                            !x.
                                                (canonize o v) x IN
                                                Dom M' [522]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,521;
                                            interpretation
                                            (functions_term
                                             (EL
                                              (LENGTH l - 1 - k DIV 2)
                                             l),
                                             ppp)
                                            M' /\
                                            (!x.
                                                 (canonize o v) x IN
                                                 Dom M') [523]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,510,522;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,523;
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
                                              (canonize o v) [524]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,481;
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom M' [525]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,524;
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
                                              Dom M [526]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480;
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
                                              Dom M [527]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,526;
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
                                              Dom M [528]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,527;
                                          termval M' (canonize o v)
                                          (EL (LENGTH l - 1 - k DIV 2)
                                          l) IN
                                          Dom M'
                                          ==> termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l) IN
                                              Dom M [529]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,528;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval M' ((canonize:A->A) o v)\n                                 (EL (LENGTH l - 1 - k DIV 2) l) IN\n                      (Dom M' :A->bool)")
  MP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,480,525,529;
                                        (if EVEN k
                                         then termval M v
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l)
                                         else termval M' (canonize o v)
                                              (EL
                                               (LENGTH l - 1 - k DIV 2)
                                              l)) IN
                                        Dom M [530]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,464,479;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,463,530;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "2 * LENGTH (l:term list) <= k")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,460,462;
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
                                        Dom M [531]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,459;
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
                                                   l)) [532]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,531;
                                    (!t.
                                        MEM t l /\
                                        terms (functions s) t
                                        ==> Pred M 0
                                            [termval M v t;
                                             termval M' (canonize o v)
                                             t]) [533]
                                    proof
                                      let t be term;
                                      (terms (functions s) t
                                      ==> MEM t l
                                      ==> Pred M 0
                                          [termval M v t;
                                           termval M' (canonize o v) t]) [534]
                                      proof
                                        assume terms (functions s) t [535];
                                        assume MEM t l [536];
                                        functions_term t SUBSET
                                        functions s [537]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,535;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term t,
                                             functions s)
                                            M [538]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,537;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term t,
                                             functions s)
                                            M [539]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,538;
                                        interpretation
                                        (functions_term t,functions s)
                                        M [540]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                     (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,539;
                                        interpretation
                                        (functions_term t,functions s)
                                        M /\
                                        valuation M v [541]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,540;
                                        ?any.
                                            interpretation
                                            (functions_term t,any)
                                            M /\
                                            valuation M v [542]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "functions s")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,541;
                                        termval M v t IN Dom M [543]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,542;
                                        equiv (termval M v t)
                                        (canonize (termval M v t)) [544]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "termval M v t IN (Dom(M):A->bool)")
  (fun th -> ASM_MESON_TAC [th])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,543;
                                        (termval M v t IN Dom M /\
                                        canonize (termval M v t) IN
                                        Dom M /\
                                        Pred M 0
                                        [termval M v t;
                                         canonize (termval M v t)]
                                        ==> Pred M 0
                                            [termval M v t;
                                             canonize (termval M v t)]) [545]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535;
                                        (equiv (termval M v t)
                                        (canonize (termval M v t))
                                        ==> Pred M 0
                                            [termval M v t;
                                             canonize (termval M v t)]) [546]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,545;
                                        (Pred M 0
                                        [termval M v t;
                                         canonize (termval M v t)]) [547]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(equiv:A->A->bool) (termval M v t)\n                                       (canonize (termval M v t))")
  MP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,544,546;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,536,535,547;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,534;
                                    (!x.
                                        MEM x l /\
                                        terms (functions s) x
                                        ==> Pred M 0
                                            [termval M v x;
                                             termval M' (canonize o v)
                                             x]) [548]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,533;
                                    (!x.
                                        MEM x l /\
                                        functions_term x SUBSET
                                        functions s
                                        ==> Pred M 0
                                            [termval M v x;
                                             termval M' (canonize o v)
                                             x]) [549]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FORALL_TERMS_STRONG]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,548;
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
                                    l [550]
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,549;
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
                                        ALL P l [551]
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x. functions_term x SUBSET functions s"))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,550;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [termval M v x;
                                          termval M' (canonize o v) x])
                                    l [552]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ALL_IMP),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,551;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         ((\x.
                                               [termval M v x;
                                                termval M'
                                                (canonize o v)
                                                x])
                                         x))
                                    l [553]
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,552;
                                    ALL
                                    (Pred M 0 o
                                     (\x.
                                          [termval M v x;
                                           termval M' (canonize o v) x]))
                                    l [554]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,553;
                                    ALL
                                    (\x.
                                         Pred M 0
                                         [termval M v x;
                                          termval M'
                                          (\x. canonize (v x))
                                          x])
                                    l [555]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,554;
                                    ALL2 (\x y. Pred M 0 [x; y])
                                    (MAP (termval M v) l)
                                    (MAP
                                     (termval M' (\x. canonize (v x)))
                                    l) [556]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,555;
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
                                    (l:(term)list)) [557]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,556;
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
                                    (MAP SND (Varpairs (LENGTH l)))) [558]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,557;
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
                                    (Varpairs (LENGTH l)) [559]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; FORALL2_VARPAIRS]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,558;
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
                                    (Varpairs (LENGTH l))) [560]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_FORALL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,559;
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
                                    (Varpairs (LENGTH l)) [561]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL2_VARPAIRS]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,558;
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
                                    (Varpairs (LENGTH l)) [562]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; MAP; termval]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,561;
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
                                    (Varpairs (LENGTH l)) [563]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_LEMMA; o_DEF]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,562;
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
                                    (Varpairs (LENGTH l))) [564]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ALL_MAP]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,563;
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
                                    (Varpairs (LENGTH l))) [565]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,532,564;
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
                                        Pred M p (MAP (termval M v) l) [566]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (CONV_TAC SYM_CONV) (MATCH_MP_TAC th))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,565;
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
                                        Pred M p (MAP (termval M v) l) [567]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,566;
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
                                        (l:(term)list)) [568]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,567;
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
                                        Pred M p (MAP (termval M v) l) [569]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RECONSTRUCT_TERMVAL]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,568;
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
                                        Pred M p (MAP (termval M v) l) [570]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\n:num. if 2 * LENGTH l <= n then a\n              else if EVEN(n)\n              then termval M v\n                     (EL ((LENGTH l - 1) - (n DIV 2)) l) :A\n              else termval M' (canonize o v)\n                     (EL ((LENGTH l - 1) - (n DIV 2)) l)")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,569;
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
                                        Pred M p (MAP (termval M v) l) [571]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MAP_o]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,570;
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
                                        Pred M p (MAP (termval M v) l) [572]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HOLDS; HOLDS_ANDS; Equal_DEF; MAP; GSYM MAP_o]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,571;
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
                                        Pred M p (MAP (termval M v) l) [573]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,572;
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
                                        Pred M p (MAP (termval M v) l) [574]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLDS_UCLOSE_ANY))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,573;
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
                                        Pred M p (MAP (termval M v) l) [575]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [language]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,574;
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
                                        Pred M p (MAP (termval M v) l) [576]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,575;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n:num. a:A")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,458,576;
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
                                      Pred M p (MAP (termval M v) l) [577]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a:A. a IN Dom(M)") CHOOSE_TAC),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,456,457;
                                  (!v.
                                       valuation M v /\
                                       p,LENGTH l IN SND (language s)
                                       ==> holds M v
                                           (Eqaxiom_Pred (p,LENGTH l)))
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [578]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Eqaxiom_Pred]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,577;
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
                                      Pred M p (MAP (termval M v) l) [579]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,578;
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
                                      Pred M p (MAP (termval M v) l) [580]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(p:num,LENGTH(l:term list))")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,579;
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
                                      Pred M p (MAP (termval M v) l) [581]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,580;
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
                                      Pred M p (MAP (termval M v) l) [582]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,581;
                                  (!p v.
                                       valuation M v /\
                                       (?pa.
                                            pa IN SND (language s) /\
                                            p = Eqaxiom_Pred pa)
                                       ==> holds M v p)
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [583]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "Eqaxiom_Pred (p,LENGTH (l:term list))")))),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,582;
                                  (!v p.
                                       valuation M v /\
                                       (?pa.
                                            pa IN SND (language s) /\
                                            p = Eqaxiom_Pred pa)
                                       ==> holds M v p)
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [584]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,583;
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
                                      Pred M p (MAP (termval M v) l) [585]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,584;
                                  M satisfies
                                  {Eqaxiom_Pred pa | pa IN
                                                     SND (language s)}
                                  ==> Pred M p
                                      (MAP (termval M' (canonize o v))
                                      l) =
                                      Pred M p (MAP (termval M v) l) [586]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies; IN_INSERT; NOT_IN_EMPTY]),126,125,124,123,122,121,128,130,132,150,155,173,176,183,205,222,448,455,454,453,585;
                                  Pred M p
                                  (MAP (termval M' (canonize o v)) l) =
                                  Pred M p (MAP (termval M v) l) [587]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "(M:(A->bool)#(num->A list->A)#(num->A list->bool))\n                 satisfies {Eqaxiom_Pred pa | pa IN SND (language s)}")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,455,454,453,586;
                                  Pred M p
                                  (MAP
                                   (termval
                                    ({a | a IN Dom M /\ a = canonize a},
                                     (\f l. canonize (Fun M f l)),
                                     Pred M)
                                   (canonize o v))
                                  l) =
                                  Pred M p (MAP (termval M v) l) [588]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,455,454,453,587;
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
                                  Pred M p (MAP (termval M v) l) [589]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,455,454,453,588;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,455,454,453,589;
                                valuation M v /\
                                ALL
                                ((\x. x SUBSET functions s) o
                                 functions_term)
                                l /\
                                p,LENGTH l IN predicates s
                                ==> Pred M' p
                                    (MAP (termval M' (canonize o v)) l) =
                                    Pred M p (MAP (termval M v) l) [590]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC (REWRITE_RULE [o_DEF]))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,452;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma3 = prove ((parse_term \"{x} SUBSET s <=> x IN s\"), (SET_TAC [])) in\nlet lemma4a =\n  prove\n    ((parse_term \"s UNION t SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nlet lemma4 =\n  prove\n    ((parse_term \"!l. LIST_UNION l SUBSET s <=> ALL (\\\\x. x SUBSET s) l\"),\n      (then_\n         (then_\n            (then_ LIST_INDUCT_TAC\n               (REWRITE_TAC [ALL; LIST_UNION; EMPTY_SUBSET]))\n            (REPEAT STRIP_TAC)) (ASM_REWRITE_TAC [lemma4a]))) in\nREWRITE_TAC [lemma3; lemma4; ALL_MAP]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,590;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,451;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:term list")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,450;
                          !a0 a1 v.
                              valuation M v /\
                              LIST_UNION (MAP functions_term a1) SUBSET
                              functions s /\
                              {(a0,LENGTH a1)} SUBSET predicates s
                              ==> Pred M' a0
                                  (MAP (termval M' (canonize o v)) a1) =
                                  Pred M a0 (MAP (termval M v) a1) [591]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,449;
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
                                            ==> holds M v a1)) [592]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448;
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
                                                    a1)) [593]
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
                                             a1) [594]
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
                                           a1) [595]
                              proof
                                assume predicates_form a1 SUBSET
                                       predicates s [596];
                                assume functions_form a1 SUBSET
                                       functions s [597];
                                assume valuation M v [598];
                                !P.
                                    (!a. a IN Dom M' ==> P a) =
                                    (!a. a IN Dom M ==> P (canonize a)) [599]
                                proof
                                  let P be A->bool;
                                  (!a.
                                       a IN Dom M /\ a = canonize a
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [600]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,598,597,596;
                                  (!a.
                                       a IN
                                       {a | a IN Dom M /\
                                            a = canonize a}
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [601]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,598,597,596,600;
                                  (!a.
                                       a IN
                                       Dom
                                       ({a | a IN Dom M /\
                                             a = canonize a},
                                        (\f l. canonize (Fun M f l)),
                                        Pred M)
                                       ==> P a) =
                                  (!a. a IN Dom M ==> P (canonize a)) [602]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,598,597,596,601;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,598,597,596,602;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "!P. (!a:A. a IN Dom(M') ==> P a) <=>\n                        (!a:A. a IN Dom(M) ==> P(canonize a))")
  (fun th -> REWRITE_TAC [th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,598,597,596,599;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,595;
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
                                             a1) [603]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let clemma1 =\n  prove\n    ((parse_term\n        \"canonize o valmod (x,a) v = valmod (x,canonize a) (canonize o v)\"),\n      (then_\n         (then_ (then_ (REWRITE_TAC [FUN_EQ_THM; o_THM; valmod]) GEN_TAC)\n            COND_CASES_TAC) (ASM_REWRITE_TAC []))) in\nREWRITE_TAC [clemma1]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,594;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> SIMP_TAC [GSYM th; VALUATION_VALMOD])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,603;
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
                                                     a1))) [604]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,591,592,593;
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
                                                     a1))) [605]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let slemma1 =\n  prove\n    ((parse_term \"(s UNION t) SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nREWRITE_TAC [slemma1]"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,604;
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
                                            holds M v (!! a0 a1))) [606]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [holds; functions_form; predicates_form]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,605;
                          !p v.
                              valuation M v /\
                              functions_form p SUBSET functions s /\
                              predicates_form p SUBSET predicates s
                              ==> holds M' (canonize o v) p =
                                  holds M v p [607]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC form_INDUCTION),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,606;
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
                              M' satisfies s [608]
                          proof
                            assume !p v.
                                       valuation M v /\
                                       functions_form p SUBSET
                                       functions s /\
                                       predicates_form p SUBSET
                                       predicates s
                                       ==> holds M' (canonize o v) p =
                                           holds M v p [609];
                            !t t' v.
                                valuation M' v /\
                                t IN terms (functions s) /\
                                t' IN terms (functions s)
                                ==> holds M' v (t === t') =
                                    termval M' v t =
                                    termval M' v t' [610]
                            proof
                              let t be term;
                              !u v.
                                  valuation M' v /\
                                  t IN terms (functions s) /\
                                  u IN terms (functions s)
                                  ==> holds M' v (t === u) =
                                      termval M' v t =
                                      termval M' v u [611]
                              proof
                                let u be term;
                                !v.
                                    valuation M' v /\
                                    t IN terms (functions s) /\
                                    u IN terms (functions s)
                                    ==> holds M' v (t === u) =
                                        termval M' v t =
                                        termval M' v u [612]
                                proof
                                  let v be num->A;
                                  u IN terms (functions s)
                                  ==> t IN terms (functions s)
                                  ==> valuation M' v
                                  ==> holds M' v (t === u) =
                                      termval M' v t =
                                      termval M' v u [613]
                                  proof
                                    assume u IN terms (functions s) [614];
                                    assume t IN terms (functions s) [615];
                                    assume valuation M' v [616];
                                    !ppp.
                                        interpretation
                                        (functions_term t,ppp)
                                        M /\
                                        valuation M v [617]
                                    proof
                                      let ppp be num#num->bool;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [618]
                                      proof
                                        assume !x.
                                                   v x IN Dom M /\
                                                   v x = canonize (v x) [619];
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
                                        ==> terms (functions s) t [620]
                                        proof
                                          assume !x.
                                                     Dom M (v x) /\
                                                     v x =
                                                     canonize (v x) [621];
                                          assume terms (functions s) u [622];
                                          assume terms (functions s) t [623];
                                          assume !p v.
                                                     valuation M v /\
                                                     functions_form p SUBSET
                                                     functions s /\
                                                     predicates_form p SUBSET
                                                     predicates s
                                                     ==> holds M'
                                                         (canonize o v)
                                                         p =
                                                         holds M v p [624];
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
                                                         t) [625];
                                          assume interpretation
                                                 (language s)
                                                 M' [626];
                                          assume ~(Dom M' = {}) [627];
                                          assume !a b.
                                                     equiv a b
                                                     ==> canonize a =
                                                         canonize b [628];
                                          assume !a b.
                                                     equiv a b
                                                     ==> equiv b a [629];
                                          assume !a b c.
                                                     equiv a b
                                                     ==> equiv c b
                                                     ==> equiv a c [630];
                                          assume !a.
                                                     equiv a
                                                     (canonize a) =
                                                     Dom M a [631];
                                          assume !a.
                                                     equiv a a =
                                                     Dom M a [632];
                                          assume {a | Dom M a /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M =
                                                 M' [633];
                                          assume (\a. @b. equiv a b) =
                                                 canonize [634];
                                          assume (\a b.
                                                      Dom M a /\
                                                      Dom M b /\
                                                      Pred M 0 [a; b]) =
                                                 equiv [635];
                                          assume M satisfies
                                                 {Eqaxiom_Pred pa | 
                                                 SND (language s)
                                                 pa} [636];
                                          assume M satisfies
                                                 {Eqaxiom_Func fa | 
                                                 FST (language s)
                                                 fa} [637];
                                        qed by ACCEPT_TAC,623;
                                        terms (functions s) t [638]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,620;
                                        functions_term t SUBSET
                                        functions s [639]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,638;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term t,ppp)
                                            M [640]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,639;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term t,ppp)
                                            M [641]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,640;
                                        interpretation
                                        (functions_term t,ppp)
                                        M [642]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                    (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,641;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,619,642;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [643]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,618;
                                      valuation
                                      ({a | a IN Dom M /\
                                            a = canonize a},
                                       (\f l. canonize (Fun M f l)),
                                       Pred M)
                                      v
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          valuation M v [644]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,643;
                                      valuation M' v
                                      ==> interpretation
                                          (functions_term t,ppp)
                                          M /\
                                          valuation M v [645]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,644;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,645;
                                    ?any.
                                        interpretation
                                        (functions_term t,any)
                                        M /\
                                        valuation M v [646]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,617;
                                    termval M v t IN Dom M [647]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,646;
                                    !ppp.
                                        interpretation
                                        (functions_term u,ppp)
                                        M /\
                                        valuation M v [648]
                                    proof
                                      let ppp be num#num->bool;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [649]
                                      proof
                                        assume !x.
                                                   v x IN Dom M /\
                                                   v x = canonize (v x) [650];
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
                                        ==> terms (functions s) u [651]
                                        proof
                                          assume !x.
                                                     Dom M (v x) /\
                                                     v x =
                                                     canonize (v x) [652];
                                          assume terms (functions s) u [653];
                                          assume terms (functions s) t [654];
                                          assume !p v.
                                                     valuation M v /\
                                                     functions_form p SUBSET
                                                     functions s /\
                                                     predicates_form p SUBSET
                                                     predicates s
                                                     ==> holds M'
                                                         (canonize o v)
                                                         p =
                                                         holds M v p [655];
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
                                                         t) [656];
                                          assume interpretation
                                                 (language s)
                                                 M' [657];
                                          assume ~(Dom M' = {}) [658];
                                          assume !a b.
                                                     equiv a b
                                                     ==> canonize a =
                                                         canonize b [659];
                                          assume !a b.
                                                     equiv a b
                                                     ==> equiv b a [660];
                                          assume !a b c.
                                                     equiv a b
                                                     ==> equiv c b
                                                     ==> equiv a c [661];
                                          assume !a.
                                                     equiv a
                                                     (canonize a) =
                                                     Dom M a [662];
                                          assume !a.
                                                     equiv a a =
                                                     Dom M a [663];
                                          assume {a | Dom M a /\
                                                      a = canonize a},
                                                 (\f l.
                                                      canonize
                                                      (Fun M f l)),
                                                 Pred M =
                                                 M' [664];
                                          assume (\a. @b. equiv a b) =
                                                 canonize [665];
                                          assume (\a b.
                                                      Dom M a /\
                                                      Dom M b /\
                                                      Pred M 0 [a; b]) =
                                                 equiv [666];
                                          assume M satisfies
                                                 {Eqaxiom_Pred pa | 
                                                 SND (language s)
                                                 pa} [667];
                                          assume M satisfies
                                                 {Eqaxiom_Func fa | 
                                                 FST (language s)
                                                 fa} [668];
                                        qed by ACCEPT_TAC,653;
                                        terms (functions s) u [669]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,651;
                                        functions_term u SUBSET
                                        functions s [670]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FORALL_TERMS_RAW),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,669;
                                        interpretation
                                        (functions s,predicates s)
                                        M
                                        ==> interpretation
                                            (functions_term u,ppp)
                                            M [671]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_SUBLANGUAGE),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,670;
                                        interpretation (language s) M
                                        ==> interpretation
                                            (functions_term u,ppp)
                                            M [672]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [language]),125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,671;
                                        interpretation
                                        (functions_term u,ppp)
                                        M [673]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "interpretation (language s)\n                    (M:(A->bool)#(num->A list->A)#(num->A list->bool))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,672;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,650,673;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          (!x. v x IN Dom M) [674]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,649;
                                      valuation
                                      ({a | a IN Dom M /\
                                            a = canonize a},
                                       (\f l. canonize (Fun M f l)),
                                       Pred M)
                                      v
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          valuation M v [675]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation; Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,674;
                                      valuation M' v
                                      ==> interpretation
                                          (functions_term u,ppp)
                                          M /\
                                          valuation M v [676]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,675;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,676;
                                    ?any.
                                        interpretation
                                        (functions_term u,any)
                                        M /\
                                        valuation M v [677]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ppp:num#num->bool")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,648;
                                    termval M v u IN Dom M [678]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTERPRETATION_TERMVAL),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,677;
                                    termval M v t IN Dom M /\
                                    termval M v u IN Dom M [679]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,647,678;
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
                                        u [680]
                                    proof
                                      assume termval M v t IN Dom M /\
                                             termval M v u IN Dom M [681];
                                      !x. (canonize o v) x = v x [682]
                                      proof
                                        let x be num;
                                        (!x.
                                             v x IN Dom M /\
                                             v x = canonize (v x))
                                        ==> canonize (v x) = v x [683]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681;
                                        (!x.
                                             v x IN
                                             {a | a IN Dom M /\
                                                  a = canonize a})
                                        ==> canonize (v x) = v x [684]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,683;
                                        (!x.
                                             v x IN
                                             Dom
                                             ({a | a IN Dom M /\
                                                   a = canonize a},
                                              (\f l.
                                                   canonize (Fun M f l)),
                                              Pred M))
                                        ==> canonize (v x) = v x [685]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,684;
                                        (!x. v x IN Dom M')
                                        ==> canonize (v x) = v x [686]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,685;
                                        valuation M' v
                                        ==> canonize (v x) = v x [687]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,686;
                                        canonize (v x) = v x [688]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,687;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,688;
                                      canonize o v = v [689]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,682;
                                      (!x.
                                           v x IN Dom M /\
                                           v x = canonize (v x))
                                      ==> (!x. v x IN Dom M) [690]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681;
                                      (!x.
                                           v x IN
                                           {a | a IN Dom M /\
                                                a = canonize a})
                                      ==> (!x. v x IN Dom M) [691]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,690;
                                      (!x.
                                           v x IN
                                           Dom
                                           ({a | a IN Dom M /\
                                                 a = canonize a},
                                            (\f l.
                                                 canonize (Fun M f l)),
                                            Pred M))
                                      ==> (!x. v x IN Dom M) [692]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,691;
                                      (!x. v x IN Dom M')
                                      ==> (!x. v x IN Dom M) [693]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,692;
                                      valuation M' v ==> valuation M v [694]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,615,614,681,693;
                                      valuation M v [695]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,694;
                                      valuation M v
                                      ==> Pred M 0
                                          [termval M' (canonize o v) t;
                                           termval M' (canonize o v) u] =
                                          termval M' (canonize o v) t =
                                          termval M' (canonize o v) u [696]
                                      proof
                                        assume valuation M v [697];
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        (canonize (termval M v t) IN
                                         Dom M /\
                                         canonize (termval M v u) IN
                                         Dom M /\
                                         Pred M 0
                                         [canonize (termval M v t);
                                          canonize (termval M v u)]) [698]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697;
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) [699]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,698;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        equiv (termval M v t)
                                        (termval M v u) [700]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697;
                                        equiv (termval M v t)
                                        (termval M v u) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [701]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        equiv (termval M v t)
                                        (termval M v u) /\
                                        equiv (termval M v t)
                                        (termval M v u) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [702]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,700,701;
                                        ?y.
                                            equiv
                                            (canonize (termval M v t))
                                            (canonize (termval M v u)) =
                                            y /\
                                            y =
                                            canonize (termval M v t) =
                                            canonize (termval M v u) [703]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(equiv:A->A->bool) (termval M v t) (termval M v u)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,702;
                                        equiv
                                        (canonize (termval M v t))
                                        (canonize (termval M v u)) =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [704]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,703;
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
                                        canonize (termval M v u) [705]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,699,704;
                                        ?y.
                                            Pred M 0
                                            [canonize (termval M v t);
                                             canonize (termval M v u)] =
                                            y /\
                                            y =
                                            canonize (termval M v t) =
                                            canonize (termval M v u) [706]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(equiv:A->A->bool) ((canonize:A->A) (termval M v t))\n                                   (canonize (termval M v u))")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,705;
                                        Pred M 0
                                        [canonize (termval M v t);
                                         canonize (termval M v u)] =
                                        canonize (termval M v t) =
                                        canonize (termval M v u) [707]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,706;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,697,707;
                                      Pred M 0
                                      [termval M' (canonize o v) t;
                                       termval M' (canonize o v) u] =
                                      termval M' (canonize o v) t =
                                      termval M' (canonize o v) u [708]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "valuation M (v:num->A)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,695,696;
                                      Pred M 0
                                      [termval M' v t; termval M' v u] =
                                      termval M' v t =
                                      termval M' v u [709]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "canonize o (v:num->A) = v")
  (fun th -> ONCE_REWRITE_TAC [GSYM th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,689,708;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,681,709;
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
                                    u [710]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "termval M v t IN (Dom(M):A->bool) /\\\n                  termval M v u IN Dom(M)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,679,680;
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
                                    u [711]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Pred_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,710;
                                    Pred M' 0
                                    [termval M' v t; termval M' v u] =
                                    termval M' v t =
                                    termval M' v u [712]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,711;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Equal_DEF; holds; MAP]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,616,615,614,712;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,613;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:num->A")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,612;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,611;
                            !s' t v.
                                valuation M' v /\
                                s' IN terms (functions s) /\
                                t IN terms (functions s)
                                ==> holds M' v (s' === t) =
                                    termval M' v s' =
                                    termval M' v t [713]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:term")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,610;
                            !v p.
                                p IN s
                                ==> valuation M' v
                                ==> holds M' v p [714]
                            proof
                              let v be num->A;
                              let p be form;
                              assume p IN s [715];
                              assume valuation M' v [716];
                              !x. (canonize o v) x = v x [717]
                              proof
                                let x be num;
                                (!x.
                                     v x IN Dom M /\
                                     v x = canonize (v x))
                                ==> canonize (v x) = v x [718]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715;
                                (!x.
                                     v x IN
                                     {a | a IN Dom M /\ a = canonize a})
                                ==> canonize (v x) = v x [719]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,718;
                                (!x.
                                     v x IN
                                     Dom
                                     ({a | a IN Dom M /\ a = canonize a},
                                      (\f l. canonize (Fun M f l)),
                                      Pred M))
                                ==> canonize (v x) = v x [720]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,719;
                                (!x. v x IN Dom M')
                                ==> canonize (v x) = v x [721]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,720;
                                valuation M' v ==> canonize (v x) = v x [722]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,721;
                                canonize (v x) = v x [723]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,722;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,723;
                              canonize o v = v [724]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,717;
                              (!x.
                                   v x IN Dom M /\ v x = canonize (v x))
                              ==> (!x. v x IN Dom M) [725]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715;
                              (!x.
                                   v x IN
                                   {a | a IN Dom M /\ a = canonize a})
                              ==> (!x. v x IN Dom M) [726]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,725;
                              (!x.
                                   v x IN
                                   Dom
                                   ({a | a IN Dom M /\ a = canonize a},
                                    (\f l. canonize (Fun M f l)),
                                    Pred M))
                              ==> (!x. v x IN Dom M) [727]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,726;
                              (!x. v x IN Dom M')
                              ==> (!x. v x IN Dom M) [728]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "M'"),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,727;
                              valuation M' v ==> valuation M v [729]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [valuation]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,715,728;
                              valuation M v [730]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "valuation M' (v:num->A)")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,729;
                              valuation M v
                              ==> holds M' (canonize o v) p [731]
                              proof
                                assume valuation M v [732];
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
                                                  x IN t)) [733]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,732;
                                p IN s
                                ==> functions_form p SUBSET
                                    UNIONS {functions_form f | f IN s} /\
                                    predicates_form p SUBSET
                                    UNIONS {predicates_form f | f IN s} [734]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNIONS; IN_ELIM_THM]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,732,733;
                                functions_form p SUBSET
                                UNIONS {functions_form f | f IN s} /\
                                predicates_form p SUBSET
                                UNIONS {predicates_form f | f IN s} [735]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p:form IN s")),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,732,734;
                                functions_form p SUBSET functions s /\
                                predicates_form p SUBSET predicates s [736]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [functions; predicates]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,732,735;
                                predicates_form p SUBSET predicates s
                                ==> functions_form p SUBSET functions s
                                ==> holds M' (canonize o v) p [737]
                                proof
                                  assume predicates_form p SUBSET
                                         predicates s [738];
                                  assume functions_form p SUBSET
                                         functions s [739];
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
                                  ==> holds M' (canonize o v) p [740]
                                  proof
                                    assume predicates_form p SUBSET
                                           predicates s [741];
                                    assume functions_form p SUBSET
                                           functions s [742];
                                    assume valuation M v [743];
                                    assume p IN s [744];
                                    assume valuation M' v [745];
                                    assume !p v.
                                               valuation M v /\
                                               functions_form p SUBSET
                                               functions s /\
                                               predicates_form p SUBSET
                                               predicates s
                                               ==> holds M'
                                                   (canonize o v)
                                                   p =
                                                   holds M v p [746];
                                    assume !t v.
                                               valuation M v /\
                                               t IN terms (functions s)
                                               ==> termval M'
                                                   (canonize o v)
                                                   t =
                                                   canonize
                                                   (termval M v t) [747];
                                    assume interpretation (language s)
                                           M' [748];
                                    assume ~(Dom M' = {}) [749];
                                    assume !a b.
                                               equiv a b
                                               ==> canonize a =
                                                   canonize b [750];
                                    assume !a b.
                                               equiv a b ==> equiv b a [751];
                                    assume !a b c.
                                               equiv a b
                                               ==> equiv c b
                                               ==> equiv a c [752];
                                    assume !a.
                                               equiv a (canonize a) =
                                               (a IN Dom M) [753];
                                    assume !a. equiv a a = (a IN Dom M) [754];
                                    assume {a | a IN Dom M /\
                                                a = canonize a},
                                           (\f l. canonize (Fun M f l)),
                                           Pred M =
                                           M' [755];
                                    assume (\a. @b. equiv a b) =
                                           canonize [756];
                                    assume (\a b.
                                                a IN Dom M /\
                                                b IN Dom M /\
                                                Pred M 0 [a; b]) =
                                           equiv [757];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {Eqaxiom_Pred pa | 
                                               pa IN
                                               SND (language s)}
                                               ==> holds M v p [758];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {Eqaxiom_Func fa | 
                                               fa IN
                                               FST (language s)}
                                               ==> holds M v p [759];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {!! 0
                                                (!! 1
                                                (!! 2
                                                (V 0 === V 1 -->
                                                 V 2 === V 1 -->
                                                 V 0 === V 2)))}
                                               ==> holds M v p [760];
                                    assume !v p.
                                               valuation M v /\
                                               p IN
                                               {!! 0 (V 0 === V 0)}
                                               ==> holds M v p [761];
                                    assume !v p.
                                               valuation M v /\ p IN s
                                               ==> holds M v p [762];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),126,125,762,761,760,759,758,757,756,755,754,753,752,751,750,749,748,747,746,745,744,743,742,741;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [satisfies])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,732,739,738,740;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "functions_form p SUBSET functions s /\\\n                predicates_form p SUBSET predicates s")
  STRIP_ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,732,736,737;
                              holds M' (canonize o v) p [763]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "valuation M (v:num->A)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,730,731;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "canonize o (v:num->A) = v")
  (fun th -> ONCE_REWRITE_TAC [GSYM th])),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,716,715,724,763;
                            !v p.
                                valuation M' v /\ p IN s
                                ==> holds M' v p [764]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,714;
                            M' satisfies s [765]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,764;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,609,713,765;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!p v. valuation M (v:num->A) /\\\n          (functions_form p) SUBSET (functions s) /\\\n          (predicates_form p) SUBSET (predicates s)\n          ==> (holds M' ((canonize:A->A) o v) p <=> holds M v p)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,448,607,608;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!t v. valuation M (v:num->A) /\\\n                      t IN terms (functions s)\n                      ==> (termval M' (canonize o v) t =\n                           (canonize:A->A) (termval M v t))")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,222,446,447;
                      interpretation (language s) M' /\
                      (interpretation (language s) M'
                       ==> (!s' t v.
                                valuation M' v /\
                                s' IN terms (functions s) /\
                                t IN terms (functions s)
                                ==> holds M' v (s' === t) =
                                    termval M' v s' =
                                    termval M' v t) /\
                           M' satisfies s) [766]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,220,221;
                      interpretation (language s) M' /\
                      (!s' t v.
                           valuation M' v /\
                           s' IN terms (functions s) /\
                           t IN terms (functions s)
                           ==> holds M' v (s' === t) =
                               termval M' v s' =
                               termval M' v t) /\
                      M' satisfies s [767]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,766;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,205,767;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(Dom M' :A->bool = EMPTY)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,183,203,204;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a:A b. equiv a b ==> (canonize a :A = canonize b)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,176,177,182;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A b. equiv a b ==> equiv b a") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,173,174,175;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A b c. equiv a b ==> equiv c b ==> equiv a c")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,155,171,172;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. equiv a (canonize a :A) <=> a IN Dom(M)")
  ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,150,153,154;
          interpretation (language s) M' /\
          ~(Dom M' = {}) /\
          (!s' t v.
               valuation M' v /\
               s' IN terms (functions s) /\
               t IN terms (functions s)
               ==> holds M' v (s' === t) =
                   termval M' v s' =
                   termval M' v t) /\
          M' satisfies s [768]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!a:A. equiv a a <=> a IN Dom(M)") ASSUME_TAC),126,125,124,123,122,121,120,128,130,132,133,149;
          interpretation (language s) M' /\
          ~(Dom M' = {}) /\
          normal (functions s) M' /\
          M' satisfies s [769]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [normal]),126,125,124,123,122,121,120,128,130,132,768;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M':(A->bool)#(num->A list->A)#(num->A list->bool)")),126,125,124,123,122,121,120,128,130,132,769;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "M' = { a:A | a IN Dom(M) /\\ (a = canonize a) },\n                   (\\f l. canonize(Fun(M) f l)),Pred(M)")),126,125,124,123,122,121,120,128,130,131;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "canonize = \\a:A. @b:A. equiv a b")),126,125,124,123,122,121,120,128,129;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "equiv = \\a:A b. a IN Dom(M) /\\ b IN Dom(M) /\\\n                              Pred(M) 0 [a; b]")),126,125,124,123,122,121,120,127;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   interpretation (language s) M /\
   ~(Dom M = {}) /\
   M satisfies s /\
   M satisfies {!! 0 (V 0 === V 0)} /\
   M satisfies
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
   M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
   M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)})
  ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
       interpretation (language s) M /\
       ~(Dom M = {}) /\
       normal (functions s) M /\
       M satisfies s) [770] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),119;
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   interpretation (language s) M /\
   ~(Dom M = {}) /\
   normal (functions s) M /\
   M satisfies s) =
  (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   interpretation (language s) M /\
   ~(Dom M = {}) /\
   M satisfies s /\
   M satisfies {!! 0 (V 0 === V 0)} /\
   M satisfies
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} /\
   M satisfies {Eqaxiom_Func fa | fa IN FST (language s)} /\
   M satisfies {Eqaxiom_Pred pa | pa IN SND (language s)}) [771]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),118,770;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [Eqaxioms_DEF; SATISFIES_UNION]),771;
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
  ("@binding:Logic/fole.ml:844:4:INTERPRETATION_MODIFY_LANGUAGE:0", {miz|!s s' t.
    t SUBSET s /\
    (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     interpretation (language s) M /\ ~(Dom M = {}) /\ M satisfies t)
    ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
         interpretation (language s') M /\
         ~(Dom M = {}) /\
         M satisfies t) [1]
proof
  let s s' t be form->bool;
  (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
   M satisfies t
   ==> ~(Dom M = {})
   ==> interpretation (language s) M
   ==> t SUBSET s
   ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
        interpretation (language s') M /\
        ~(Dom M = {}) /\
        M satisfies t)) [2]
  proof
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    assume M satisfies t [3];
    assume ~(Dom M = {}) [4];
    assume interpretation (language s) M [5];
    assume t SUBSET s [6];
    !f l.
    ALL (\x. x IN Dom M) l
    ==> f,LENGTH l IN functions s'
    ==> (if f,LENGTH l IN functions s then Fun M f l else @a. a IN Dom M) IN
    Dom M [7]
    proof
      let f be num;
      let l be (A)list;
      assume ALL (\x. x IN Dom M) l [8];
      assume f,LENGTH l IN functions s' [9];
      f,LENGTH l IN functions s ==> Fun M f l IN Dom M [10]
      proof
        assume f,LENGTH l IN functions s [11];
        f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,9,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [language; interpretation]))),6,5,4,3,9,8,11,12;
      ~(f,LENGTH l IN functions s) ==> (@a. a IN Dom M) IN Dom M [13]
      proof
        assume ~(f,LENGTH l IN functions s) [14];
        ?a. a IN Dom M [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),6,5,4,3,9,8,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),6,5,4,3,9,8,14,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,9,8,10,13;
    !f l.
    f,LENGTH l IN functions s' /\ ALL (\x. x IN Dom M) l
    ==> (if f,LENGTH l IN functions s then Fun M f l else @a. a IN Dom M) IN
    Dom M [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,3,7;
    !v.
    (!p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (!p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions s
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [17]
    proof
      let v be num->A;
      !p.
          ((!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
          ((!x. v x IN Dom M) /\ p IN t
           ==> holds
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions s
                     then Fun M g zs
                     else @a. a IN Dom M),
                Pred M)
               v
               p) [18]
      proof
        let p be form;
        p IN t
        ==> (!x. v x IN Dom M)
        ==> holds M v p =
            holds
            (Dom M,
             (\g zs.
                  if g,LENGTH zs IN functions s
                  then Fun M g zs
                  else @a. a IN Dom M),
             Pred M)
            v
            p [19]
        proof
          assume p IN t [20];
          assume !x. v x IN Dom M [21];
          !f zs.
              f,LENGTH zs IN functions_form p
              ==> Fun M f zs =
                  (if f,LENGTH zs IN functions s
                   then Fun M f zs
                   else @a. a IN Dom M) [22]
          proof
            let f be num;
            let zs be (A)list;
            assume f,LENGTH zs IN functions_form p [23];
            f,LENGTH zs IN functions s ==> Fun M f zs = Fun M f zs [24]
            proof
              assume f,LENGTH zs IN functions s [25];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,21,20,23,25;
            ~(f,LENGTH zs IN functions s)
            ==> Fun M f zs = (@a. a IN Dom M) [26]
            proof
              assume ~(f,LENGTH zs IN functions s) [27];
              ~(?t.
                    (?f. f IN s /\ t = functions_form f) /\
                    f,LENGTH zs IN t)
              ==> f,LENGTH zs IN functions_form p
              ==> p IN t
              ==> (!x. v x IN Dom M)
              ==> M satisfies t
              ==> ~(Dom M = {})
              ==> interpretation (language s) M
              ==> (!x. x IN t ==> x IN s)
              ==> Fun M f zs = (@a. a IN Dom M) [28]
              proof
                assume ~(?t.
                             (?f. f IN s /\ t = functions_form f) /\
                             f,LENGTH zs IN t) [29];
                assume f,LENGTH zs IN functions_form p [30];
                assume p IN t [31];
                assume !x. v x IN Dom M [32];
                assume M satisfies t [33];
                assume ~(Dom M = {}) [34];
                assume interpretation (language s) M [35];
                assume !x. x IN t ==> x IN s [36];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),36,35,34,33,32,31,30,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_UNIONS; functions; SUBSET; IN_ELIM_THM])),6,5,4,3,21,20,23,27,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,3,21,20,23,24,26;
          Dom M =
          Dom
          (Dom M,
           (\g zs.
                if g,LENGTH zs IN functions s
                then Fun M g zs
                else @a. a IN Dom M),
           Pred M) /\
          (!P zs.
               Pred M P zs =
               Pred
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions s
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
                         if g,LENGTH zs IN functions s
                         then Fun M g zs
                         else @a. a IN Dom M),
                    Pred M)
                   f
                   zs) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF]),6,5,4,3,21,20,22;
          !v.
              holds M v p =
              holds
              (Dom M,
               (\g zs.
                    if g,LENGTH zs IN functions s
                    then Fun M g zs
                    else @a. a IN Dom M),
               Pred M)
              v
              p [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HOLDS_FUNCTIONS),6,5,4,3,21,20,37;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "v:num->A"), (parse_term "v:num->A"))),6,5,4,3,21,20,38;
        (!x. v x IN Dom M) /\ p IN t
        ==> holds M v p =
            holds
            (Dom M,
             (\g zs.
                  if g,LENGTH zs IN functions s
                  then Fun M g zs
                  else @a. a IN Dom M),
             Pred M)
            v
            p [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> ((a ==> b) <=> (a ==> c))"))),6,5,4,3,39;
      (\p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
      (\p.
           (!x. v x IN Dom M) /\ p IN t
           ==> holds
               (Dom M,
                (\g zs.
                     if g,LENGTH zs IN functions s
                     then Fun M g zs
                     else @a. a IN Dom M),
                Pred M)
               v
               p) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),6,5,4,3,18;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,40;
    (\v. !p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (\v.
    !p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions s
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABS_TAC),6,5,4,3,17;
    (!v p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p) =
    (!v p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
    (Dom M,
    (\g zs.
         if g,LENGTH zs IN functions s
         then Fun M g zs
         else @a. a IN Dom M),
    Pred M)
    v
    p) [42]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,3,41;
    (!v p. (!x. v x IN Dom M) /\ p IN t ==> holds M v p)
    ==> (!v p.
    (!x. v x IN Dom M) /\ p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions s
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [43]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),6,5,4,3,42;
    (!v p. valuation M v /\ p IN t ==> holds M v p)
    ==> ~(Dom M = {}) /\
    (!v p.
    valuation
    (Dom M,
    (\g zs.
         if g,LENGTH zs IN functions s
         then Fun M g zs
         else @a. a IN Dom M),
    Pred M)
    v /\
    p IN t
    ==> holds
       (Dom M,
        (\g zs.
             if g,LENGTH zs IN functions s
             then Fun M g zs
             else @a. a IN Dom M),
        Pred M)
       v
       p) [44]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [valuation; Dom_DEF]),6,5,4,3,43;
    (!v p. valuation M v /\ p IN t ==> holds M v p)
    ==> ~(Dom M = {}) /\
    Dom M,
    (\g zs.
    if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [45]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [satisfies]),6,5,4,3,44;
    ~(Dom M = {}) /\
    Dom M,
    (\g zs. if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [46]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [satisfies]))),6,5,4,3,45;
    (!f l.
    f,LENGTH l IN functions s' /\ ALL (\x. x IN Dom M) l
    ==> (if f,LENGTH l IN functions s then Fun M f l else @a. a IN Dom M) IN
    Dom M) /\
    ~(Dom M = {}) /\
    Dom M,
    (\g zs. if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [47]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,16,46;
    interpretation (language s')
    (Dom M,
    (\g zs. if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M) /\
    ~(Dom
    (Dom M,
    (\g zs. if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M) =
    {}) /\
    Dom M,
    (\g zs. if g,LENGTH zs IN functions s then Fun M g zs else @a. a IN Dom M),
    Pred M satisfies
    t [48]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [Dom_DEF; Fun_DEF; Pred_DEF; interpretation; language]),6,5,4,3,47;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "Dom(M):A->bool,\n              (\\g zs. if (g,LENGTH zs) IN functions s then Fun(M) g zs\n                      else @a. a IN Dom(M)),\n              Pred(M)")),6,5,4,3,48;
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
  ("@binding:Logic/fole.ml:878:4:INTERPRETATION_RESTRICT_LANGUAGE:0", {miz|!s s' t. (s' SUBSET s /\
(?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
 interpretation (language s) M /\ ~(Dom M = {}) /\ M satisfies t)
==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
     interpretation (language s') M /\ ~(Dom M = {}) /\ M satisfies t))
proof
  let s s' t be form->bool;
  now [sufficient2]
    assume forall x. x IN s' ==> x IN s [hyp];
    thus (exists M.
         (forall f (l :(A)list).
              f,LENGTH (l :(A)list) IN functions s /\
              ALL (\x. x IN Dom M) (l :(A)list)
              ==> Fun M f (l :(A)list) IN Dom M) /\
         ~(Dom M = {}) /\
         M satisfies t)
    ==> (exists M.
             (forall f (l :(A)list).
                  f,LENGTH (l :(A)list) IN functions s' /\
                  ALL (\x. x IN Dom M) (l :(A)list)
                  ==> Fun M f (l :(A)list) IN Dom M) /\
             ~(Dom M = {}) /\
             M satisfies t)
    proof
      forall M.
          (forall f (l :(A)list).
               f,LENGTH (l :(A)list) IN functions s /\
               ALL (\x. x IN Dom M) (l :(A)list)
               ==> Fun M f (l :(A)list) IN Dom M) /\
          ~(Dom M = {}) /\
          M satisfies t
          ==> (forall f (l :(A)list).
                   f,LENGTH (l :(A)list) IN functions s' /\
                   ALL (\x. x IN Dom M) (l :(A)list)
                   ==> Fun M f (l :(A)list) IN Dom M) /\
              ~(Dom M = {}) /\
              M satisfies t [sufficient3]
      proof
        let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
        assume (forall f l.
             f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
             ==> Fun M f l IN Dom M) /\
        ~(Dom M = {}) /\
        M satisfies t [hyp2];
        forall f l.
            f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M [part] by MESON_TAC, hyp2;
        ~(Dom M = {}) [part2] by MESON_TAC, hyp2;
        M satisfies t [part3] by MESON_TAC, hyp2;
        forall f l.
            f,LENGTH l IN functions s' /\ ALL (\x. x IN Dom M) l
            ==> Fun M f l IN Dom M [sufficient4]
        proof
          let f be num;
          let l be (A)list;
          assume f,LENGTH l IN functions s' /\ ALL (\x. x IN Dom M) l [hyp3];
          f,LENGTH l IN functions s' [part4] by MESON_TAC, hyp3;
          ALL (\x. x IN Dom M) l [part5] by MESON_TAC, hyp3;
          f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l [sufficient5] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [FUNCTIONS_SUBSET; SUBSET]), hyp, part, part2, part3, part4, part5;
        qed by FIRST_ASSUM MATCH_MP_TAC, hyp, part, part2, part3, part4, part5, sufficient5;
      qed by ASM_REWRITE_TAC [], hyp, part, part2, part3, sufficient4;
    qed by MATCH_MP_TAC MONO_EXISTS, sufficient3;
  end;
  (forall x. x IN s' ==> x IN s) /\
  (exists M.
       (forall f (l :(A)list).
            f,LENGTH (l :(A)list) IN functions s /\
            ALL (\x. x IN Dom M) (l :(A)list)
            ==> Fun M f (l :(A)list) IN Dom M) /\
       ~(Dom M = {}) /\
       M satisfies t)
  ==> (exists M.
           (forall f (l :(A)list).
                f,LENGTH (l :(A)list) IN functions s' /\
                ALL (\x. x IN Dom M) (l :(A)list)
                ==> Fun M f (l :(A)list) IN Dom M) /\
           ~(Dom M = {}) /\
           M satisfies t) [sufficient] by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient2;
qed by REWRITE_TAC [SUBSET; language; interpretation], sufficient;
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
functions_form (uclose p) = functions_form p
proof
  functions_form (ITLIST !! [] p) = functions_form p [base] by ASM_REWRITE_TAC [ITLIST; functions_form];
  now [step]
    let h be num;
    let t be (num)list;
    assume functions_form (ITLIST !! t p) = functions_form p [hyp];
    thus functions_form (ITLIST !! (CONS h t) p) = functions_form p by ASM_REWRITE_TAC [ITLIST; functions_form], hyp;
  end;
  forall l. functions_form (ITLIST !! l p) = functions_form p [sufficient2] by LIST_INDUCT_TAC, base, step;
  functions_form (ITLIST !! (list_of_set (FV p)) p) = functions_form p [sufficient] by SPEC_TAC (`list_of_set(FV p)`, `l:num list`), sufficient2;
qed by REWRITE_TAC [uclose], sufficient;
|miz}));;

let FUNCTIONS_TERM_FNV1 = Miz3_inline.prove
 (`functions_term (Fn p (MAP FST (Varpairs n))) = {(p,n)}`,
  ("@binding:Logic/fole.ml:918:4:FUNCTIONS_TERM_FNV1:0", {miz|parameter p n be num;
functions_term (Fn p (MAP FST (Varpairs n))) = {(p,n)}
proof
  LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} [base] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  now [step]
    let n be num;
    assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} [hyp];
    thus LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} by (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION] THEN ASM_REWRITE_TAC [UNION_EMPTY]), hyp;
  end;
  forall n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} [sufficient3] by INDUCT_TAC, base, step;
  LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} [sufficient2] by SPEC_TAC (`n:num`, `n:num`), sufficient3;
  (p,n) INSERT LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) =
  {(p,n)} [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [functions_term; LENGTH_MAP; LENGTH_VARPAIRS], sufficient;
|miz}));;

let FUNCTIONS_FORM_FNV1 = Miz3_inline.prove
 (`!n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = EMPTY`,
  ("@binding:Logic/fole.ml:926:4:FUNCTIONS_FORM_FNV1:0", {miz|forall n. LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {}
proof
  LIST_UNION (MAP functions_term (MAP FST (Varpairs 0))) = {} [base] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  now [step]
    let n be num;
    assume LIST_UNION (MAP functions_term (MAP FST (Varpairs n))) = {} [hyp];
    thus LIST_UNION (MAP functions_term (MAP FST (Varpairs (SUC n)))) = {} by (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION] THEN ASM_REWRITE_TAC [UNION_EMPTY]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FUNCTIONS_FORM_FNV2 = Miz3_inline.prove
 (`!n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = EMPTY`,
  ("@binding:Logic/fole.ml:932:4:FUNCTIONS_FORM_FNV2:0", {miz|forall n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {}
proof
  LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [base] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  now [step]
    let n be num;
    assume LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [hyp];
    thus LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} by (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION] THEN ASM_REWRITE_TAC [UNION_EMPTY]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FUNCTIONS_TERM_FNV2 = Miz3_inline.prove
 (`functions_term (Fn p (MAP SND (Varpairs n))) = {(p,n)}`,
  ("@binding:Logic/fole.ml:938:4:FUNCTIONS_TERM_FNV2:0", {miz|parameter p n be num;
functions_term (Fn p (MAP SND (Varpairs n))) = {(p,n)}
proof
  LIST_UNION (MAP functions_term (MAP SND (Varpairs 0))) = {} [base] by REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION];
  now [step]
    let n be num;
    assume LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [hyp];
    thus LIST_UNION (MAP functions_term (MAP SND (Varpairs (SUC n)))) = {} by (REWRITE_TAC [MAP; Varpairs_DEF; functions_term; LIST_UNION] THEN ASM_REWRITE_TAC [UNION_EMPTY]), hyp;
  end;
  forall n. LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [sufficient3] by INDUCT_TAC, base, step;
  LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) = {} [sufficient2] by SPEC_TAC (`n:num`, `n:num`), sufficient3;
  (p,n) INSERT LIST_UNION (MAP functions_term (MAP SND (Varpairs n))) =
  {(p,n)} [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [functions_term; LENGTH_MAP; LENGTH_VARPAIRS], sufficient;
|miz}));;

let FUNCTIONS_EQCONJ = Miz3_inline.prove
 (`!n. functions_form(ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t])
                                       (Varpairs n)) True) = EMPTY`,
  ("@binding:Logic/fole.ml:946:4:FUNCTIONS_EQCONJ:0", {miz|!n. (functions_form
(ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n)) True) =
{})
proof
  functions_form
  (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs 0)) True) =
  {} [base] by REWRITE_TAC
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
  now [step]
    let n be num;
    assume functions_form
    (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n)) True) =
    {} [hyp];
    thus functions_form
    (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs (SUC n))) True) =
    {}
    proof
      now [sufficient2]
        assume functions_form
        (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n))
        (False --> False)) =
        {} [hyp2];
        thus (LIST_UNION
         [functions_term (V (2 * n)); functions_term (V (2 * n + 1))] UNION
         functions_form
         (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n))
         (False --> False))) UNION
        functions_form
        (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n))
        (False --> False)) =
        {} by ASM_REWRITE_TAC [LIST_UNION; functions_term; UNION_EMPTY], hyp2;
      end;
      (LIST_UNION
       [functions_term (V (2 * n)); functions_term (V (2 * n + 1))] UNION
       functions_form
       (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n))
       (False --> False))) UNION
      functions_form
      (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs n))
      (False --> False)) =
      {} [sufficient] by RULE_ASSUM_TAC (REWRITE_RULE [True_DEF; Not_DEF]), hyp, sufficient2;
    qed by REWRITE_TAC
      [Varpairs_DEF;
      ITLIST;
      MAP;
      True_DEF;
      Not_DEF;
      functions_form;
      UNION_EMPTY;
      PAIR_LEMMA;
      And_DEF;
      Or_DEF], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let FUNCTIONS_EQAXIOM_FUNC = Miz3_inline.prove
 (`!fa. functions_form (Eqaxiom_Func fa) = {fa}`,
  ("@binding:Logic/fole.ml:955:4:FUNCTIONS_EQAXIOM_FUNC:0", {miz|forall fa. functions_form (Eqaxiom_Func fa) = {fa}
proof
  forall p1 p2.
      functions_form
      (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs p2)) True) UNION
      {(p1,p2)} UNION
      {(p1,p2)} UNION
      {} =
      {(p1,p2)} [sufficient4] by REWRITE_TAC [FUNCTIONS_EQCONJ; UNION_EMPTY; UNION_IDEMPOT];
  forall p1 p2.
      functions_form
      (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs p2)) True) UNION
      functions_term (Fn p1 (MAP FST (Varpairs p2))) UNION
      functions_term (Fn p1 (MAP SND (Varpairs p2))) UNION
      {} =
      {(p1,p2)} [sufficient3] by REWRITE_TAC [FUNCTIONS_TERM_FNV1; FUNCTIONS_TERM_FNV2], sufficient4;
  forall p1 p2.
      functions_form
      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs p2)) True -->
       Fn p1 (MAP FST (Varpairs p2)) === Fn p1 (MAP SND (Varpairs p2))) =
      {(p1,p2)} [sufficient2] by REWRITE_TAC [functions_form; Equal_DEF; MAP; LIST_UNION], sufficient3;
  forall p1 p2.
      functions_form
      (uclose
      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs p2)) True -->
       Fn p1 (MAP FST (Varpairs p2)) === Fn p1 (MAP SND (Varpairs p2)))) =
      {(p1,p2)} [sufficient] by REWRITE_TAC [FUNCTIONS_FORM_UCLOSE], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; Eqaxiom_Func], sufficient;
|miz}));;

let FUNCTIONS_EQAXIOM_PRED = Miz3_inline.prove
 (`!pa. functions_form (Eqaxiom_Pred pa) = EMPTY`,
  ("@binding:Logic/fole.ml:964:4:FUNCTIONS_EQAXIOM_PRED:0", {miz|forall pa. functions_form (Eqaxiom_Pred pa) = {}
proof
  forall p2.
      {} UNION
      ((((LIST_UNION (MAP functions_term (MAP FST (Varpairs p2))) UNION
          LIST_UNION (MAP functions_term (MAP SND (Varpairs p2)))) UNION
         {}) UNION
        (LIST_UNION (MAP functions_term (MAP SND (Varpairs p2))) UNION
         LIST_UNION (MAP functions_term (MAP FST (Varpairs p2)))) UNION
        {}) UNION
       (LIST_UNION (MAP functions_term (MAP SND (Varpairs p2))) UNION
        LIST_UNION (MAP functions_term (MAP FST (Varpairs p2)))) UNION
       {}) UNION
      {} =
      {} [sufficient5] by REWRITE_TAC [FUNCTIONS_FORM_FNV1; FUNCTIONS_FORM_FNV2; UNION_EMPTY; UNION_IDEMPOT];
  forall p1 p2.
      {} UNION
      functions_form
      (Atom p1 (MAP FST (Varpairs p2)) <->
       Atom p1 (MAP SND (Varpairs p2))) =
      {} [sufficient4] by REWRITE_TAC [functions_form; Iff_DEF; And_DEF; Not_DEF; Or_DEF], sufficient5;
  forall p1 p2.
      functions_form
      (ITLIST (&&) (MAP (\(s,t). Atom 0 [s; t]) (Varpairs p2)) True) UNION
      functions_form
      (Atom p1 (MAP FST (Varpairs p2)) <->
       Atom p1 (MAP SND (Varpairs p2))) =
      {} [sufficient3] by REWRITE_TAC [FUNCTIONS_EQCONJ], sufficient4;
  forall p1 p2.
      functions_form
      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs p2)) True -->
       (Atom p1 (MAP FST (Varpairs p2)) <->
        Atom p1 (MAP SND (Varpairs p2)))) =
      {} [sufficient2] by REWRITE_TAC [functions_form; Equal_DEF; MAP; LIST_UNION], sufficient3;
  forall p1 p2.
      functions_form
      (uclose
      (ITLIST (&&) (MAP (\(s,t). s === t) (Varpairs p2)) True -->
       (Atom p1 (MAP FST (Varpairs p2)) <->
        Atom p1 (MAP SND (Varpairs p2))))) =
      {} [sufficient] by REWRITE_TAC [FUNCTIONS_FORM_UCLOSE], sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; Eqaxiom_Pred], sufficient;
|miz}));;

let FUNCTIONS_EQAXIOM = Miz3_inline.prove
 (`functions (Eqaxioms (language s)) = functions s`,
  ("@binding:Logic/fole.ml:975:4:FUNCTIONS_EQAXIOM:0", {miz|parameter s be form->bool;
functions (Eqaxioms (language s)) = functions s
proof
  forall x.
      x IN
      UNIONS
      {functions_form f | f = !! 0 (V 0 === V 0) \/
                          f =
                          !! 0
                          (!! 1
                          (!! 2
                          (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
                          f IN {Eqaxiom_Func fa | fa IN functions s} \/
                          f IN {Eqaxiom_Pred pa | pa IN predicates s}} <=>
      x IN UNIONS {functions_form f | f IN s} [sufficient3]
  proof
    let x be num#num;
    (exists fa. fa IN functions s /\ x = fa) <=>
    (exists f. f IN s /\ x IN functions_form f) [sufficient18] by (REWRITE_TAC [functions; IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []);
    (exists fa. fa IN functions s /\ x IN {fa}) \/
    (exists fa. fa IN predicates s /\ x IN {}) <=>
    (exists f. f IN s /\ x IN functions_form f) [sufficient17] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY], sufficient18;
    (exists fa. fa IN functions s /\ x IN functions_form (Eqaxiom_Func fa)) \/
    (exists fa.
         fa IN predicates s /\ x IN functions_form (Eqaxiom_Pred fa)) <=>
    (exists f. f IN s /\ x IN functions_form f) [sufficient16] by REWRITE_TAC [FUNCTIONS_EQAXIOM_FUNC; FUNCTIONS_EQAXIOM_PRED], sufficient17;
    x IN functions_term (V 0) UNION functions_term (V 0) UNION {} \/
    x IN
    (functions_term (V 0) UNION functions_term (V 1) UNION {}) UNION
    (functions_term (V 2) UNION functions_term (V 1) UNION {}) UNION
    functions_term (V 0) UNION
    functions_term (V 2) UNION
    {} \/
    (exists fa. fa IN functions s /\ x IN functions_form (Eqaxiom_Func fa)) \/
    (exists fa.
         fa IN predicates s /\ x IN functions_form (Eqaxiom_Pred fa)) <=>
    (exists f. f IN s /\ x IN functions_form f) [sufficient15] by REWRITE_TAC [functions_term; IN_UNION; NOT_IN_EMPTY], sufficient16;
    x IN functions_form (!! 0 (V 0 === V 0)) \/
    x IN
    functions_form
    (!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) \/
    (exists fa. fa IN functions s /\ x IN functions_form (Eqaxiom_Func fa)) \/
    (exists fa.
         fa IN predicates s /\ x IN functions_form (Eqaxiom_Pred fa)) <=>
    (exists f. f IN s /\ x IN functions_form f) [sufficient14] by REWRITE_TAC [functions_form; Equal_DEF; LIST_UNION; MAP], sufficient15;
    x IN functions_form (!! 0 (V 0 === V 0)) \/
    x IN
    functions_form
    (!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) \/
    (exists fa.
         fa IN functions s /\
         (exists t. t = functions_form (Eqaxiom_Func fa) /\ x IN t)) \/
    (exists fa.
         fa IN predicates s /\
         (exists t. t = functions_form (Eqaxiom_Pred fa) /\ x IN t)) <=>
    (exists f. f IN s /\ (exists t. t = functions_form f /\ x IN t)) [sufficient13] by REWRITE_TAC [UNWIND_THM2], sufficient14;
    x IN functions_form (!! 0 (V 0 === V 0)) \/
    x IN
    functions_form
    (!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) \/
    (exists fa t.
         fa IN functions s /\
         t = functions_form (Eqaxiom_Func fa) /\
         x IN t) \/
    (exists fa t.
         fa IN predicates s /\
         t = functions_form (Eqaxiom_Pred fa) /\
         x IN t) <=>
    (exists f t. f IN s /\ t = functions_form f /\ x IN t) [sufficient12] by REWRITE_TAC [GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient13;
    x IN functions_form (!! 0 (V 0 === V 0)) \/
    x IN
    functions_form
    (!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))) \/
    (exists t fa.
         fa IN functions s /\
         t = functions_form (Eqaxiom_Func fa) /\
         x IN t) \/
    (exists t fa.
         fa IN predicates s /\
         t = functions_form (Eqaxiom_Pred fa) /\
         x IN t) <=>
    (exists t f. f IN s /\ t = functions_form f /\ x IN t) [sufficient11] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient12;
    (exists t fa f.
         (f = !! 0 (V 0 === V 0) /\ t = functions_form f) /\ x IN t \/
         (f =
          !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) /\
          t = functions_form f) /\
         x IN t \/
         ((f = Eqaxiom_Func fa /\ fa IN functions s) /\
          t = functions_form f) /\
         x IN t \/
         ((f = Eqaxiom_Pred fa /\ fa IN predicates s) /\
          t = functions_form f) /\
         x IN t) <=>
    (exists t f. (f IN s /\ t = functions_form f) /\ x IN t) [sufficient10] by REWRITE_TAC [EXISTS_OR_THM; GSYM CONJ_ASSOC; UNWIND_THM2], sufficient11;
    (exists t fa f.
         ((f = !! 0 (V 0 === V 0) \/
           f =
           !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
           f = Eqaxiom_Func fa /\ fa IN functions s \/
           f = Eqaxiom_Pred fa /\ fa IN predicates s) /\
          t = functions_form f) /\
         x IN t) <=>
    (exists t f. (f IN s /\ t = functions_form f) /\ x IN t) [sufficient9] by REWRITE_TAC [TAUT `(a \/ b) /\ c <=> a /\ c \/ b /\ c`], sufficient10;
    (exists t f fa.
         ((f = !! 0 (V 0 === V 0) \/
           f =
           !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
           f = Eqaxiom_Func fa /\ fa IN functions s \/
           f = Eqaxiom_Pred fa /\ fa IN predicates s) /\
          t = functions_form f) /\
         x IN t) <=>
    (exists t f. (f IN s /\ t = functions_form f) /\ x IN t) [sufficient8] by GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [SWAP_EXISTS_THM], sufficient9;
    (exists t.
         (exists f.
              (exists fa.
                   f = !! 0 (V 0 === V 0) \/
                   f =
                   !! 0
                   (!! 1
                   (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
                   f = Eqaxiom_Func fa /\ fa IN functions s \/
                   f = Eqaxiom_Pred fa /\ fa IN predicates s) /\
              t = functions_form f) /\
         x IN t) <=>
    (exists t. (exists f. f IN s /\ t = functions_form f) /\ x IN t) [sufficient7] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient8;
    (exists t.
         (exists f.
              (f = !! 0 (V 0 === V 0) \/
               f =
               !! 0
               (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
               (exists fa.
                    f = Eqaxiom_Func fa /\ fa IN functions s \/
                    f = Eqaxiom_Pred fa /\ fa IN predicates s)) /\
              t = functions_form f) /\
         x IN t) <=>
    (exists t. (exists f. f IN s /\ t = functions_form f) /\ x IN t) [sufficient6] by REWRITE_TAC [RIGHT_OR_EXISTS_THM], sufficient7;
    (exists t.
         (exists f.
              (f = !! 0 (V 0 === V 0) \/
               f =
               !! 0
               (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
               (exists fa. f = Eqaxiom_Func fa /\ fa IN functions s) \/
               (exists pa. f = Eqaxiom_Pred pa /\ pa IN predicates s)) /\
              t = functions_form f) /\
         x IN t) <=>
    (exists t. (exists f. f IN s /\ t = functions_form f) /\ x IN t) [sufficient5] by REWRITE_TAC [OR_EXISTS_THM], sufficient6;
    (exists t.
         (exists f.
              (f = !! 0 (V 0 === V 0) \/
               f =
               !! 0
               (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
               (exists fa. fa IN functions s /\ f = Eqaxiom_Func fa) \/
               (exists pa. pa IN predicates s /\ f = Eqaxiom_Pred pa)) /\
              t = functions_form f) /\
         x IN t) <=>
    (exists t. (exists f. f IN s /\ t = functions_form f) /\ x IN t) [sufficient4] by GEN_REWRITE_TAC
      ((o)
         ((o) ((o) ((o) ((o) LAND_CONV BINDER_CONV) LAND_CONV) BINDER_CONV)
            LAND_CONV) ONCE_DEPTH_CONV) [CONJ_SYM], sufficient5;
  qed by REWRITE_TAC [IN_UNIONS; IN_ELIM_THM], sufficient4;
  forall x.
      x IN
      UNIONS
      {functions_form f | f = !! 0 (V 0 === V 0) \/
                          f =
                          !! 0
                          (!! 1
                          (!! 2
                          (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
                          f IN {Eqaxiom_Func fa | fa IN FST (language s)} \/
                          f IN {Eqaxiom_Pred pa | pa IN SND (language s)}} <=>
      x IN UNIONS {functions_form f | f IN s} [sufficient2] by REWRITE_TAC [language], sufficient3;
  forall x. x IN functions (Eqaxioms (language s)) <=> x IN functions s [sufficient] by REWRITE_TAC [functions; Eqaxioms_DEF; IN_UNION; IN_INSERT; NOT_IN_EMPTY], sufficient2;
qed by ONCE_REWRITE_TAC [EXTENSION], sufficient;
|miz}));;

let INTERPRETATION_EQAXIOMS = Miz3_inline.prove
 (`interpretation (language s) M =
   interpretation (language (s UNION (Eqaxioms (language s)))) M`,
  ("@binding:Logic/fole.ml:998:4:INTERPRETATION_EQAXIOMS:0", {miz|parameter s be form->bool;
parameter M be (?205479->bool)#(num->(?205479)list->?205479)#(num->(?205479)list->bool);
interpretation (language s) M <=>
interpretation (language (s UNION Eqaxioms (language s))) M
proof
  (forall f l.
       f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M) <=>
  (forall f l.
       f,LENGTH l IN
       functions s UNION functions (Eqaxioms (functions s,predicates s)) /\
       ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M) [sufficient2] by REWRITE_TAC [GSYM language; FUNCTIONS_EQAXIOM; UNION_IDEMPOT];
  (forall f l.
       f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M) <=>
  (forall f l.
       f,LENGTH l IN
       functions (s UNION Eqaxioms (functions s,predicates s)) /\
       ALL (\x. x IN Dom M) l
       ==> Fun M f l IN Dom M) [sufficient] by REWRITE_TAC [FUNCTIONS_UNION], sufficient2;
qed by REWRITE_TAC [interpretation; language], sufficient;
|miz}));;

let TERMS_SUBSET = Miz3_inline.prove
 (`!f1 f2. f1 SUBSET f2 ==> terms f1 SUBSET terms f2`,
  ("@binding:Logic/fole.ml:1006:4:TERMS_SUBSET:0", {miz|forall f1 f2. f1 SUBSET f2 ==> terms f1 SUBSET terms f2
proof
  let f1 f2 be num#num->bool;
  assume f1 SUBSET f2 [hyp];
  (forall x. terms f2 (V x)) /\
  (forall f l.
       f,LENGTH l IN f1 /\ ALL (\x. terms f2 x) l ==> terms f2 (Fn f l)) [sufficient2]
  proof
    thus forall x. terms f2 (V x) by (ONCE_REWRITE_TAC [terms_CASES] THEN MESON_TAC []), hyp;
    thus forall f l.
        f,LENGTH l IN f1 /\ ALL (\x. terms f2 x) l ==> terms f2 (Fn f l)
    proof
      let f be num;
      let l be (term)list;
      assume f,LENGTH l IN f1 /\ ALL (\x. terms f2 x) l [hyp2];
      now [sufficient5]
        assume ALL (terms f2) l [hyp3];
        thus exists f' l'.
            Fn f l = Fn f' l' /\ f',LENGTH l' IN f2 /\ ALL (terms f2) l' by ASM_MESON_TAC [SUBSET], hyp, hyp2, hyp3;
      end;
      exists f' l'.
          Fn f l = Fn f' l' /\ f',LENGTH l' IN f2 /\ ALL (terms f2) l' [sufficient4] by RULE_ASSUM_TAC (CONV_RULE (ONCE_DEPTH_CONV ETA_CONV)), hyp, hyp2, sufficient5;
      (exists x. Fn f l = V x) \/
      (exists f' l'.
           Fn f l = Fn f' l' /\ f',LENGTH l' IN f2 /\ ALL (terms f2) l') [sufficient3] by DISJ2_TAC, hyp, hyp2, sufficient4;
    qed by ONCE_REWRITE_TAC [terms_CASES], sufficient3;
  end;
  forall x. terms f1 x ==> terms f2 x [sufficient] by MATCH_MP_TAC terms_INDUCT, sufficient2;
qed by REWRITE_TAC [SUBSET; IN], sufficient;
|miz}));;

let EQAXIOMS_UNION = Miz3_inline.prove
 (`Eqaxioms (language (s UNION t)) =
   Eqaxioms (language s) UNION Eqaxioms (language t)`,
  ("@binding:Logic/fole.ml:1015:4:EQAXIOMS_UNION:0", {miz|parameter s t be form->bool;
Eqaxioms (language (s UNION t)) =
Eqaxioms (language s) UNION Eqaxioms (language t)
proof
  forall x.
      x = !! 0 (V 0 === V 0) \/
      x =
      !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
      x IN {Eqaxiom_Func fa | fa IN functions s \/ fa IN functions t} \/
      x IN {Eqaxiom_Pred pa | pa IN predicates s \/ pa IN predicates t} <=>
      (x = !! 0 (V 0 === V 0) \/
       x =
       !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
       x IN {Eqaxiom_Func fa | fa IN functions s} \/
       x IN {Eqaxiom_Pred pa | pa IN predicates s}) \/
      x = !! 0 (V 0 === V 0) \/
      x =
      !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
      x IN {Eqaxiom_Func fa | fa IN functions t} \/
      x IN {Eqaxiom_Pred pa | pa IN predicates t} [sufficient2] by (REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC []);
  {!! 0 (V 0 === V 0)} UNION
  {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
  {Eqaxiom_Func fa | fa IN functions s UNION functions t} UNION
  {Eqaxiom_Pred pa | pa IN predicates s UNION predicates t} =
  ({!! 0 (V 0 === V 0)} UNION
   {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
   {Eqaxiom_Func fa | fa IN functions s} UNION
   {Eqaxiom_Pred pa | pa IN predicates s}) UNION
  {!! 0 (V 0 === V 0)} UNION
  {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
  {Eqaxiom_Func fa | fa IN functions t} UNION
  {Eqaxiom_Pred pa | pa IN predicates t} [sufficient] by REWRITE_TAC [EXTENSION; IN_INSERT; IN_UNION; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [Eqaxioms_DEF; language; FUNCTIONS_UNION; PREDICATES_UNION], sufficient;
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
p IN Eqaxioms (language s)
==> s = {} \/ (exists q. q IN s /\ p IN Eqaxioms (language {q}))
proof
  p = !! 0 (V 0 === V 0) \/
  p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
  (exists fa.
       (exists t. (exists f. f IN s /\ t = functions_form f) /\ fa IN t) /\
       p = Eqaxiom_Func fa) \/
  (exists pa.
       (exists t. (exists f. f IN s /\ t = predicates_form f) /\ pa IN t) /\
       p = Eqaxiom_Pred pa)
  ==> (forall x. ~(x IN s)) \/
      (exists q.
           q IN s /\
           (p = !! 0 (V 0 === V 0) \/
            p =
            !! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
            (exists fa.
                 (exists t.
                      (exists f. f IN {q} /\ t = functions_form f) /\
                      fa IN t) /\
                 p = Eqaxiom_Func fa) \/
            (exists pa.
                 (exists t.
                      (exists f. f IN {q} /\ t = predicates_form f) /\
                      pa IN t) /\
                 p = Eqaxiom_Pred pa))) [sufficient6] by (REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC []);
  p = !! 0 (V 0 === V 0) \/
  p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
  (exists fa. fa IN functions s /\ p = Eqaxiom_Func fa) \/
  (exists pa. pa IN predicates s /\ p = Eqaxiom_Pred pa)
  ==> (forall x. ~(x IN s)) \/
      (exists q.
           q IN s /\
           (p = !! 0 (V 0 === V 0) \/
            p =
            !! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
            (exists fa. fa IN functions {q} /\ p = Eqaxiom_Func fa) \/
            (exists pa. pa IN predicates {q} /\ p = Eqaxiom_Pred pa))) [sufficient5] by REWRITE_TAC [functions; predicates; IN_UNIONS; IN_ELIM_THM], sufficient6;
  p = !! 0 (V 0 === V 0) \/
  p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
  (exists fa. fa IN functions s /\ p = Eqaxiom_Func fa) \/
  (exists pa. pa IN predicates s /\ p = Eqaxiom_Pred pa)
  ==> (forall x. x IN s <=> x IN {}) \/
      (exists q.
           q IN s /\
           (p = !! 0 (V 0 === V 0) \/
            p =
            !! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
            (exists fa. fa IN functions {q} /\ p = Eqaxiom_Func fa) \/
            (exists pa. pa IN predicates {q} /\ p = Eqaxiom_Pred pa))) [sufficient4] by REWRITE_TAC [NOT_IN_EMPTY], sufficient5;
  p = !! 0 (V 0 === V 0) \/
  p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
  p IN {Eqaxiom_Func fa | fa IN functions s} \/
  p IN {Eqaxiom_Pred pa | pa IN predicates s}
  ==> (forall x. x IN s <=> x IN {}) \/
      (exists q.
           q IN s /\
           (p = !! 0 (V 0 === V 0) \/
            p =
            !! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
            p IN {Eqaxiom_Func fa | fa IN functions {q}} \/
            p IN {Eqaxiom_Pred pa | pa IN predicates {q}})) [sufficient3] by REWRITE_TAC [IN_ELIM_THM], sufficient4;
  p = !! 0 (V 0 === V 0) \/
  p = !! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
  p IN {Eqaxiom_Func fa | fa IN functions s} \/
  p IN {Eqaxiom_Pred pa | pa IN predicates s}
  ==> s = {} \/
      (exists q.
           q IN s /\
           (p = !! 0 (V 0 === V 0) \/
            p =
            !! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2))) \/
            p IN {Eqaxiom_Func fa | fa IN functions {q}} \/
            p IN {Eqaxiom_Pred pa | pa IN predicates {q}})) [sufficient2] by REWRITE_TAC [EXTENSION], sufficient3;
  p IN
  {!! 0 (V 0 === V 0)} UNION
  {!! 0 (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
  {Eqaxiom_Func fa | fa IN functions s} UNION
  {Eqaxiom_Pred pa | pa IN predicates s}
  ==> s = {} \/
      (exists q.
           q IN s /\
           p IN
           {!! 0 (V 0 === V 0)} UNION
           {!! 0
            (!! 1 (!! 2 (V 0 === V 1 --> V 2 === V 1 --> V 0 === V 2)))} UNION
           {Eqaxiom_Func fa | fa IN functions {q}} UNION
           {Eqaxiom_Pred pa | pa IN predicates {q}}) [sufficient] by REWRITE_TAC [IN_INSERT; IN_UNION; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [Eqaxioms_DEF; language], sufficient;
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
(forall t.
     FINITE t /\ t SUBSET s
     ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
          interpretation (language s) M /\
          ~(Dom M = {}) /\
          normal (functions s) M /\
          M satisfies t))
==> (forall t.
         FINITE t /\ t SUBSET s
         ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
              interpretation (language t) M /\
              ~(Dom M = {}) /\
              normal (functions t) M /\
              M satisfies t))
proof
  forall t.
      FINITE t /\ t SUBSET s
      ==> (!(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
           interpretation (language s) M /\
           ~(Dom M = {}) /\
           normal (functions s) M /\
           M satisfies t
           ==> interpretation (language t) M /\
               ~(Dom M = {}) /\
               normal (functions t) M /\
               M satisfies t) [sufficient]
  proof
    let t be form->bool;
    assume FINITE t /\ t SUBSET s [hyp];
    FINITE t [part] by MESON_TAC, hyp;
    t SUBSET s [part2] by MESON_TAC, hyp;
    let M be (A->bool)#(num->(A)list->A)#(num->(A)list->bool);
    (forall f l.
         f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
         ==> Fun M f l IN Dom M) /\
    ~(Dom M = {}) /\
    (forall s' t v.
         valuation M v /\
         s' IN terms (functions s) /\
         t IN terms (functions s)
         ==> (holds M v (s' === t) <=> termval M v s' = termval M v t)) /\
    M satisfies t
    ==> (forall f l.
             f,LENGTH l IN functions t /\ ALL (\x. x IN Dom M) l
             ==> Fun M f l IN Dom M) /\
        ~(Dom M = {}) /\
        (forall s t' v.
             valuation M v /\
             s IN terms (functions t) /\
             t' IN terms (functions t)
             ==> (holds M v (s === t') <=> termval M v s = termval M v t')) /\
        M satisfies t [sufficient2]
    proof
      assume (forall f l.
           f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M) /\
      ~(Dom M = {}) /\
      (forall s' t v.
           valuation M v /\
           s' IN terms (functions s) /\
           t IN terms (functions s)
           ==> (holds M v (s' === t) <=> termval M v s' = termval M v t)) /\
      M satisfies t [hyp2];
      forall f l.
          f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l
          ==> Fun M f l IN Dom M [part3] by MESON_TAC, hyp2;
      ~(Dom M = {}) [part4] by MESON_TAC, hyp2;
      forall s' t v.
          valuation M v /\
          s' IN terms (functions s) /\
          t IN terms (functions s)
          ==> (holds M v (s' === t) <=> termval M v s' = termval M v t) [part5] by MESON_TAC, hyp2;
      M satisfies t [part6] by MESON_TAC, hyp2;
      now [first]
        let f be num;
        let l be (A)list;
        assume f,LENGTH l IN functions t [hyp3];
        assume ALL (\x. x IN Dom M) l [hyp4];
        thus Fun M f l IN Dom M
        proof
          f,LENGTH l IN functions s /\ ALL (\x. x IN Dom M) l [sufficient4] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET; FUNCTIONS_SUBSET; TERMS_SUBSET]), part, part2, part3, part4, part5, part6, hyp3, hyp4;
        qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, hyp3, hyp4, sufficient4;
      end;
      now [second]
        let s' t' be term;
        let v be num->A;
        assume valuation M v [hyp5];
        assume s' IN terms (functions t) [hyp6];
        assume t' IN terms (functions t) [hyp7];
        thus holds M v (s' === t') <=> termval M v s' = termval M v t'
        proof
          valuation M v /\ s' IN terms (functions s) /\ t' IN terms (functions s) [sufficient5] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET; FUNCTIONS_SUBSET; TERMS_SUBSET]), part, part2, part3, part4, part5, part6, hyp5, hyp6, hyp7;
        qed by FIRST_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, hyp5, hyp6, hyp7, sufficient5;
      end;
      (forall f l.
           f,LENGTH l IN functions t /\ ALL (\x. x IN Dom M) l
           ==> Fun M f l IN Dom M) /\
      (forall s t' v.
           valuation M v /\
           s IN terms (functions t) /\
           t' IN terms (functions t)
           ==> (holds M v (s === t') <=> termval M v s = termval M v t')) [sufficient3] by REPEAT STRIP_TAC, part, part2, part3, part4, part5, part6, first, second;
    qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, part6, sufficient3;
  qed by REWRITE_TAC [interpretation; normal; language], sufficient2;
qed by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(!t. P t ==> !M. Q t M ==> R t M)\\n     ==> (!t. P t ==> ?M. Q t M) ==> (!t. P t ==> ?M. R t M)\"),\n      (MESON_TAC [])) in\nMATCH_MP_TAC lemma", sufficient;
|miz}));;

let COMPACT_LS_NORM_LEMMA2a = Miz3_inline.prove
 (`FINITE t /\ t SUBSET Eqaxioms (language s)
   ==> ?s0. FINITE s0 /\ s0 SUBSET s /\ t SUBSET Eqaxioms (language s0)`,
  ("@binding:Logic/fole.ml:1058:4:COMPACT_LS_NORM_LEMMA2a:0", {miz|parameter s t be form->bool;
FINITE t /\ t SUBSET Eqaxioms (language s)
==> (?s0. FINITE s0 /\ s0 SUBSET s /\ t SUBSET Eqaxioms (language s0)) [1]
proof
  (FINITE :(form->bool)->bool) {} /\ {} SUBSET s [2]
    by REWRITE_TAC [EMPTY_SUBSET; FINITE_RULES];
  ?s0. FINITE s0 /\ s0 SUBSET s [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "EMPTY:form->bool")),2;
  !p s'.
      (s' SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                s' SUBSET Eqaxioms (language s0)))
      ==> p IN Eqaxioms (language s) /\ s' SUBSET Eqaxioms (language s)
      ==> (?s0.
               FINITE s0 /\
               s0 SUBSET s /\
               p IN Eqaxioms (language s0) /\
               s' SUBSET Eqaxioms (language s0)) [4]
  proof
    let p be form;
    !t.
    (t SUBSET Eqaxioms (language s)
    ==> (?s0. FINITE s0 /\ s0 SUBSET s /\ t SUBSET Eqaxioms (language s0)))
    ==> p IN Eqaxioms (language s) /\ t SUBSET Eqaxioms (language s)
    ==> (?s0.
       FINITE s0 /\
       s0 SUBSET s /\
       p IN Eqaxioms (language s0) /\
       t SUBSET Eqaxioms (language s0)) [5]
    proof
      let t be form->bool;
      (t SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                t SUBSET Eqaxioms (language s0)))
      ==> p IN Eqaxioms (language s) /\ t SUBSET Eqaxioms (language s)
      ==> (?s0.
               FINITE s0 /\
               s0 SUBSET s /\
               p IN Eqaxioms (language s0) /\
               t SUBSET Eqaxioms (language s0)) [6]
      proof
        assume t SUBSET Eqaxioms (language s)
               ==> (?s0.
                        FINITE s0 /\
                        s0 SUBSET s /\
                        t SUBSET Eqaxioms (language s0)) [7];
        !s0.
            t SUBSET Eqaxioms (language s0)
            ==> s0 SUBSET s
            ==> FINITE s0
            ==> p IN Eqaxioms (language s)
            ==> (?s0.
                     FINITE s0 /\
                     s0 SUBSET s /\
                     p IN Eqaxioms (language s0) /\
                     t SUBSET Eqaxioms (language s0)) [8]
        proof
          let s0 be form->bool;
          assume t SUBSET Eqaxioms (language s0) [9];
          assume s0 SUBSET s [10];
          assume FINITE s0 [11];
          s = {}
          ==> p IN Eqaxioms (language s)
          ==> (?s0.
                   FINITE s0 /\
                   s0 SUBSET s /\
                   p IN Eqaxioms (language s0) /\
                   t SUBSET Eqaxioms (language s0)) [12]
          proof
            assume s = {} [13];
            p IN Eqaxioms (language {})
            ==> (?s0.
                     FINITE s0 /\
                     s0 SUBSET {} /\
                     p IN Eqaxioms (language s0) /\
                     t SUBSET Eqaxioms (language s0)) [14]
            proof
              assume p IN Eqaxioms (language {}) [15];
              s0 SUBSET {} /\ p IN Eqaxioms (language s0) [16]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [EQAXIOMS_SUBSET; SUBSET; EMPTY_SUBSET]),11,10,9,13,15;
              FINITE s0 /\
              s0 SUBSET {} /\
              p IN Eqaxioms (language s0) /\
              t SUBSET Eqaxioms (language s0) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,13,15,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "s0:form->bool")),11,10,9,13,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,13,14;
          ~(s = {})
          ==> p IN Eqaxioms (language s)
          ==> (?s0.
                   FINITE s0 /\
                   s0 SUBSET s /\
                   p IN Eqaxioms (language s0) /\
                   t SUBSET Eqaxioms (language s0)) [18]
          proof
            assume ~(s = {}) [19];
            !q.
                p IN Eqaxioms (language {q})
                ==> q IN s
                ==> (?s0.
                         FINITE s0 /\
                         s0 SUBSET s /\
                         p IN Eqaxioms (language s0) /\
                         t SUBSET Eqaxioms (language s0)) [20]
            proof
              let q be form;
              assume p IN Eqaxioms (language {q}) [21];
              assume q IN s [22];
              t SUBSET Eqaxioms (language s0)
              ==> t SUBSET
                  Eqaxioms (language {q}) UNION Eqaxioms (language s0) [23]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),11,10,19,22,21;
              t SUBSET
              Eqaxioms (language {q}) UNION Eqaxioms (language s0) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET Eqaxioms (language s0)")),11,10,9,19,22,21,23;
              p IN Eqaxioms (language ({q} UNION s0)) /\
              t SUBSET Eqaxioms (language ({q} UNION s0)) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EQAXIOMS_UNION; IN_UNION]),11,10,9,19,22,21,24;
              (FINITE :(form->bool)->bool) {} /\
              {} SUBSET s /\
              p IN Eqaxioms (language ({q} UNION s0)) /\
              t SUBSET Eqaxioms (language ({q} UNION s0)) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_RULES; EMPTY_SUBSET]),11,10,9,19,22,21,25;
              FINITE ({q} UNION s0) /\
              {q} UNION s0 SUBSET s /\
              p IN Eqaxioms (language ({q} UNION s0)) /\
              t SUBSET Eqaxioms (language ({q} UNION s0)) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(x INSERT s SUBSET t <=> x IN t /\\\\ s SUBSET t) /\\\\\\n     (u UNION s SUBSET t <=> u SUBSET t /\\\\ s SUBSET t)\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [FINITE_INSERT; FINITE_UNION; lemma]"),11,10,9,19,22,21,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{(q:form)} UNION s0")),11,10,9,19,22,21,27;
            (?q. q IN s /\ p IN Eqaxioms (language {q}))
            ==> (?s0.
                     FINITE s0 /\
                     s0 SUBSET s /\
                     p IN Eqaxioms (language s0) /\
                     t SUBSET Eqaxioms (language s0)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:form") STRIP_ASSUME_TAC)),11,10,9,19,20;
            s = {} \/ (?q. q IN s /\ p IN Eqaxioms (language {q}))
            ==> (?s0.
                     FINITE s0 /\
                     s0 SUBSET s /\
                     p IN Eqaxioms (language s0) /\
                     t SUBSET Eqaxioms (language s0)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,10,9,19,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP IN_EQAXIOMS))),11,10,9,19,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:form->bool = EMPTY")),11,10,9,12,18;
        (?s0.
             FINITE s0 /\
             s0 SUBSET s /\
             t SUBSET Eqaxioms (language s0))
        ==> p IN Eqaxioms (language s)
        ==> (?s0.
                 FINITE s0 /\
                 s0 SUBSET s /\
                 p IN Eqaxioms (language s0) /\
                 t SUBSET Eqaxioms (language s0)) [30]
          by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s0:form->bool") STRIP_ASSUME_TAC)),8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (ANTE_RES_THEN MP_TAC))),7,30;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "t:form->bool")),5;
  !x s'.
      (s' SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                s' SUBSET Eqaxioms (language s0)))
      ==> x IN Eqaxioms (language s) /\ s' SUBSET Eqaxioms (language s)
      ==> (?s0.
               FINITE s0 /\
               s0 SUBSET s /\
               x IN Eqaxioms (language s0) /\
               s' SUBSET Eqaxioms (language s0)) [31]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "p:form")),4;
  !x s'.
      (s' SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                s' SUBSET Eqaxioms (language s0)))
      ==> x INSERT s' SUBSET Eqaxioms (language s)
      ==> (?s0.
               FINITE s0 /\
               s0 SUBSET s /\
               x INSERT s' SUBSET Eqaxioms (language s0)) [32]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(x INSERT s SUBSET t <=> x IN t /\\\\ s SUBSET t) /\\\\\\n     (u UNION s SUBSET t <=> u SUBSET t /\\\\ s SUBSET t)\"),\n      (SET_TAC [])) in\nREWRITE_TAC [lemma]"),31;
  (?s0. FINITE s0 /\ s0 SUBSET s) /\
  (!x s'.
       (s' SUBSET Eqaxioms (language s)
        ==> (?s0.
                 FINITE s0 /\
                 s0 SUBSET s /\
                 s' SUBSET Eqaxioms (language s0)))
       ==> x INSERT s' SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                x INSERT s' SUBSET Eqaxioms (language s0))) [33]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,32;
  ({} SUBSET Eqaxioms (language s)
   ==> (?s0.
            FINITE s0 /\
            s0 SUBSET s /\
            {} SUBSET Eqaxioms (language s0))) /\
  (!x s'.
       (s' SUBSET Eqaxioms (language s)
        ==> (?s0.
                 FINITE s0 /\
                 s0 SUBSET s /\
                 s' SUBSET Eqaxioms (language s0)))
       ==> x INSERT s' SUBSET Eqaxioms (language s)
       ==> (?s0.
                FINITE s0 /\
                s0 SUBSET s /\
                x INSERT s' SUBSET Eqaxioms (language s0))) [34]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EMPTY_SUBSET]),33;
  !t.
      FINITE t
      ==> t SUBSET Eqaxioms (language s)
      ==> (?s0.
               FINITE s0 /\
               s0 SUBSET s /\
               t SUBSET Eqaxioms (language s0)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),34;
  FINITE t
  ==> t SUBSET Eqaxioms (language s)
  ==> (?s0.
           FINITE s0 /\ s0 SUBSET s /\ t SUBSET Eqaxioms (language s0)) [36]
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "t:form->bool"), (parse_term "t:form->bool"))),35;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),36;
|miz}));;

let COMPACT_LS_NORM_LEMMA2 = Miz3_inline.prove
 (`!t. FINITE t /\ t SUBSET s UNION (Eqaxioms (language s))
       ==> ?u. t SUBSET (u UNION (Eqaxioms (language u))) /\
               FINITE u /\ u SUBSET s`,
  ("@binding:Logic/fole.ml:1088:4:COMPACT_LS_NORM_LEMMA2:0", {miz|parameter s be form->bool;
!t. (FINITE t /\ t SUBSET s UNION Eqaxioms (language s)
==> (exists u.
         t SUBSET u UNION Eqaxioms (language u) /\
         FINITE u /\
         u SUBSET s))
proof
  let t be form->bool;
  now [sufficient]
    assume FINITE t [hyp];
    thus t SUBSET s UNION Eqaxioms (language s)
    ==> (exists u.
             t SUBSET u UNION Eqaxioms (language u) /\
             FINITE u /\
             u SUBSET s)
    proof
      now [sufficient3]
        let b be form->bool;
        thus (exists s1.
             t = b UNION s1 /\ b SUBSET s /\ s1 SUBSET Eqaxioms (language s))
        ==> (exists u.
                 t SUBSET u UNION Eqaxioms (language u) /\
                 FINITE u /\
                 u SUBSET s)
        proof
          now [sufficient4]
            let e be form->bool;
            thus t = b UNION e /\ b SUBSET s /\ e SUBSET Eqaxioms (language s)
            ==> (exists u.
                     t SUBSET u UNION Eqaxioms (language u) /\
                     FINITE u /\
                     u SUBSET s)
            proof
              now [sufficient5]
                assume FINITE (b UNION e) [hyp2];
                thus b SUBSET s /\ e SUBSET Eqaxioms (language s)
                ==> (exists u.
                         b UNION e SUBSET u UNION Eqaxioms (language u) /\
                         FINITE u /\
                         u SUBSET s)
                proof
                  now [sufficient8]
                    assume FINITE b [hyp3];
                    assume b SUBSET s [hyp4];
                    thus FINITE e /\ e SUBSET Eqaxioms (language s)
                    ==> (exists u.
                             b UNION e SUBSET u UNION Eqaxioms (language u) /\
                             FINITE u /\
                             u SUBSET s)
                    proof
                      now [sufficient10]
                        let s0 be form->bool;
                        assume FINITE s0 [hyp5];
                        assume s0 SUBSET s [hyp6];
                        assume e SUBSET Eqaxioms (language s0) [hyp7];
                        thus exists u.
                            b UNION e SUBSET u UNION Eqaxioms (language u) /\
                            FINITE u /\
                            u SUBSET s
                        proof
                          take b UNION s0;
                          b SUBSET (b UNION s0) UNION Eqaxioms (language (b UNION s0)) /\
                          e SUBSET (b UNION s0) UNION Eqaxioms (language (b UNION s0)) [sufficient11]
                          proof
                            thus b SUBSET (b UNION s0) UNION Eqaxioms (language (b UNION s0)) by SET_TAC [], hyp3, hyp4, hyp5, hyp6, hyp7;
                            thus e SUBSET (b UNION s0) UNION Eqaxioms (language (b UNION s0))
                            proof
                              e SUBSET
                              (b UNION s0) UNION Eqaxioms (language b) UNION Eqaxioms (language s0) [sufficient12] by SET_TAC, hyp7;
                            qed by REWRITE_TAC [EQAXIOMS_UNION], sufficient12;
                          end;
                        qed by exec_tactic "let slemma1 =\n  prove\n    ((parse_term \"(s UNION t) SUBSET u <=> s SUBSET u /\\\\ t SUBSET u\"),\n      (SET_TAC [])) in\nASM_REWRITE_TAC [slemma1; FINITE_UNION]", hyp3, hyp4, hyp5, hyp6, hyp7, sufficient11;
                      end;
                      (exists s0.
                           FINITE s0 /\ s0 SUBSET s /\ e SUBSET Eqaxioms (language s0))
                      ==> (exists u.
                               b UNION e SUBSET u UNION Eqaxioms (language u) /\
                               FINITE u /\
                               u SUBSET s) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `s0:form->bool` STRIP_ASSUME_TAC), hyp3, hyp4, sufficient10;
                    qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA2a)), hyp3, hyp4, sufficient9;
                  end;
                  FINITE b /\ FINITE e
                  ==> b SUBSET s /\ e SUBSET Eqaxioms (language s)
                  ==> (exists u.
                           b UNION e SUBSET u UNION Eqaxioms (language u) /\
                           FINITE u /\
                           u SUBSET s) [sufficient7] by DISCH_THEN
                    (fun th1 ->
                       DISCH_THEN
                         (fun th2 ->
                            then_
                              (then_ (ASSUME_TAC (CONJUNCT1 th1)) (ASSUME_TAC (CONJUNCT1 th2)))
                              (MP_TAC (CONJ (CONJUNCT2 th1) (CONJUNCT2 th2))))), sufficient8;
                  FINITE (b UNION e)
                  ==> b SUBSET s /\ e SUBSET Eqaxioms (language s)
                  ==> (exists u.
                           b UNION e SUBSET u UNION Eqaxioms (language u) /\
                           FINITE u /\
                           u SUBSET s) [sufficient6] by REWRITE_TAC [FINITE_UNION], sufficient7;
                qed by MATCH_MP_TAC, sufficient6, hyp2;
              end;
            qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC), hyp, sufficient5;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `e:form->bool` MP_TAC), hyp, sufficient4;
      end;
      (exists s0 s1.
           t = s0 UNION s1 /\ s0 SUBSET s /\ s1 SUBSET Eqaxioms (language s))
      ==> (exists u.
               t SUBSET u UNION Eqaxioms (language u) /\
               FINITE u /\
               u SUBSET s) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `b:form->bool` MP_TAC), hyp, sufficient3;
    qed by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(s:A->bool) SUBSET (t UNION u)\\n     ==> ?s0 s1. (s = s0 UNION s1) /\\\\ s0 SUBSET t /\\\\ s1 SUBSET u\"),\n      (then_\n         (DISCH_THEN\n            (fun th ->\n               then_\n                 (then_ (EXISTS_TAC (parse_term \"(s:A->bool) INTER t\"))\n                    (EXISTS_TAC (parse_term \"(s:A->bool) INTER u\")))\n                 (MP_TAC th))) (SET_TAC []))) in\nDISCH_THEN ((o) MP_TAC (MATCH_MP lemma))", hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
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
(forall t.
     FINITE t /\ t SUBSET s
     ==> (exists M.
              interpretation (language s) M /\
              ~(Dom M = ({} :A->bool)) /\
              normal (functions s) M /\
              M satisfies t))
==> (exists C.
         interpretation (language s) C /\
         ~(Dom C = ({} :term->bool)) /\
         normal (functions s) C /\
         C satisfies s)
proof
  (forall t.
       FINITE t /\ t SUBSET s
       ==> (exists M.
                interpretation (language t) M /\
                ~(Dom M = ({} :A->bool)) /\
                M satisfies t UNION Eqaxioms (language t)))
  ==> (exists C.
           interpretation (language s) C /\
           ~(Dom C = ({} :term->bool)) /\
           C satisfies s UNION Eqaxioms (language s)) [sufficient2]
  proof
    assume forall t.
        FINITE t /\ t SUBSET s
        ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language t) M /\
             ~(Dom M = {}) /\
             M satisfies t UNION Eqaxioms (language t)) [hyp];
    exists s'.
        s SUBSET s' /\
        (exists C.
             (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
             (language s')
             C /\
             ~(Dom C = {}) /\
             C satisfies s UNION Eqaxioms (language s)) [sufficient3]
    proof
      take s UNION Eqaxioms (language s);
      forall t.
          FINITE t /\ t SUBSET s UNION Eqaxioms (language s)
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language (s UNION Eqaxioms (language s))) M /\
               ~(Dom M = {}) /\
               M satisfies t) [sufficient5]
      proof
        let t be form->bool;
        now [sufficient7]
          let u be form->bool;
          assume t SUBSET u UNION Eqaxioms (language u) [hyp2];
          thus FINITE u /\ u SUBSET s
          ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
               interpretation (language (s UNION Eqaxioms (language s))) M /\
               ~(Dom M = {}) /\
               M satisfies t)
          proof
            now [sufficient8]
              assume FINITE u [hyp3];
              assume u SUBSET s [hyp4];
              thus FINITE u /\ u SUBSET s
              ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                   interpretation (language (s UNION Eqaxioms (language s))) M /\
                   ~(Dom M = {}) /\
                   M satisfies t)
              proof
                (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 interpretation (language s) M /\
                 ~(Dom M = {}) /\
                 M satisfies u UNION Eqaxioms (language u))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language s) M /\ ~(Dom M = {}) /\ M satisfies t) [sufficient14] by (REWRITE_TAC [satisfies] THEN ASM_MESON_TAC [SUBSET]), hyp2, hyp3, hyp4;
                (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 interpretation (language s) M /\
                 ~(Dom M = {}) /\
                 M satisfies u UNION Eqaxioms (language u))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language (s UNION Eqaxioms (language s))) M /\
                     ~(Dom M = {}) /\
                     M satisfies t) [sufficient13] by REWRITE_TAC [GSYM INTERPRETATION_EQAXIOMS], sufficient14;
                (u UNION Eqaxioms (language u) SUBSET u UNION Eqaxioms (language u)
                 ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                      interpretation (language s) M /\
                      ~(Dom M = {}) /\
                      M satisfies u UNION Eqaxioms (language u)))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language (s UNION Eqaxioms (language s))) M /\
                     ~(Dom M = {}) /\
                     M satisfies t) [sufficient12] by REWRITE_TAC [SUBSET_REFL], sufficient13;
                (forall s'.
                     u UNION Eqaxioms (language u) SUBSET u UNION Eqaxioms (language u)
                     ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                          interpretation (language s') M /\
                          ~(Dom M = {}) /\
                          M satisfies u UNION Eqaxioms (language u)))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language (s UNION Eqaxioms (language s))) M /\
                     ~(Dom M = {}) /\
                     M satisfies t) [sufficient11] by DISCH_THEN ((o) MP_TAC (SPEC `s:form->bool`)), hyp2, hyp3, hyp4, sufficient12;
                (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 interpretation (language (u UNION Eqaxioms (language u))) M /\
                 ~(Dom M = {}) /\
                 M satisfies u UNION Eqaxioms (language u))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language (s UNION Eqaxioms (language s))) M /\
                     ~(Dom M = {}) /\
                     M satisfies t) [sufficient10] by DISCH_THEN
                  ((o) MP_TAC
                     (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] INTERPRETATION_MODIFY_LANGUAGE))), hyp2, hyp3, hyp4, sufficient11;
                (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                 interpretation (language u) M /\
                 ~(Dom M = {}) /\
                 M satisfies u UNION Eqaxioms (language u))
                ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
                     interpretation (language (s UNION Eqaxioms (language s))) M /\
                     ~(Dom M = {}) /\
                     M satisfies t) [sufficient9] by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [INTERPRETATION_EQAXIOMS], hyp2, hyp3, hyp4, sufficient10;
              qed by DISCH_THEN (fun th -> FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP th))), hyp, hyp2, hyp3, hyp4, sufficient9;
            end;
          qed by DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th)), hyp, hyp2, sufficient8;
        end;
        (exists u.
             t SUBSET u UNION Eqaxioms (language u) /\ FINITE u /\ u SUBSET s)
        ==> (?(M :(A->bool)#(num->(A)list->A)#(num->(A)list->bool)).
             interpretation (language (s UNION Eqaxioms (language s))) M /\
             ~(Dom M = {}) /\
             M satisfies t) [sufficient6] by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, sufficient7;
      qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA2)), hyp, sufficient6;
      exists C.
          (interpretation :(num#num->bool)#(num#num->bool)->(term->bool)#(num->(term)list->term)#(num->(term)list->bool)->bool)
          (language (s UNION Eqaxioms (language s)))
          C /\
          ~(Dom C = {}) /\
          C satisfies s UNION Eqaxioms (language s) [sufficient4] by MATCH_MP_TAC COMPACT_LS, sufficient5;
    qed by REWRITE_TAC [SUBSET_UNION], sufficient4;
  qed by MATCH_MP_TAC INTERPRETATION_RESTRICT_LANGUAGE, sufficient3;
  (forall t.
       FINITE t /\ t SUBSET s
       ==> (exists M.
                interpretation (language t) M /\
                ~(Dom M = ({} :A->bool)) /\
                normal (functions t) M /\
                M satisfies t))
  ==> (exists C.
           interpretation (language s) C /\
           ~(Dom C = ({} :term->bool)) /\
           normal (functions s) C /\
           C satisfies s) [sufficient] by REWRITE_TAC [NORMAL_THM], sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP COMPACT_LS_NORM_LEMMA1)), sufficient;
|miz}));;

(* ========================================================================= *)
(* Probability measure spaces: sigma-algebras and probability measures.      *)
(*                                                                           *)
(* Follows Williams "Probability with Martingales" Chapters 1-2.             *)
(* Uses real_sums / ---> / sequentially from Multivariate/realanalysis.ml    *)
(* ========================================================================= *)

needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* Chapter 1: Sigma-algebras and Measure Spaces                              *)
(* ------------------------------------------------------------------------- *)

let sigma_algebra = new_definition
  `sigma_algebra (f:(A->bool)->bool) <=>
   UNIONS f IN f /\
   (!a. a IN f ==> (UNIONS f DIFF a) IN f) /\
   (!s. s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f)`;;

(* Basic properties of sigma-algebras *)

let SIGMA_ALGEBRA_SUBSET = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a. a IN f ==> a SUBSET UNIONS f`,
   ("@binding:Probability/measure.ml:24:4:SIGMA_ALGEBRA_SUBSET:0", {miz|!(f:(A->bool)->bool) a. (a IN f ==> a SUBSET UNIONS f) by (REWRITE_TAC [SUBSET; IN_UNIONS] THEN MESON_TAC []);
|miz}));;

let SIGMA_ALGEBRA_CARRIER = Miz3_inline.prove
  (`!(f:(A->bool)->bool). sigma_algebra f ==> UNIONS f IN f`,
   ("@binding:Probability/measure.ml:28:4:SIGMA_ALGEBRA_CARRIER:0", {miz|!(f:(A->bool)->bool). (sigma_algebra f ==> UNIONS f IN f) by SIMP_TAC [sigma_algebra];
|miz}));;

let SIGMA_ALGEBRA_EMPTY = Miz3_inline.prove
  (`!(f:(A->bool)->bool). sigma_algebra f ==> {} IN f`,
   ("@binding:Probability/measure.ml:32:4:SIGMA_ALGEBRA_EMPTY:0", {miz|!(f:(A->bool)->bool). (sigma_algebra f ==> {} IN f)
proof
  let f be (A->bool)->bool;
  UNIONS f IN f /\
  (forall a. a IN f ==> UNIONS f DIFF a IN f) /\
  (forall s. s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f)
  ==> {} IN f [sufficient]
  proof
    assume UNIONS f IN f /\
    (forall a. a IN f ==> UNIONS f DIFF a IN f) /\
    (forall s. s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f) [hyp];
    {} = UNIONS f DIFF UNIONS f [first] by SET_TAC [], hyp;
    UNIONS f DIFF UNIONS f IN f [second] by ASM_MESON_TAC [], hyp;
  qed by SUBGOAL_THEN `{}:A->bool = UNIONS f DIFF UNIONS f` SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [sigma_algebra], sufficient;
|miz}));;

let SIGMA_ALGEBRA_COMPL = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a.
      sigma_algebra f /\ a IN f ==> (UNIONS f DIFF a) IN f`,
   ("@binding:Probability/measure.ml:39:4:SIGMA_ALGEBRA_COMPL:0", {miz|!(f:(A->bool)->bool) a. (sigma_algebra f /\ a IN f ==> UNIONS f DIFF a IN f) by (REWRITE_TAC [sigma_algebra] THEN MESON_TAC []);
|miz}));;

let SIGMA_ALGEBRA_UNION_COUNTABLE = Miz3_inline.prove
  (`!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f`,
   ("@binding:Probability/measure.ml:44:4:SIGMA_ALGEBRA_UNION_COUNTABLE:0", {miz|!(f:(A->bool)->bool) s. (sigma_algebra f /\ s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f) by (REWRITE_TAC [sigma_algebra] THEN MESON_TAC []);
|miz}));;

let SIGMA_ALGEBRA_UNION = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a UNION b) IN f`,
   ("@binding:Probability/measure.ml:49:4:SIGMA_ALGEBRA_UNION:0", {miz|!(f:(A->bool)->bool) a b. (sigma_algebra f /\ a IN f /\ b IN f ==> a UNION b IN f)
proof
  let f be (A->bool)->bool;
  let a b be A->bool;
  assume sigma_algebra f /\ a IN f /\ b IN f [hyp];
  a UNION b = UNIONS {a, b} [first] by REWRITE_TAC [UNIONS_2];
  UNIONS {a, b} IN f [second]
  proof
    sigma_algebra f /\ {a, b} SUBSET f /\ COUNTABLE {a, b} [sufficient] by (ASM_REWRITE_TAC [COUNTABLE_INSERT; COUNTABLE_EMPTY] THEN ASM SET_TAC []), hyp;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE, sufficient;
qed by SUBGOAL_THEN (parse_term "(a:A->bool) UNION b = UNIONS {a, b}") SUBST1_TAC, hyp, first, second;
|miz}));;

let SIGMA_ALGEBRA_INTER = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a INTER b) IN f`,
   ("@binding:Probability/measure.ml:59:4:SIGMA_ALGEBRA_INTER:0", {miz|!(f:(A->bool)->bool) a b. (sigma_algebra f /\ a IN f /\ b IN f ==> a INTER b IN f)
proof
  let f be (A->bool)->bool;
  let a b be A->bool;
  assume sigma_algebra f /\ a IN f /\ b IN f [hyp];
  a INTER b = UNIONS f DIFF (UNIONS f DIFF a UNION UNIONS f DIFF b) [first]
  proof
    (b IN f ==> b SUBSET UNIONS f)
    ==> (a IN f ==> a SUBSET UNIONS f)
    ==> a INTER b = UNIONS f DIFF (UNIONS f DIFF a UNION UNIONS f DIFF b) [sufficient2] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
    (a IN f ==> a SUBSET UNIONS f)
    ==> a INTER b = UNIONS f DIFF (UNIONS f DIFF a UNION UNIONS f DIFF b) [sufficient] by MP_TAC
      (ISPECL [`f:(A->bool)->bool`; `b:A->bool`]
         SIGMA_ALGEBRA_SUBSET), hyp, sufficient2;
  qed by MP_TAC
    (ISPECL [`f:(A->bool)->bool`; `a:A->bool`]
       SIGMA_ALGEBRA_SUBSET), hyp, sufficient;
  UNIONS f DIFF (UNIONS f DIFF a UNION UNIONS f DIFF b) IN f [second]
  proof
    sigma_algebra f /\ UNIONS f DIFF a IN f /\ UNIONS f DIFF b IN f [sufficient5] by ASM_SIMP_TAC [SIGMA_ALGEBRA_COMPL], hyp;
    UNIONS f DIFF a UNION UNIONS f DIFF b IN f [sufficient4] by MATCH_MP_TAC SIGMA_ALGEBRA_UNION, sufficient5;
    sigma_algebra f /\ UNIONS f DIFF a UNION UNIONS f DIFF b IN f [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient3;
qed by SUBGOAL_THEN
  `(a:A->bool) INTER b =
     UNIONS f DIFF ((UNIONS f DIFF a) UNION (UNIONS f DIFF b))`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let SIGMA_ALGEBRA_DIFF = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a DIFF b) IN f`,
   ("@binding:Probability/measure.ml:73:4:SIGMA_ALGEBRA_DIFF:0", {miz|!(f:(A->bool)->bool) a b. (sigma_algebra f /\ a IN f /\ b IN f ==> a DIFF b IN f)
proof
  let f be (A->bool)->bool;
  let a b be A->bool;
  assume sigma_algebra f /\ a IN f /\ b IN f [hyp];
  a DIFF b = a INTER (UNIONS f DIFF b) [first]
  proof
    (a IN f ==> a SUBSET UNIONS f) ==> a DIFF b = a INTER (UNIONS f DIFF b) [sufficient] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
  qed by MP_TAC
    (ISPECL [`f:(A->bool)->bool`; `a:A->bool`]
       SIGMA_ALGEBRA_SUBSET), hyp, sufficient;
  a INTER (UNIONS f DIFF b) IN f [second]
  proof
    sigma_algebra f /\ a IN f /\ UNIONS f DIFF b IN f [sufficient2] by ASM_SIMP_TAC [SIGMA_ALGEBRA_COMPL], hyp;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_INTER, sufficient2;
qed by SUBGOAL_THEN `(a:A->bool) DIFF b = a INTER (UNIONS f DIFF b)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let SIGMA_ALGEBRA_UNIONS_FINITE = Miz3_inline.prove
  (`!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ FINITE s ==> UNIONS s IN f`,
   ("@binding:Probability/measure.ml:84:4:SIGMA_ALGEBRA_UNIONS_FINITE:0", {miz|!(f:(A->bool)->bool) s. (sigma_algebra f /\ s SUBSET f /\ FINITE s ==> UNIONS s IN f)
proof
  let f s be (A->bool)->bool;
  assume sigma_algebra f /\ s SUBSET f /\ FINITE s [hyp];
  sigma_algebra f /\ s SUBSET f /\ COUNTABLE s [sufficient] by ASM_SIMP_TAC [FINITE_IMP_COUNTABLE], hyp;
qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE, sufficient;
|miz}));;

let INTERS_COMPL_UNIONS = Miz3_inline.prove
  (`!(u:A->bool) s.
      ~(s = {}) /\ (!a. a IN s ==> a SUBSET u)
      ==> INTERS s = u DIFF UNIONS (IMAGE (\a. u DIFF a) s)`,
   ("@binding:Probability/measure.ml:91:4:INTERS_COMPL_UNIONS:0", {miz|!(u:A->bool) s. (~(s = {}) /\ (forall a. a IN s ==> a SUBSET u)
==> INTERS s = u DIFF UNIONS (IMAGE (\a. u DIFF a) s))
proof
  let u be A->bool;
  let s be (A->bool)->bool;
  assume ~(s = {}) /\ (forall a. a IN s ==> a SUBSET u) [hyp];
  forall x. x IN INTERS s <=> x IN u DIFF UNIONS (IMAGE (\a. u DIFF a) s) [sufficient]
  proof
    let x be A;
    (forall t. t IN s ==> x IN t) <=>
    x IN u /\ ~(exists x'. x' IN s /\ x IN u /\ ~(x IN x')) [sufficient2] by ASM_MESON_TAC [MEMBER_NOT_EMPTY; SUBSET], hyp;
  qed by REWRITE_TAC [IN_INTERS; IN_DIFF; IN_UNIONS; EXISTS_IN_IMAGE], sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], hyp, sufficient;
|miz}));;

let SIGMA_ALGEBRA_INTERS_FINITE = Miz3_inline.prove
  (`!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ FINITE s /\ ~(s = {})
      ==> INTERS s IN f`,
   ("@binding:Probability/measure.ml:103:4:SIGMA_ALGEBRA_INTERS_FINITE:0", {miz|!(f:(A->bool)->bool) s. (sigma_algebra f /\ s SUBSET f /\ FINITE s /\ ~(s = {})
==> INTERS s IN f)
proof
  let f s be (A->bool)->bool;
  assume sigma_algebra f /\ s SUBSET f /\ FINITE s /\ ~(s = {}) [hyp];
  INTERS s = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s) [first]
  proof
    forall a. a IN s ==> a SUBSET UNIONS f [sufficient2]
    proof
      let a be A->bool;
      assume a IN s [hyp2];
      a IN f [sufficient3] by ASM SET_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC SIGMA_ALGEBRA_SUBSET, sufficient3;
    ~(s = {}) /\ (forall a. a IN s ==> a SUBSET UNIONS f) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC INTERS_COMPL_UNIONS, sufficient;
  UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [second]
  proof
    IMAGE (\a. UNIONS f DIFF a) s SUBSET f /\
    FINITE (IMAGE (\a. UNIONS f DIFF a) s) [sufficient7]
    proof
      thus IMAGE (\a. UNIONS f DIFF a) s SUBSET f
      proof
        forall x. x IN s ==> UNIONS f DIFF x IN f [sufficient8]
        proof
          let x be A->bool;
          assume x IN s [hyp3];
          sigma_algebra f /\ x IN f [sufficient9] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp3;
        qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient9;
      qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient8;
      thus FINITE (IMAGE (\a. UNIONS f DIFF a) s) by ASM_SIMP_TAC [FINITE_IMAGE], hyp;
    end;
    sigma_algebra f /\
    IMAGE (\a. UNIONS f DIFF a) s SUBSET f /\
    FINITE (IMAGE (\a. UNIONS f DIFF a) s) [sufficient6] by ASM_REWRITE_TAC [], hyp, sufficient7;
    UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [sufficient5] by MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE, sufficient6;
    sigma_algebra f /\ UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient4;
qed by SUBGOAL_THEN
  `INTERS s :A->bool = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* Closure under countable (non-empty) intersection: the De Morgan dual of     *)
(* SIGMA_ALGEBRA_UNION_COUNTABLE, mirroring SIGMA_ALGEBRA_INTERS_FINITE.        *)
let SIGMA_ALGEBRA_INTERS_COUNTABLE = Miz3_inline.prove
  (`!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ COUNTABLE s /\ ~(s = {})
      ==> INTERS s IN f`,
   ("@binding:Probability/measure.ml:127:4:SIGMA_ALGEBRA_INTERS_COUNTABLE:0", {miz|!(f:(A->bool)->bool) s. (sigma_algebra f /\ s SUBSET f /\ COUNTABLE s /\ ~(s = {})
==> INTERS s IN f)
proof
  let f s be (A->bool)->bool;
  assume sigma_algebra f /\ s SUBSET f /\ COUNTABLE s /\ ~(s = {}) [hyp];
  INTERS s = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s) [first]
  proof
    forall a. a IN s ==> a SUBSET UNIONS f [sufficient2]
    proof
      let a be A->bool;
      assume a IN s [hyp2];
      a IN f [sufficient3] by ASM SET_TAC [], hyp, hyp2;
    qed by MATCH_MP_TAC SIGMA_ALGEBRA_SUBSET, sufficient3;
    ~(s = {}) /\ (forall a. a IN s ==> a SUBSET UNIONS f) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC INTERS_COMPL_UNIONS, sufficient;
  UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [second]
  proof
    IMAGE (\a. UNIONS f DIFF a) s SUBSET f /\
    COUNTABLE (IMAGE (\a. UNIONS f DIFF a) s) [sufficient7]
    proof
      thus IMAGE (\a. UNIONS f DIFF a) s SUBSET f
      proof
        forall x. x IN s ==> UNIONS f DIFF x IN f [sufficient8]
        proof
          let x be A->bool;
          assume x IN s [hyp3];
          sigma_algebra f /\ x IN f [sufficient9] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp3;
        qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient9;
      qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient8;
      thus COUNTABLE (IMAGE (\a. UNIONS f DIFF a) s) by ASM_SIMP_TAC [COUNTABLE_IMAGE], hyp;
    end;
    sigma_algebra f /\
    IMAGE (\a. UNIONS f DIFF a) s SUBSET f /\
    COUNTABLE (IMAGE (\a. UNIONS f DIFF a) s) [sufficient6] by ASM_REWRITE_TAC [], hyp, sufficient7;
    UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [sufficient5] by MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE, sufficient6;
    sigma_algebra f /\ UNIONS (IMAGE (\a. UNIONS f DIFF a) s) IN f [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient4;
qed by SUBGOAL_THEN
  `INTERS s :A->bool = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* Closure under symmetric difference. *)
let SIGMA_ALGEBRA_SYM_DIFF = Miz3_inline.prove
  (`!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f
      ==> ((a DIFF b) UNION (b DIFF a)) IN f`,
   ("@binding:Probability/measure.ml:149:4:SIGMA_ALGEBRA_SYM_DIFF:0", {miz|!(f:(A->bool)->bool) a b. (sigma_algebra f /\ a IN f /\ b IN f ==> a DIFF b UNION b DIFF a IN f)
proof
  let f be (A->bool)->bool;
  let a b be A->bool;
  assume sigma_algebra f /\ a IN f /\ b IN f [hyp];
  sigma_algebra f /\ a DIFF b IN f /\ b DIFF a IN f [sufficient] by ASM_SIMP_TAC [SIGMA_ALGEBRA_DIFF], hyp;
qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNION, sufficient;
|miz}));;

(* The Borel sets of any topology form a sigma-algebra (in the sense of this  *)
(* development).  borel_in and its theory now live in Multivariate/metric.ml; *)
(* this connection to our sigma_algebra predicate stays here since            *)
(* sigma_algebra is defined above.                                            *)

let BOREL_IN_SIGMA_ALGEBRA = Miz3_inline.prove
 (`!top:A topology. sigma_algebra {s | borel_in top s}`,
  ("@binding:Probability/measure.ml:161:4:BOREL_IN_SIGMA_ALGEBRA:0", {miz|!(top:(A)topology). (sigma_algebra {s | borel_in top s})
proof
  let top be (A)topology;
  UNIONS {s | borel_in top s} = topspace top [first]
  proof
    UNIONS {s | borel_in top s} SUBSET topspace top /\
    topspace top SUBSET UNIONS {s | borel_in top s} [sufficient2]
    proof
      thus UNIONS {s | borel_in top s} SUBSET topspace top by REWRITE_TAC [UNIONS_SUBSET; IN_ELIM_THM; BOREL_IN_SUBSET_TOPSPACE];
      thus topspace top SUBSET UNIONS {s | borel_in top s}
      proof
        topspace top IN {s | borel_in top s} [sufficient3] by REWRITE_TAC [IN_ELIM_THM; BOREL_IN_TOPSPACE];
      qed by MATCH_MP_TAC (SET_RULE `(x:A->bool) IN s ==> x SUBSET UNIONS s`), sufficient3;
    end;
  qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient2;
  borel_in top (topspace top) /\
  (forall a. borel_in top a ==> borel_in top (topspace top DIFF a)) /\
  (forall s.
       s SUBSET {s | borel_in top s} /\ COUNTABLE s
       ==> borel_in top (UNIONS s)) [second]
  proof
    forall s.
        s SUBSET {s | borel_in top s} /\ COUNTABLE s
        ==> borel_in top (UNIONS s) [sufficient4]
    proof
      let s be (A->bool)->bool;
      assume s SUBSET {s | borel_in top s} /\ COUNTABLE s [hyp];
      now [sufficient7]
        assume forall x. x IN s ==> borel_in top x [hyp2];
        thus forall s'. s' IN s ==> borel_in top s' by ASM_MESON_TAC [], hyp2, hyp;
      end;
      forall s'. s' IN s ==> borel_in top s' [sufficient6] by RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_ELIM_THM]), hyp, sufficient7;
      COUNTABLE s /\ (forall s'. s' IN s ==> borel_in top s') [sufficient5] by ASM_REWRITE_TAC [], hyp, sufficient6;
    qed by MATCH_MP_TAC BOREL_IN_UNIONS, sufficient5;
  qed by REWRITE_TAC [BOREL_IN_TOPSPACE; borel_in_RULES], sufficient4;
  borel_in top (UNIONS {s | borel_in top s}) /\
  (forall a.
       borel_in top a
       ==> borel_in top (UNIONS {s | borel_in top s} DIFF a)) /\
  (forall s.
       s SUBSET {s | borel_in top s} /\ COUNTABLE s
       ==> borel_in top (UNIONS s)) [sufficient] by SUBGOAL_THEN
    `UNIONS {s:A->bool | borel_in top s} = topspace top`
    (fun th -> REWRITE_TAC [th]), first, second;
qed by REWRITE_TAC [sigma_algebra; IN_ELIM_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Probability Spaces as a new type                                          *)
(* Following the pattern of grouptheory.ml / metric.ml                       *)
(* Countable additivity uses N-indexed real_sums from realanalysis.ml        *)
(* ------------------------------------------------------------------------- *)

let prob_space_tybij =
  let eth = Miz3_inline.prove
   (`?ev:((A->bool)->bool) p:((A->bool)->real).
          sigma_algebra ev /\
          (!a. a IN ev ==> &0 <= p a) /\
          p (UNIONS ev) = &1 /\
          p {} = &0 /\
          (!A:num->A->bool.
             (!n. A n IN ev) /\
             (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
             ==> ((\n. p(A n)) real_sums
                  p(UNIONS {A n | n IN (:num)})) (from 0))`,
    ("@binding:Probability/measure.ml:183:12:__miz3_local_7731:0", {miz|?(ev:(A->bool)->bool) (p:(A->bool)->real).
    (sigma_algebra:((A->bool)->bool)->bool) (ev:(A->bool)->bool) /\
    (!(a:A->bool).
         (a:A->bool) IN (ev:(A->bool)->bool)
         ==> (real_le:real->real->bool) ((real_of_num:num->real) 0)
             ((p:(A->bool)->real) (a:A->bool))) /\
    (p:(A->bool)->real)
    ((UNIONS:((A->bool)->bool)->A->bool) (ev:(A->bool)->bool)) =
    ((real_of_num:num->real) 1) /\
    (p:(A->bool)->real) {} = ((real_of_num:num->real) 0) /\
    (!(A:num->A->bool).
         (!(n:num). (A:num->A->bool) (n:num) IN (ev:(A->bool)->bool)) /\
         (!(i:num) (j:num).
              ~((i:num) = (j:num))
              ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                  ((A:num->A->bool) (i:num))
                  ((A:num->A->bool) (j:num)))
         ==> ((\(n:num).
                   (p:(A->bool)->real) ((A:num->A->bool) (n:num))) real_sums
              (p:(A->bool)->real)
              ((UNIONS:((A->bool)->bool)->A->bool)
              {(A:num->A->bool) (n:num) | (n:num) IN (:num)}))
             ((from:num->num->bool) 0)) [1]
proof
  {(ARB :A)} IN {{(ARB :A)}, {}} [2] by REWRITE_TAC [IN_INSERT];
  {(ARB :A)} DIFF {(ARB :A)} = {} [3] from SET_TAC [];
  {} IN {{(ARB :A)}, {}} [4] from REWRITE_TAC [IN_INSERT];
  {(ARB :A)} DIFF {(ARB :A)} IN {{(ARB :A)}, {}} [5] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "{ARB:A} DIFF {ARB:A} = {}")
  (fun th -> REWRITE_TAC [th])),3,4;
  {(ARB :A)} DIFF {} IN {{(ARB :A)}, {}} [6]
    from REWRITE_TAC [DIFF_EMPTY; IN_INSERT];
  {(ARB :A)} DIFF {(ARB :A)} IN {{(ARB :A)}, {}} /\
  {(ARB :A)} DIFF {} IN {{(ARB :A)}, {}} [7]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,6;
  !(a :A->bool).
      (a :A->bool) IN {{ARB}, {}}
      ==> {ARB} DIFF (a :A->bool) IN {{ARB}, {}} [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),7;
  !(s :(A->bool)->bool).
      COUNTABLE (s :(A->bool)->bool)
      ==> (s :(A->bool)->bool) SUBSET {{ARB}, {}}
      ==> UNIONS (s :(A->bool)->bool) IN {{ARB}, {}} [9]
  proof
    let s be (A->bool)->bool;
    assume COUNTABLE s [10];
    assume s SUBSET {{ARB}, {}} [11];
    UNIONS s SUBSET UNIONS {{ARB}, {}} [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUBSET_UNIONS),11,10,11;
    UNIONS {{(ARB :A)}, {}} SUBSET {(ARB :A)} [13]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [UNIONS_2; UNION_EMPTY; SUBSET_REFL]),11,10;
    UNIONS s SUBSET UNIONS {{(ARB :A)}, {}} /\
    UNIONS {{(ARB :A)}, {}} SUBSET {(ARB :A)} [14]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),11,10,12,13;
    ?t. UNIONS s SUBSET t /\ t SUBSET {ARB} [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "UNIONS {({ARB:A}):A->bool, ({}:A->bool)}")),11,10,14;
    UNIONS s SUBSET {ARB} [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),11,10,15;
    UNIONS s SUBSET {ARB} ==> UNIONS s IN {{ARB}, {}} [17]
    proof
      assume UNIONS s SUBSET {ARB} [18];
      UNIONS s = {} \/ UNIONS s = {ARB} [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),11,10,18;
      UNIONS s = {} ==> UNIONS s IN {{ARB}, {}} [20]
      proof
        assume UNIONS s = {} [21];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INSERT]),11,10,18,21;
      UNIONS s = {ARB} ==> UNIONS s IN {{ARB}, {}} [22]
      proof
        assume UNIONS s = {ARB} [23];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INSERT]),11,10,18,23;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (SUBGOAL_THEN (parse_term "(UNIONS s:A->bool) = {} \\/ UNIONS s = {ARB:A}")
  STRIP_ASSUME_TAC),11,10,18,19,20,22;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(UNIONS s:A->bool) SUBSET {ARB:A}") ASSUME_TAC),11,10,16,17;
  !(s :(A->bool)->bool).
      (s :(A->bool)->bool) SUBSET {{ARB}, {}} /\
      COUNTABLE (s :(A->bool)->bool)
      ==> UNIONS (s :(A->bool)->bool) IN {{ARB}, {}} [24]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),9;
  real_le (real_of_num 0) (real_of_num 1) /\
  real_le (real_of_num 0)
  (if {} = {(ARB :A)} then (real_of_num 1) else (real_of_num 0)) [25]
    from REAL_ARITH_TAC;
  !(a :A->bool).
      (a :A->bool) IN {{ARB}, {}}
      ==> real_le (real_of_num 0)
          (if (a :A->bool) = {ARB}
           then (real_of_num 1)
           else (real_of_num 0)) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY]),25;
  ~({(ARB :A)} = {}) [27] from REWRITE_TAC [NOT_INSERT_EMPTY];
  ~({} = {(ARB :A)}) [28]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),27;
  (if {} = {(ARB :A)} then (real_of_num 1) else (real_of_num 0)) =
  (real_of_num 0) [29] by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "~({}:A->bool = {ARB:A})")
  (fun th -> REWRITE_TAC [th])),28;
  !(A:num->A->bool).
      (!(i:num) (j:num).
           ~((i:num) = (j:num))
           ==> (DISJOINT:(A->bool)->(A->bool)->bool)
               ((A:num->A->bool) (i:num))
               ((A:num->A->bool) (j:num)))
      ==> (!(n:num). (A:num->A->bool) (n:num) IN {{(ARB:A)}, {}})
      ==> ((\(n:num).
                if (A:num->A->bool) (n:num) = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)) real_sums
           (if (UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
               {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)))
          ((from:num->num->bool) 0) [30]
  proof
    let A be num->A->bool;
    assume !i j. ~(i = j) ==> DISJOINT (A i) (A j) [31];
    assume !n. A n IN {{ARB}, {}} [32];
    !n. A n = {} \/ A n = {ARB} [33]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [IN_INSERT; NOT_IN_EMPTY]),32,31;
    (!(n:num).
    (A:num->A->bool) (n:num) = {} \/ (A:num->A->bool) (n:num) = {(ARB:A)})
    ==> ((\(n:num).
    if (A:num->A->bool) (n:num) = {(ARB:A)}
     then ((real_of_num:num->real) 1)
     else ((real_of_num:num->real) 0)) real_sums
    (if (UNIONS:((A->bool)->bool)->A->bool)
    {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
    {(ARB:A)}
     then ((real_of_num:num->real) 1)
     else ((real_of_num:num->real) 0)))
    ((from:num->num->bool) 0) [34]
    proof
      assume !n. A n = {} \/ A n = {ARB} [35];
      (?(k:num). (A:num->A->bool) (k:num) = {(ARB:A)})
      ==> ((\(n:num).
                if (A:num->A->bool) (n:num) = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)) real_sums
           (if (UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
               {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)))
          ((from:num->num->bool) 0) [36]
      proof
        assume ?k. A k = {ARB} [37];
        !(k:num).
            (A:num->A->bool) (k:num) = {(ARB:A)}
            ==> ((\(n:num).
                      if (A:num->A->bool) (n:num) = {(ARB:A)}
                      then ((real_of_num:num->real) 1)
                      else ((real_of_num:num->real) 0)) real_sums
                 (if (UNIONS:((A->bool)->bool)->A->bool)
                     {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
                     {(ARB:A)}
                  then ((real_of_num:num->real) 1)
                  else ((real_of_num:num->real) 0)))
                ((from:num->num->bool) 0) [38]
        proof
          let k be num;
          assume A k = {ARB} [39];
          !n. ~(n = k) ==> A n = {} [40]
          proof
            let n be num;
            ~(n = k) ==> A n = {} [41]
            proof
              assume ~(n = k) [42];
              A n = {ARB} ==> A n = {} [43]
              proof
                assume A n = {ARB} [44];
                {(ARB :A)} INTER {(ARB :A)} = {} ==> {(ARB :A)} = {} [45]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),32,35,39,42,44;
                (~(n = k) ==> DISJOINT (A n) (A k)) ==> {(ARB :A)} = {} [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DISJOINT]),32,35,39,42,44,45;
                {(ARB :A)} = {} [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "k:num"]))),32,31,35,39,42,44,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,31,35,39,42,44,47;
              A n = {} \/ A n = {ARB} ==> A n = {} [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),32,31,35,39,42,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),32,31,35,35,39,42,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),32,31,35,35,39,41;
          (!(n:num).
               ~((n:num) = (k:num)) ==> (A:num->A->bool) (n:num) = {})
          ==> ((\(n:num).
                    if (A:num->A->bool) (n:num) = {(ARB:A)}
                    then ((real_of_num:num->real) 1)
                    else ((real_of_num:num->real) 0)) real_sums
               (if (UNIONS:((A->bool)->bool)->A->bool)
                   {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
                   {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)))
              ((from:num->num->bool) 0) [49]
          proof
            assume !n. ~(n = k) ==> A n = {} [50];
            !x. (?n. x IN A n) = x = ARB [51]
            proof
              let x be A;
              !n. x IN A n ==> x = ARB [52]
              proof
                let n be num;
                n = k ==> x IN A n ==> x = ARB [53]
                proof
                  assume n = k [54];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_SING]),32,31,35,35,39,50,54;
                ~(n = k) ==> x IN A n ==> x = ARB [55]
                proof
                  assume ~(n = k) [56];
                  x IN {} ==> x = ARB [57]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [NOT_IN_EMPTY]),32,31,35,35,39,56;
                  A n = {} ==> x IN A n ==> x = ARB [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),32,31,35,35,39,56,57;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th -> MP_TAC (MATCH_MP th (ASSUME (parse_term "~(n:num = k)"))))),32,31,35,35,39,50,56,58;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n:num = k")),32,31,35,35,39,50,53,55;
              (?n. x IN A n) ==> x = ARB [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC)),32,31,35,35,39,50,52;
              x = ARB ==> (?n. x IN A n) [60]
              proof
                assume x = ARB [61];
                x IN A k [62]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_SING]),32,31,35,35,39,50,61;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),32,31,35,35,39,50,61,62;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),32,31,35,35,39,50,59,60;
            UNIONS {A n | n IN (:num)} = {ARB} [63]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM; IN_SING]),32,31,35,35,39,50,51;
            FINITE {k} [64]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FINITE_SING]),32,31,35,35,39,50;
            {(k:num)} SUBSET (from:num->num->bool) 0 [65]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FROM_0; SUBSET_UNIV]),32,31,35,35,39,50;
            !x.
                ~(x IN {k})
                ==> (\n.
                         if A n = {ARB}
                         then (real_of_num 1)
                         else (real_of_num 0))
                    x =
                    (real_of_num 0) [66]
            proof
              let x be num;
              ~(x = k)
              ==> (if A x = {ARB}
                   then (real_of_num 1)
                   else (real_of_num 0)) =
                  (real_of_num 0) [67]
              proof
                assume ~(x = k) [68];
                A x = {}
                ==> (if A x = {ARB}
                     then (real_of_num 1)
                     else (real_of_num 0)) =
                    (real_of_num 0) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),32,31,35,35,39,68,29;
                (~(x = k) ==> A x = {})
                ==> (if A x = {ARB}
                     then (real_of_num 1)
                     else (real_of_num 0)) =
                    (real_of_num 0) [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,31,35,35,39,68,69;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num")))),32,31,35,35,39,50,68,70;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_SING])),32,31,35,35,39,50,67;
            (if A k = {ARB} then (real_of_num 1) else (real_of_num 0)) =
            (real_of_num 1) [71]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),32,31,35,35,39,50;
            sum {k}
            (\n.
                 if A n = {ARB}
                 then (real_of_num 1)
                 else (real_of_num 0)) =
            (real_of_num 1) [72]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_SING]),32,31,35,35,39,50,71;
            (FINITE:(num->bool)->bool) {(k:num)} /\
            {(k:num)} SUBSET (from:num->num->bool) 0 /\
            (!(x:num).
                 ~((x:num) IN {(k:num)})
                 ==> (\(n:num).
                          if (A:num->A->bool) (n:num) = {(ARB:A)}
                          then ((real_of_num:num->real) 1)
                          else ((real_of_num:num->real) 0))
                     (x:num) =
                     ((real_of_num:num->real) 0)) /\
            (sum:(num->bool)->(num->real)->real) {(k:num)}
            (\(n:num).
                 if (A:num->A->bool) (n:num) = {(ARB:A)}
                 then ((real_of_num:num->real) 1)
                 else ((real_of_num:num->real) 0)) =
            ((real_of_num:num->real) 1) [73]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC)),32,31,35,35,39,50,64,65,66,72;
            ?(s:num->bool).
                (FINITE:(num->bool)->bool) (s:num->bool) /\
                (s:num->bool) SUBSET (from:num->num->bool) 0 /\
                (!(x:num).
                     ~((x:num) IN (s:num->bool))
                     ==> (\(n:num).
                              if (A:num->A->bool) (n:num) = {(ARB:A)}
                              then ((real_of_num:num->real) 1)
                              else ((real_of_num:num->real) 0))
                         (x:num) =
                         ((real_of_num:num->real) 0)) /\
                (sum:(num->bool)->(num->real)->real) (s:num->bool)
                (\(n:num).
                     if (A:num->A->bool) (n:num) = {(ARB:A)}
                     then ((real_of_num:num->real) 1)
                     else ((real_of_num:num->real) 0)) =
                ((real_of_num:num->real) 1) [74]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{k:num}"))),32,31,35,35,39,50,73;
            ((\(n:num).
                  if (A:num->A->bool) (n:num) = {(ARB:A)}
                  then ((real_of_num:num->real) 1)
                  else ((real_of_num:num->real) 0)) real_sums
             ((real_of_num:num->real) 1))
            ((from:num->num->bool) 0) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_SERIES_SUM),32,31,35,35,39,50,74;
            ((\(n:num).
                  if (A:num->A->bool) (n:num) = {(ARB:A)}
                  then ((real_of_num:num->real) 1)
                  else ((real_of_num:num->real) 0)) real_sums
             (if {(ARB:A)} = {(ARB:A)}
              then ((real_of_num:num->real) 1)
              else ((real_of_num:num->real) 0)))
            ((from:num->num->bool) 0) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),32,31,35,35,39,50,75;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "UNIONS {(A:num->A->bool) n | n IN (:num)} = {ARB:A}")
  SUBST1_TAC),32,31,35,35,39,50,63,76;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. ~(n = k) ==> (A:num->A->bool) n = {}")
  ASSUME_TAC),32,31,35,35,39,40,49;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_TAC (parse_term "k:num"))),32,31,35,35,37,38;
      ~(?(k:num). (A:num->A->bool) (k:num) = {(ARB:A)})
      ==> ((\(n:num).
                if (A:num->A->bool) (n:num) = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)) real_sums
           (if (UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
               {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)))
          ((from:num->num->bool) 0) [77]
      proof
        assume ~(?k. A k = {ARB}) [78];
        !n. A n = {} [79]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),32,31,35,35,78;
        (!(n:num). (A:num->A->bool) (n:num) = {})
        ==> ((\(n:num).
                  if (A:num->A->bool) (n:num) = {(ARB:A)}
                  then ((real_of_num:num->real) 1)
                  else ((real_of_num:num->real) 0)) real_sums
             (if (UNIONS:((A->bool)->bool)->A->bool)
                 {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
                 {(ARB:A)}
              then ((real_of_num:num->real) 1)
              else ((real_of_num:num->real) 0)))
            ((from:num->num->bool) 0) [80]
        proof
          assume !n. A n = {} [81];
          !x. ~(?n. x IN A n) [82]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY]),32,31,35,35,78,81;
          UNIONS {A n | n IN (:num)} = {} [83]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; UNIONS_GSPEC; IN_UNIV; IN_ELIM_THM; NOT_IN_EMPTY]),32,31,35,35,78,81,82;
          ~({} = {(ARB:A)})
          ==> ((\(n:num).
                    if (A:num->A->bool) (n:num) = {(ARB:A)}
                    then ((real_of_num:num->real) 1)
                    else ((real_of_num:num->real) 0)) real_sums
               (if {} = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)))
              ((from:num->num->bool) 0) [84]
          proof
            assume ~({} = {(ARB :A)}) [85];
            ((\(n:num). ((real_of_num:num->real) 0)) real_sums
             ((real_of_num:num->real) 0))
            ((from:num->num->bool) 0) [86]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_SERIES_0]),32,31,35,35,78,81,85;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),32,31,35,35,78,81,85,86;
          ((\(n:num).
                if (A:num->A->bool) (n:num) = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)) real_sums
           (if {} = {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)))
          ((from:num->num->bool) 0) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~({}:A->bool = {ARB:A})") ASSUME_TAC),32,31,35,35,78,81,28,84;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "UNIONS {(A:num->A->bool) n | n IN (:num)} = {}")
  SUBST1_TAC),32,31,35,35,78,81,83,87;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (A:num->A->bool) n = {}") ASSUME_TAC),32,31,35,35,78,79,80;
      ((\(n:num).
            if (A:num->A->bool) (n:num) = {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)) real_sums
       (if (UNIONS:((A->bool)->bool)->A->bool)
           {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
           {(ARB:A)}
        then ((real_of_num:num->real) 1)
        else ((real_of_num:num->real) 0)))
      ((from:num->num->bool) 0) [88]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?k:num. (A:num->A->bool) k = {ARB:A}")),32,31,35,35,36,77;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (A:num->A->bool) n = {} \\/ A n = {ARB:A}")
  ASSUME_TAC),32,31,35,35,88;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (A:num->A->bool) n = {} \\/ A n = {ARB:A}")
  ASSUME_TAC),32,31,33,34;
  !(A:num->A->bool).
      (!(n:num). (A:num->A->bool) (n:num) IN {{(ARB:A)}, {}}) /\
      (!(i:num) (j:num).
           ~((i:num) = (j:num))
           ==> (DISJOINT:(A->bool)->(A->bool)->bool)
               ((A:num->A->bool) (i:num))
               ((A:num->A->bool) (j:num)))
      ==> ((\(n:num).
                if (A:num->A->bool) (n:num) = {(ARB:A)}
                then ((real_of_num:num->real) 1)
                else ((real_of_num:num->real) 0)) real_sums
           (if (UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
               {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0)))
          ((from:num->num->bool) 0) [89]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),30;
  ({(ARB:A)} IN {{(ARB:A)}, {}} /\
   (!(a:A->bool).
        (a:A->bool) IN {{(ARB:A)}, {}}
        ==> {(ARB:A)} DIFF (a:A->bool) IN {{(ARB:A)}, {}}) /\
   (!(s:(A->bool)->bool).
        (s:(A->bool)->bool) SUBSET {{(ARB:A)}, {}} /\
        (COUNTABLE:((A->bool)->bool)->bool) (s:(A->bool)->bool)
        ==> (UNIONS:((A->bool)->bool)->A->bool) (s:(A->bool)->bool) IN
            {{(ARB:A)}, {}})) /\
  (!(a:A->bool).
       (a:A->bool) IN {{(ARB:A)}, {}}
       ==> (real_le:real->real->bool) ((real_of_num:num->real) 0)
           (if (a:A->bool) = {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0))) /\
  (if {} = {(ARB:A)}
   then ((real_of_num:num->real) 1)
   else ((real_of_num:num->real) 0)) =
  ((real_of_num:num->real) 0) /\
  (!(A:num->A->bool).
       (!(n:num). (A:num->A->bool) (n:num) IN {{(ARB:A)}, {}}) /\
       (!(i:num) (j:num).
            ~((i:num) = (j:num))
            ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                ((A:num->A->bool) (i:num))
                ((A:num->A->bool) (j:num)))
       ==> ((\(n:num).
                 if (A:num->A->bool) (n:num) = {(ARB:A)}
                 then ((real_of_num:num->real) 1)
                 else ((real_of_num:num->real) 0)) real_sums
            (if (UNIONS:((A->bool)->bool)->A->bool)
                {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
                {(ARB:A)}
             then ((real_of_num:num->real) 1)
             else ((real_of_num:num->real) 0)))
           ((from:num->num->bool) 0)) [90]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT CONJ_TAC),2,8,24,26,29,89;
  (sigma_algebra:((A->bool)->bool)->bool) {{(ARB:A)}, {}} /\
  (!(a:A->bool).
       (a:A->bool) IN {{(ARB:A)}, {}}
       ==> (real_le:real->real->bool) ((real_of_num:num->real) 0)
           (if (a:A->bool) = {(ARB:A)}
            then ((real_of_num:num->real) 1)
            else ((real_of_num:num->real) 0))) /\
  (if (UNIONS:((A->bool)->bool)->A->bool) {{(ARB:A)}, {}} = {(ARB:A)}
   then ((real_of_num:num->real) 1)
   else ((real_of_num:num->real) 0)) =
  ((real_of_num:num->real) 1) /\
  (if {} = {(ARB:A)}
   then ((real_of_num:num->real) 1)
   else ((real_of_num:num->real) 0)) =
  ((real_of_num:num->real) 0) /\
  (!(A:num->A->bool).
       (!(n:num). (A:num->A->bool) (n:num) IN {{(ARB:A)}, {}}) /\
       (!(i:num) (j:num).
            ~((i:num) = (j:num))
            ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                ((A:num->A->bool) (i:num))
                ((A:num->A->bool) (j:num)))
       ==> ((\(n:num).
                 if (A:num->A->bool) (n:num) = {(ARB:A)}
                 then ((real_of_num:num->real) 1)
                 else ((real_of_num:num->real) 0)) real_sums
            (if (UNIONS:((A->bool)->bool)->A->bool)
                {(A:num->A->bool) (n:num) | (n:num) IN (:num)} =
                {(ARB:A)}
             then ((real_of_num:num->real) 1)
             else ((real_of_num:num->real) 0)))
           ((from:num->num->bool) 0)) [91]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [sigma_algebra; UNIONS_2; UNION_EMPTY]),90;
  (sigma_algebra:((A->bool)->bool)->bool) {{(ARB:A)}, {}} /\
  (!(a:A->bool).
       (a:A->bool) IN {{(ARB:A)}, {}}
       ==> (real_le:real->real->bool) ((real_of_num:num->real) 0)
           ((\(a:A->bool).
                 if (a:A->bool) = {(ARB:A)}
                 then ((real_of_num:num->real) 1)
                 else ((real_of_num:num->real) 0))
           (a:A->bool))) /\
  (\(a:A->bool).
       if (a:A->bool) = {(ARB:A)}
       then ((real_of_num:num->real) 1)
       else ((real_of_num:num->real) 0))
  ((UNIONS:((A->bool)->bool)->A->bool) {{(ARB:A)}, {}}) =
  ((real_of_num:num->real) 1) /\
  (\(a:A->bool).
       if (a:A->bool) = {(ARB:A)}
       then ((real_of_num:num->real) 1)
       else ((real_of_num:num->real) 0))
  {} =
  ((real_of_num:num->real) 0) /\
  (!(A:num->A->bool).
       (!(n:num). (A:num->A->bool) (n:num) IN {{(ARB:A)}, {}}) /\
       (!(i:num) (j:num).
            ~((i:num) = (j:num))
            ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                ((A:num->A->bool) (i:num))
                ((A:num->A->bool) (j:num)))
       ==> ((\(n:num).
                 (\(a:A->bool).
                      if (a:A->bool) = {(ARB:A)}
                      then ((real_of_num:num->real) 1)
                      else ((real_of_num:num->real) 0))
                 ((A:num->A->bool) (n:num))) real_sums
            (\(a:A->bool).
                 if (a:A->bool) = {(ARB:A)}
                 then ((real_of_num:num->real) 1)
                 else ((real_of_num:num->real) 0))
            ((UNIONS:((A->bool)->bool)->A->bool)
            {(A:num->A->bool) (n:num) | (n:num) IN (:num)}))
           ((from:num->num->bool) 0)) [92]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),91;
qed by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "{({ARB:A}):A->bool, ({}:A->bool)}";
  parse_term "(\\a:A->bool. if a = {ARB:A} then &1 else &0)"]),92;
|miz})) in
  new_type_definition "prob_space" ("prob_space","prob_space_operations")
   (GEN_REWRITE_RULE DEPTH_CONV [EXISTS_UNPAIR_THM] eth);;

let prob_events = new_definition
  `prob_events (p:(A)prob_space) = FST(prob_space_operations p)`;;

let prob = new_definition
  `prob (p:(A)prob_space) = SND(prob_space_operations p)`;;

let prob_carrier = new_definition
  `prob_carrier (p:(A)prob_space) = UNIONS(prob_events p)`;;

(* Extract the fundamental properties via the type bijection *)
let PROB_SPACE_EXTRACT = (Miz3_inline.theorem "@binding:Probability/measure.ml:299:4:PROB_SPACE_EXTRACT:0" {miz|!a. (((((/\) :bool->bool->bool)
  ((sigma_algebra :((A->bool)->bool)->bool)
   ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
    ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
     (a :(A)prob_space)))))
 ((((/\) :bool->bool->bool)
   (((!) :((A->bool)->bool)->bool)
    (\(a' :A->bool).
     ((((==>) :bool->bool->bool)
       ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a' :A->bool))
        ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
         ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
          (a :(A)prob_space)))))
      (((real_le :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
         ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
          (a :(A)prob_space))) (a' :A->bool)))))))
  ((((/\) :bool->bool->bool)
    ((((=) :real->real->bool)
      (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (a :(A)prob_space)))
       ((UNIONS :((A->bool)->bool)->A->bool)
        ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
         ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
          (a :(A)prob_space))))))
     ((real_of_num :num->real)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((/\) :bool->bool->bool)
     ((((=) :real->real->bool)
       (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
         ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
          (a :(A)prob_space))) (EMPTY :A->bool)))
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
    (((!) :((num->A->bool)->bool)->bool)
     (\(A :num->A->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((A :num->A->bool) (n :num)))
             ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
              ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
               (a :(A)prob_space)))))))
         (((!) :(num->bool)->bool)
          (\(i :num).
           (((!) :(num->bool)->bool)
            (\(j :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (i :num)) (j :num))))
              (((DISJOINT :(A->bool)->(A->bool)->bool)
                ((A :num->A->bool) (i :num)))
               ((A :num->A->bool) (j :num))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num).
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (a :(A)prob_space))) ((A :num->A->bool) (n :num)))))
         (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
           ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
            (a :(A)prob_space)))
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))))))) by MATCH_MP
  (MESON []
     `(!a. mk(dest a) = a) /\ (!r. P r <=> dest(mk r) = r)
   ==> !a. P(dest a)`)
  prob_space_tybij;
|miz});;

let PROB_SPACE_SIGMA_ALGEBRA = Miz3_inline.prove
  (`!p:A prob_space. sigma_algebra (prob_events p)`,
   ("@binding:Probability/measure.ml:303:4:PROB_SPACE_SIGMA_ALGEBRA:0", {miz|!(p:(A)prob_space). (sigma_algebra (prob_events p))
proof
  let p be (A)prob_space;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((sigma_algebra :((A->bool)->bool)->bool)
       ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (p :(A)prob_space)))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(a :A->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space)))))
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (a :A->bool)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
            ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
             (p :(A)prob_space)))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (EMPTY :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
                  ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                   (p :(A)prob_space)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num)))
                   ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num).
               (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
                 ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                  (p :(A)prob_space))) ((A :num->A->bool) (n :num)))))
             (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
               ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                (p :(A)prob_space)))
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))))))))
   ((sigma_algebra :((A->bool)->bool)->bool)
    ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space)))) [sufficient] by (REWRITE_TAC [prob_events; prob] THEN SIMP_TAC []);
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_EXTRACT), sufficient;
|miz}));;

let PROB_POSITIVE = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p ==> &0 <= prob p a`,
   ("@binding:Probability/measure.ml:310:4:PROB_POSITIVE:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> &0 <= prob p a)
proof
  let p be (A)prob_space;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((sigma_algebra :((A->bool)->bool)->bool)
       ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (p :(A)prob_space)))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(a :A->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space)))))
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (a :A->bool)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
            ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
             (p :(A)prob_space)))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (EMPTY :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
                  ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                   (p :(A)prob_space)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num)))
                   ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num).
               (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
                 ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                  (p :(A)prob_space))) ((A :num->A->bool) (n :num)))))
             (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
               ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                (p :(A)prob_space)))
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))))))))
   (((!) :((A->bool)->bool)->bool)
    (\(a :A->bool).
     ((((==>) :bool->bool->bool)
       ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
        ((prob_events :(A)prob_space->(A->bool)->bool)
         (p :(A)prob_space))))
      (((real_le :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        (a :A->bool))))))) [sufficient] by (REWRITE_TAC [prob_events; prob] THEN SIMP_TAC []);
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_EXTRACT), sufficient;
|miz}));;

let PROB_SPACE = Miz3_inline.prove
  (`!p:A prob_space. prob p (prob_carrier p) = &1`,
   ("@binding:Probability/measure.ml:317:4:PROB_SPACE:0", {miz|!(p:(A)prob_space). (prob p (prob_carrier p) = &1)
proof
  let p be (A)prob_space;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((sigma_algebra :((A->bool)->bool)->bool)
       ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (p :(A)prob_space)))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(a :A->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space)))))
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (a :A->bool)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
            ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
             (p :(A)prob_space)))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (EMPTY :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
                  ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                   (p :(A)prob_space)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num)))
                   ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num).
               (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
                 ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                  (p :(A)prob_space))) ((A :num->A->bool) (n :num)))))
             (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
               ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                (p :(A)prob_space)))
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))))))))
   ((((=) :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((prob_carrier :(A)prob_space->A->bool) (p :(A)prob_space))))
    ((real_of_num :num->real)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient] by (REWRITE_TAC [prob_carrier; prob_events; prob] THEN SIMP_TAC []);
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_EXTRACT), sufficient;
|miz}));;

let PROB_EMPTY = Miz3_inline.prove
  (`!p:A prob_space. prob p {} = &0`,
   ("@binding:Probability/measure.ml:324:4:PROB_EMPTY:0", {miz|!(p:(A)prob_space). (prob p {} = &0)
proof
  let p be (A)prob_space;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((sigma_algebra :((A->bool)->bool)->bool)
       ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (p :(A)prob_space)))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(a :A->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space)))))
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (a :A->bool)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
            ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
             (p :(A)prob_space)))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (EMPTY :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
                  ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                   (p :(A)prob_space)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num)))
                   ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num).
               (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
                 ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                  (p :(A)prob_space))) ((A :num->A->bool) (n :num)))))
             (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
               ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                (p :(A)prob_space)))
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))))))))
   ((((=) :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      (EMPTY :A->bool)))
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient] by (REWRITE_TAC [prob_events; prob] THEN SIMP_TAC []);
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_EXTRACT), sufficient;
|miz}));;

let PROB_COUNTABLY_ADDITIVE = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n. A n IN prob_events p) /\
      (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
      ==> ((\n. prob p (A n)) real_sums
           prob p (UNIONS {A n | n IN (:num)})) (from 0)`,
   ("@binding:Probability/measure.ml:331:4:PROB_COUNTABLY_ADDITIVE:0", {miz|!p A. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((A :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool)
        (p :(A)prob_space))))))
   (((!) :(num->bool)->bool)
    (\(i :num).
     (((!) :(num->bool)->bool)
      (\(j :num).
       ((((==>) :bool->bool->bool)
         (((~) :bool->bool)
          ((((=) :num->num->bool) (i :num)) (j :num))))
        (((DISJOINT :(A->bool)->(A->bool)->bool)
          ((A :num->A->bool) (i :num))) ((A :num->A->bool) (j :num))))))))))
 (((((real_sums) :(num->real)->real->(num->bool)->bool)
    (\(n :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((A :num->A->bool) (n :num)))))
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((UNIONS :((A->bool)->bool)->A->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((IN) :num->(num->bool)->bool) (n :num))
            (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
  ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
proof
  let p be (A)prob_space;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((sigma_algebra :((A->bool)->bool)->bool)
       ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
        ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
         (p :(A)prob_space)))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(a :A->bool).
         ((((==>) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (a :A->bool))
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space)))))
          (((real_le :real->real->bool)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (a :A->bool)))))))
      ((((/\) :bool->bool->bool)
        ((((=) :real->real->bool)
          (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
            ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
             (p :(A)prob_space)))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))))))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         ((((=) :real->real->bool)
           (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
             ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
              (p :(A)prob_space))) (EMPTY :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((FST :((A->bool)->bool)#((A->bool)->real)->(A->bool)->bool)
                  ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                   (p :(A)prob_space)))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num)))
                   ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num).
               (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
                 ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                  (p :(A)prob_space))) ((A :num->A->bool) (n :num)))))
             (((SND :((A->bool)->bool)#((A->bool)->real)->(A->bool)->real)
               ((prob_space_operations :(A)prob_space->((A->bool)->bool)#((A->bool)->real))
                (p :(A)prob_space)))
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))))))))
   (((!) :((num->A->bool)->bool)->bool)
    (\(A :num->A->bool).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((IN) :(A->bool)->((A->bool)->bool)->bool)
             ((A :num->A->bool) (n :num)))
            ((prob_events :(A)prob_space->(A->bool)->bool)
             (p :(A)prob_space))))))
        (((!) :(num->bool)->bool)
         (\(i :num).
          (((!) :(num->bool)->bool)
           (\(j :num).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) (i :num)) (j :num))))
             (((DISJOINT :(A->bool)->(A->bool)->bool)
               ((A :num->A->bool) (i :num)))
              ((A :num->A->bool) (j :num))))))))))
      (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((A :num->A->bool) (n :num)))))
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((IN) :num->(num->bool)->bool) (n :num))
                 (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))) [sufficient] by (REWRITE_TAC [prob_events; prob] THEN SIMP_TAC []);
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_EXTRACT), sufficient;
|miz}));;

(* The sample space is an event *)
let PROB_CARRIER_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space. prob_carrier p IN prob_events p`,
   ("@binding:Probability/measure.ml:343:4:PROB_CARRIER_IN_EVENTS:0", {miz|!(p:(A)prob_space). (prob_carrier p IN prob_events p)
proof
  let p be (A)prob_space;
  sigma_algebra (prob_events p)
  ==> UNIONS (prob_events p) IN prob_events p [sufficient2] by (REWRITE_TAC [sigma_algebra] THEN MESON_TAC []);
  UNIONS (prob_events p) IN prob_events p [sufficient] by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_SIGMA_ALGEBRA), sufficient2;
qed by REWRITE_TAC [prob_carrier], sufficient;
|miz}));;

(* The empty set is an event *)
let PROB_EMPTY_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space. {} IN prob_events p`,
   ("@binding:Probability/measure.ml:350:4:PROB_EMPTY_IN_EVENTS:0", {miz|!(p:(A)prob_space). ({} IN prob_events p)
proof
  let p be (A)prob_space;
  sigma_algebra (prob_events p) [sufficient] by REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA];
qed by MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY, sufficient;
|miz}));;

(* Complements are events *)
let PROB_COMPL_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p
      ==> (prob_carrier p DIFF a) IN prob_events p`,
   ("@binding:Probability/measure.ml:357:4:PROB_COMPL_IN_EVENTS:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> prob_carrier p DIFF a IN prob_events p)
proof
  forall p (a :A->bool).
      (a :A->bool) IN prob_events p
      ==> UNIONS (prob_events p) DIFF (a :A->bool) IN prob_events p [sufficient]
  proof
    let p be (A)prob_space;
    let a be A->bool;
    assume a IN prob_events p [hyp];
    sigma_algebra (prob_events p) /\ a IN prob_events p [sufficient2] by ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], hyp;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient2;
qed by REWRITE_TAC [prob_carrier], sufficient;
|miz}));;

(* Unions of events are events *)
let PROB_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a UNION b) IN prob_events p`,
   ("@binding:Probability/measure.ml:365:4:PROB_UNION_IN_EVENTS:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p ==> a UNION b IN prob_events p)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  sigma_algebra (prob_events p) /\
  a IN prob_events p /\
  b IN prob_events p [sufficient] by ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], hyp;
qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNION, sufficient;
|miz}));;

(* Intersections of events are events *)
let PROB_INTER_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a INTER b) IN prob_events p`,
   ("@binding:Probability/measure.ml:374:4:PROB_INTER_IN_EVENTS:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p ==> a INTER b IN prob_events p)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  sigma_algebra (prob_events p) /\
  a IN prob_events p /\
  b IN prob_events p [sufficient] by ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], hyp;
qed by MATCH_MP_TAC SIGMA_ALGEBRA_INTER, sufficient;
|miz}));;

(* Differences of events are events *)
let PROB_DIFF_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a DIFF b) IN prob_events p`,
   ("@binding:Probability/measure.ml:383:4:PROB_DIFF_IN_EVENTS:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p ==> a DIFF b IN prob_events p)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  sigma_algebra (prob_events p) /\
  a IN prob_events p /\
  b IN prob_events p [sufficient] by ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], hyp;
qed by MATCH_MP_TAC SIGMA_ALGEBRA_DIFF, sufficient;
|miz}));;

(* Events are subsets of the sample space *)
let PROB_EVENT_SUBSET = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p ==> a SUBSET prob_carrier p`,
   ("@binding:Probability/measure.ml:392:4:PROB_EVENT_SUBSET:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> a SUBSET prob_carrier p) by (REWRITE_TAC [prob_carrier; SUBSET; IN_UNIONS] THEN MESON_TAC []);
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Finite additivity - derived from countable additivity                     *)
(* ------------------------------------------------------------------------- *)

let PROB_ADDITIVE = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b
      ==> prob p (a UNION b) = prob p a + prob p b`,
   ("@binding:Probability/measure.ml:401:4:PROB_ADDITIVE:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b
==> prob p (a UNION b) = prob p a + prob p b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b [hyp];
  (forall n.
       (if n = 0 then a else if n = 1 then b else {}) IN prob_events p) /\
  (forall i j.
       ~(i = j)
       ==> DISJOINT (if i = 0 then a else if i = 1 then b else {})
           (if j = 0 then a else if j = 1 then b else {})) [first]
  proof
    thus forall n.
        (if n = 0 then a else if n = 1 then b else {}) IN prob_events p
    proof
      let n be num;
      cases;
      suppose n = 0 [case_hyp17];
      qed by ASM_REWRITE_TAC [], hyp, case_hyp17;
      suppose ~(n = 0) [case_hyp18];
        (if n = 1 then b else {}) IN prob_events p [reduced]
        proof
          cases;
          suppose n = 1 [case_hyp19];
          qed by ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], hyp, case_hyp19;
          suppose ~(n = 1) [case_hyp20];
          qed by ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], case_hyp20;
        end;
      qed by REWRITE_TAC, case_hyp18, reduced;
    end;
    thus forall i j.
        ~(i = j)
        ==> DISJOINT (if i = 0 then a else if i = 1 then b else {})
            (if j = 0 then a else if j = 1 then b else {})
    proof
      let i j be num;
      assume ~(i = j) [hyp2];
      cases;
      suppose i = 0 [case_hyp];
        cases;
        suppose j = 0 [case_hyp2];
        qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp, case_hyp2;
        suppose ~(j = 0) [case_hyp3];
          cases;
          suppose j = 1 [case_hyp4];
          qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp, case_hyp3, case_hyp4;
          suppose ~(j = 1) [case_hyp5];
          qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp, case_hyp3, case_hyp5;
        end;
      end;
      suppose ~(i = 0) [case_hyp6];
        cases;
        suppose j = 0 [case_hyp7];
          cases;
          suppose i = 1 [case_hyp8];
            DISJOINT b a [sufficient3] by (ONCE_REWRITE_TAC [DISJOINT_SYM] THEN ASM_REWRITE_TAC []), hyp, hyp2, case_hyp6, case_hyp7, case_hyp8;
          qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp6, case_hyp7, case_hyp8, sufficient3;
          suppose ~(i = 1) [case_hyp9];
          qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp6, case_hyp7, case_hyp9;
        end;
        suppose ~(j = 0) [case_hyp10];
          cases;
          suppose i = 1 [case_hyp11];
            cases;
            suppose j = 1 [case_hyp12];
            qed by ASM_MESON_TAC [], hyp, hyp2, case_hyp6, case_hyp10, case_hyp11, case_hyp12;
            suppose ~(j = 1) [case_hyp13];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp6, case_hyp10, case_hyp11, case_hyp13;
          end;
          suppose ~(i = 1) [case_hyp14];
            cases;
            suppose j = 1 [case_hyp15];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp6, case_hyp10, case_hyp14, case_hyp15;
            suppose ~(j = 1) [case_hyp16];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], hyp, hyp2, case_hyp6, case_hyp10, case_hyp14, case_hyp16;
          end;
        end;
      end;
    end;
  end;
  ((((==>) :bool->bool->bool)
    (((((real_sums) :(num->real)->real->(num->bool)->bool)
       (\(n :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((((COND :bool->(A->bool)->(A->bool)->A->bool)
            ((((=) :num->num->bool) (n :num))
             ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
          ((((COND :bool->(A->bool)->(A->bool)->A->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            (b :A->bool)) (EMPTY :A->bool))))))
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((UNIONS :((A->bool)->bool)->A->bool)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
              ((((IN) :num->(num->bool)->bool) (n :num))
               (UNIV :num->bool)))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (b :A->bool)) (EMPTY :A->bool)))))))))))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
   ((((=) :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
       (b :A->bool))))
    (((real_add :real->real->real)
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       (a :A->bool)))
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      (b :A->bool))))) [second]
  proof
    UNIONS {if n = 0 then a else if n = 1 then b else {} | n IN (:num)} =
    a UNION b [first2]
    proof
      forall x.
          (exists n. x IN (if n = 0 then a else if n = 1 then b else {})) <=>
          x IN a \/ x IN b [sufficient4]
      proof
        let x be A;
        (exists n. x IN (if n = 0 then a else if n = 1 then b else {}))
        ==> x IN a \/ x IN b [forward]
        proof
          now [sufficient5]
            let n be num;
            thus x IN (if n = 0 then a else if n = 1 then b else {})
            ==> x IN a \/ x IN b
            proof
              cases;
              suppose n = 0 [case_hyp21];
                x IN a ==> x IN a \/ x IN b [reduced2] by MESON_TAC [], hyp, case_hyp21;
              qed by REWRITE_TAC, case_hyp21, reduced2;
              suppose ~(n = 0) [case_hyp22];
                x IN (if n = 1 then b else {}) ==> x IN a \/ x IN b [reduced3]
                proof
                  cases;
                  suppose n = 1 [case_hyp23];
                    x IN b ==> x IN a \/ x IN b [reduced4] by MESON_TAC [], hyp, case_hyp22, case_hyp23;
                  qed by REWRITE_TAC, case_hyp23, reduced4;
                  suppose ~(n = 1) [case_hyp24];
                  qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [NOT_IN_EMPTY]), hyp, case_hyp22, case_hyp24;
                end;
              qed by REWRITE_TAC, case_hyp22, reduced3;
            end;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC), hyp, sufficient5;
        x IN a \/ x IN b
        ==> (exists n. x IN (if n = 0 then a else if n = 1 then b else {})) [backward]
        proof
          now [first3]
            assume x IN a [hyp3];
            thus exists n. x IN (if n = 0 then a else if n = 1 then b else {})
            proof
              take 0;
            qed by ASM_REWRITE_TAC [], hyp3;
          end;
          now [second2]
            assume x IN b [hyp4];
            thus exists n. x IN (if n = 0 then a else if n = 1 then b else {})
            proof
              take 1;
            qed by ASM_REWRITE_TAC [ARITH_EQ], hyp4;
          end;
        qed by STRIP_TAC, hyp, first3, second2;
      qed by EQ_TAC, forward, backward;
    qed by REWRITE_TAC
      [UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM; IN_UNION; NOT_IN_EMPTY], sufficient4;
    ((((==>) :bool->bool->bool)
      (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((((COND :bool->(A->bool)->(A->bool)->A->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (b :A->bool)) (EMPTY :A->bool))))))
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
          (b :A->bool))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :real->real->bool)
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
         (b :A->bool))))
      (((real_add :real->real->real)
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         (a :A->bool)))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        (b :A->bool))))) [second3]
    proof
      assume (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((((COND :bool->(A->bool)->(A->bool)->A->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (b :A->bool)) (EMPTY :A->bool))))))
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
          (b :A->bool))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [hyp5];
      exists N.
          forall n.
              N <= n
              ==> sum (0..n)
                  (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                  prob p a + prob p b [sufficient9]
      proof
        take 1;
        now [sufficient10]
          let N be num;
          thus 1 <= N
          ==> sum (0..N)
              (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b
          proof
            assume 1 <= N [hyp6];
            0 <= N [first4] by ASM_ARITH_TAC;
            sum (0..N) (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
            (\n. prob p (if n = 0 then a else if n = 1 then b else {})) 0 +
            sum (0 + 1..N)
            (\n. prob p (if n = 0 then a else if n = 1 then b else {}))
            ==> sum (0..N)
                (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                prob p a + prob p b [second4]
            proof
              sum (2..N) (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              &0 [first5]
              proof
                forall i.
                    2 <= i /\ i <= N
                    ==> (\n. prob p (if n = 0 then a else if n = 1 then b else {})) i =
                        &0 [sufficient19]
                proof
                  let i be num;
                  assume 2 <= i /\ i <= N [hyp7];
                  ~(i = 0) /\ ~(i = 1) [first6] by ASM_ARITH_TAC, hyp, hyp5, hyp6, hyp7;
                  prob p {} = &0 [second5] by REWRITE_TAC [PROB_EMPTY];
                qed by SUBGOAL_THEN (parse_term "~(i = 0) /\\ ~(i = 1)")
                  (fun th -> REWRITE_TAC [th]), hyp, hyp5, hyp6, hyp7, first6, second5;
              qed by MATCH_MP_TAC SUM_EQ_0_NUMSEG, sufficient19;
              prob p a + prob p b + &0 = prob p a + prob p b [second6] by REAL_ARITH_TAC, hyp, hyp5, hyp6;
              prob p a +
              prob p b +
              sum (2..N) (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b [sufficient18] by SUBGOAL_THEN
                (parse_term
                   "sum (2..N) (\\n. prob (p:A prob_space)\n     (if n = 0 then a else if n = 1 then b else ({}:A->bool))) = &0")
                SUBST1_TAC, hyp, hyp5, hyp6, first5, second6;
              prob p a +
              prob p (if 1 = 0 then a else b) +
              sum (1 + 1..N)
              (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b [sufficient17] by CONV_TAC NUM_REDUCE_CONV, hyp, hyp5, hyp6, sufficient18;
              sum (1..N) (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p (if 1 = 0 then a else b) +
              sum (1 + 1..N)
              (\n. prob p (if n = 0 then a else if n = 1 then b else {}))
              ==> prob p a +
                  sum (1..N)
                  (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                  prob p a + prob p b [sufficient16] by DISCH_THEN SUBST1_TAC, hyp, hyp5, hyp6, sufficient17;
              (1 <= N
               ==> sum (1..N)
                   (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                   (\n. prob p (if n = 0 then a else if n = 1 then b else {})) 1 +
                   sum (1 + 1..N)
                   (\n. prob p (if n = 0 then a else if n = 1 then b else {})))
              ==> prob p a +
                  sum (1..N)
                  (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                  prob p a + prob p b [sufficient15] by ASM_REWRITE_TAC [], hyp, hyp5, hyp6, sufficient16;
              prob p a +
              sum (1..N) (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b [sufficient14] by MP_TAC
                (SPECL
                   [parse_term
                      "\\n. prob (p:A prob_space) (if n = 0 then a\n                   else if n = 1 then b else ({}:A->bool))";
                   parse_term "1";
                   parse_term "N:num"] SUM_CLAUSES_LEFT), hyp, hyp5, hyp6, sufficient15;
              prob p (if 0 = 0 then a else if 0 = 1 then b else {}) +
              sum (0 + 1..N)
              (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b [sufficient13] by CONV_TAC NUM_REDUCE_CONV, hyp, hyp5, hyp6, sufficient14;
              (\n. prob p (if n = 0 then a else if n = 1 then b else {})) 0 +
              sum (0 + 1..N)
              (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
              prob p a + prob p b [sufficient12] by TRY BETA_TAC, hyp, hyp5, hyp6, sufficient13;
            qed by DISCH_THEN SUBST1_TAC, hyp, hyp5, hyp6, sufficient12;
            (0 <= N
             ==> sum (0..N)
                 (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                 (\n. prob p (if n = 0 then a else if n = 1 then b else {})) 0 +
                 sum (0 + 1..N)
                 (\n. prob p (if n = 0 then a else if n = 1 then b else {})))
            ==> sum (0..N)
                (\n. prob p (if n = 0 then a else if n = 1 then b else {})) =
                prob p a + prob p b [sufficient11] by ANTS_TAC, hyp, hyp5, hyp6, first4, second4;
          qed by MP_TAC
            (SPECL
               [parse_term
                  "\\n. prob (p:A prob_space) (if n = 0 then a\n                   else if n = 1 then b else ({}:A->bool))";
               parse_term "0";
               parse_term "N:num"] SUM_CLAUSES_LEFT), hyp, hyp5, hyp6, sufficient11;
        end;
      qed by X_GEN_TAC (parse_term "N:num"), hyp, hyp5, sufficient10;
      eventually
      (\x.
           (\n.
                sum (0..n)
                (\n. prob p (if n = 0 then a else if n = 1 then b else {})))
           x =
           prob p a + prob p b)
      sequentially [sufficient8] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient9;
      ((\n.
            sum (0..n)
            (\n. prob p (if n = 0 then a else if n = 1 then b else {}))) --->
       prob p a + prob p b)
      sequentially [sufficient7] by MATCH_MP_TAC REALLIM_EVENTUALLY, sufficient8;
      (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((((COND :bool->(A->bool)->(A->bool)->A->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (b :A->bool)) (EMPTY :A->bool))))))
        (((real_add :real->real->real)
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           (a :A->bool)))
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          (b :A->bool))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient6] by REWRITE_TAC [real_sums; FROM_0; INTER_UNIV], sufficient7;
    qed by SUBGOAL_THEN
      (parse_term
         "((\\n. prob p (if n = 0 then a\n                    else if n = 1 then b\n                    else ({}:A->bool))) real_sums\n      (prob p a + prob p b)) (from 0)")
      (fun h2 ->
         FIRST_X_ASSUM
           (fun h1 -> ACCEPT_TAC (MATCH_MP REAL_SERIES_UNIQUE (CONJ h1 h2)))), hyp, hyp5, sufficient6;
  qed by SUBGOAL_THEN
    (parse_term
       "UNIONS {(if n = 0 then a\n               else if n = 1 then b\n               else ({}:A->bool)) | n IN (:num)} = a UNION b")
    (fun th -> REWRITE_TAC [th]), hyp, first2, second3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (b :A->bool)) (EMPTY :A->bool))))
           ((prob_events :(A)prob_space->(A->bool)->bool)
            (p :(A)prob_space))))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((!) :(num->bool)->bool)
          (\(j :num).
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (i :num)) (j :num))))
            (((DISJOINT :(A->bool)->(A->bool)->bool)
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (i :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (i :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool))))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (j :num))
                 ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (j :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (b :A->bool)) (EMPTY :A->bool)))))))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((((COND :bool->(A->bool)->(A->bool)->A->bool)
             ((((=) :num->num->bool) (n :num))
              ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
           ((((COND :bool->(A->bool)->(A->bool)->A->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (b :A->bool)) (EMPTY :A->bool))))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool)))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
   ((((=) :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
       (b :A->bool))))
    (((real_add :real->real->real)
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       (a :A->bool)))
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      (b :A->bool))))) [sufficient2] by ANTS_TAC, hyp, first, second;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
            ((\(n :num).
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool)))) (n :num)))
           ((prob_events :(A)prob_space->(A->bool)->bool)
            (p :(A)prob_space))))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((!) :(num->bool)->bool)
          (\(j :num).
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (i :num)) (j :num))))
            (((DISJOINT :(A->bool)->(A->bool)->bool)
              ((\(n :num).
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))) (i :num)))
             ((\(n :num).
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (b :A->bool)) (EMPTY :A->bool)))) (j :num))))))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((\(n :num).
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (b :A->bool)) (EMPTY :A->bool)))) (n :num)))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((\(n :num).
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))) (n :num))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
   ((((=) :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
       (b :A->bool))))
    (((real_add :real->real->real)
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       (a :A->bool)))
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      (b :A->bool))))) [sufficient] by TRY BETA_TAC, hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [parse_term "p:A prob_space";
     parse_term
       "(\\n. if n = 0 then a\n                       else if n = 1 then b\n                       else ({}:A->bool)):num->A->bool"]
     PROB_COUNTABLY_ADDITIVE), hyp, sufficient;
|miz}));;


(* Probability of complement *)
let PROB_COMPL = Miz3_inline.prove
  (`!p:A prob_space a.
      a IN prob_events p ==> prob p (prob_carrier p DIFF a) = &1 - prob p a`,
   ("@binding:Probability/measure.ml:489:4:PROB_COMPL:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> prob p (prob_carrier p DIFF a) = &1 - prob p a)
proof
  let p be (A)prob_space;
  let a be A->bool;
  assume a IN prob_events p [hyp];
  a SUBSET prob_carrier p [fact] by ASM_MESON_TAC [PROB_EVENT_SUBSET], hyp;
  prob p (prob_carrier p) = prob p a + prob p (prob_carrier p DIFF a) [first]
  proof
    prob_carrier p = a UNION prob_carrier p DIFF a [first2] by ASM SET_TAC [], hyp, fact;
    prob p (a UNION prob_carrier p DIFF a) =
    prob p a + prob p (prob_carrier p DIFF a) [second]
    proof
      DISJOINT a (prob_carrier p DIFF a) [sufficient2] by (REWRITE_TAC [DISJOINT] THEN ASM SET_TAC []), hyp, fact;
      a IN prob_events p /\
      prob_carrier p DIFF a IN prob_events p /\
      DISJOINT a (prob_carrier p DIFF a) [sufficient] by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], hyp, fact, sufficient2;
    qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient;
  qed by SUBGOAL_THEN
    `prob_carrier p = a UNION (prob_carrier p DIFF a:A->bool)`
    (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]), hyp, fact, first2, second;
  prob p (prob_carrier p) = prob p a + prob p (prob_carrier p DIFF a)
  ==> prob p (prob_carrier p DIFF a) = &1 - prob p a [second2] by (REWRITE_TAC [PROB_SPACE] THEN REAL_ARITH_TAC), hyp, fact;
qed by SUBGOAL_THEN
  `prob p (prob_carrier p:A->bool) =
      prob p a + prob p (prob_carrier p DIFF a)`
  MP_TAC, hyp, fact, first, second2;
|miz}));;

(* Probability is at most 1 *)
let PROB_LE_1 = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p ==> prob p a <= &1`,
   ("@binding:Probability/measure.ml:508:4:PROB_LE_1:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> prob p a <= &1)
proof
  let p be (A)prob_space;
  let a be A->bool;
  assume a IN prob_events p [hyp];
  &1 = prob p a + prob p (prob_carrier p DIFF a) [first] by (ASM_SIMP_TAC [PROB_COMPL] THEN REAL_ARITH_TAC), hyp;
  &1 = prob p a + prob p (prob_carrier p DIFF a) ==> prob p a <= &1 [second]
  proof
    prob_carrier p DIFF a IN prob_events p [sufficient2] by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], hyp;
    &0 <= prob p (prob_carrier p DIFF a) [sufficient] by MATCH_MP_TAC PROB_POSITIVE, sufficient2;
  qed by MATCH_MP_TAC (REAL_ARITH `&0 <= y ==> &1 = x + y ==> x <= &1`), sufficient;
qed by SUBGOAL_THEN
  `&1 = prob p a + prob p (prob_carrier p DIFF a:A->bool)`
  MP_TAC, hyp, first, second;
|miz}));;

(* Monotonicity of probability *)
let PROB_MONO = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
      ==> prob p a <= prob p b`,
   ("@binding:Probability/measure.ml:519:4:PROB_MONO:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
==> prob p a <= prob p b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ a SUBSET b [hyp];
  b = a UNION b DIFF a [first] by ASM SET_TAC [], hyp;
  prob p a <= prob p (a UNION b DIFF a) [second]
  proof
    prob p (a UNION b DIFF a) = prob p a + prob p (b DIFF a) [first2]
    proof
      a IN prob_events p /\
      b DIFF a IN prob_events p /\
      DISJOINT a (b DIFF a) [sufficient] by (ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp;
    qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient;
    prob p a <= prob p a + prob p (b DIFF a) [second2]
    proof
      b DIFF a IN prob_events p [sufficient3] by ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS], hyp;
      &0 <= prob p (b DIFF a) [sufficient2] by MATCH_MP_TAC PROB_POSITIVE, sufficient3;
    qed by MATCH_MP_TAC (REAL_ARITH `&0 <= y ==> x <= x + y`), sufficient2;
  qed by SUBGOAL_THEN
    `prob p (a UNION (b DIFF a):A->bool) = prob p a + prob p (b DIFF a)`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN `b = a UNION (b DIFF a:A->bool)` SUBST1_TAC, hyp, first, second;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Inclusion-exclusion for two events                                        *)
(* ------------------------------------------------------------------------- *)

let PROB_UNION = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b)`,
   ("@binding:Probability/measure.ml:540:4:PROB_UNION:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p
==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  a UNION b = a UNION b DIFF a [first] by SET_TAC [], hyp;
  prob p (a UNION b DIFF a) = prob p a + prob p b - prob p (a INTER b) [second]
  proof
    prob p (a UNION b DIFF a) = prob p a + prob p (b DIFF a) [first2]
    proof
      a IN prob_events p /\
      b DIFF a IN prob_events p /\
      DISJOINT a (b DIFF a) [sufficient] by (ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp;
    qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient;
    prob p a + prob p (b DIFF a) = prob p a + prob p b - prob p (a INTER b) [second2]
    proof
      prob p b = prob p (a INTER b) + prob p (b DIFF a) [first3]
      proof
        b = a INTER b UNION b DIFF a [first4] by SET_TAC [], hyp;
        prob p (a INTER b UNION b DIFF a) =
        prob p (a INTER b) + prob p (b DIFF a) [second3]
        proof
          a INTER b IN prob_events p /\
          b DIFF a IN prob_events p /\
          DISJOINT (a INTER b) (b DIFF a) [sufficient2] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp;
        qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient2;
      qed by SUBGOAL_THEN `b = (a INTER b) UNION (b DIFF a):A->bool`
        (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]), hyp, first4, second3;
      prob p b = prob p (a INTER b) + prob p (b DIFF a)
      ==> prob p a + prob p (b DIFF a) =
          prob p a + prob p b - prob p (a INTER b) [second4] by REAL_ARITH_TAC, hyp;
    qed by SUBGOAL_THEN
      `prob p (b:A->bool) = prob p (a INTER b) + prob p (b DIFF a)`
      MP_TAC, hyp, first3, second4;
  qed by SUBGOAL_THEN
    `prob p (a UNION (b DIFF a):A->bool) = prob p a + prob p (b DIFF a)`
    SUBST1_TAC, hyp, first2, second2;
qed by SUBGOAL_THEN `a UNION b = a UNION (b DIFF a):A->bool` SUBST1_TAC, hyp, first, second;
|miz}));;

(* Inclusion-exclusion for three events *)

let PROB_UNION_3 = Miz3_inline.prove
  (`!p:A prob_space a b c.
      a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
      ==> prob p (a UNION b UNION c) =
          prob p a + prob p b + prob p c -
          prob p (a INTER b) - prob p (a INTER c) - prob p (b INTER c) +
          prob p (a INTER b INTER c)`,
   ("@binding:Probability/measure.ml:566:4:PROB_UNION_3:0", {miz|!(p:(A)prob_space) a b c. (a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
==> prob p (a UNION b UNION c) =
    prob p a +
    prob p b +
    prob p c -
    prob p (a INTER b) -
    prob p (a INTER c) -
    prob p (b INTER c) +
    prob p (a INTER b INTER c))
proof
  let p be (A)prob_space;
  let a b c be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p [hyp];
  prob p (a UNION b UNION c) =
  prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c))
  ==> prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c)) =
      prob p a +
      prob p b +
      prob p c -
      prob p (a INTER b) -
      prob p (a INTER c) -
      prob p (b INTER c) +
      prob p (a INTER b INTER c) [sufficient2]
  proof
    assume prob p (a UNION b UNION c) =
    prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c)) [hyp2];
    prob p (b UNION c) = prob p b + prob p c - prob p (b INTER c)
    ==> prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c)) =
        prob p a +
        prob p b +
        prob p c -
        prob p (a INTER b) -
        prob p (a INTER c) -
        prob p (b INTER c) +
        prob p (a INTER b INTER c) [sufficient4]
    proof
      assume prob p (b UNION c) = prob p b + prob p c - prob p (b INTER c) [hyp3];
      a INTER (b UNION c) = a INTER b UNION a INTER c [first] by SET_TAC [], hyp, hyp2, hyp3;
      prob p a + prob p (b UNION c) - prob p (a INTER b UNION a INTER c) =
      prob p a +
      prob p b +
      prob p c - prob p (a INTER b) - prob p (a INTER c) - prob p (b INTER c) +
      prob p (a INTER b INTER c) [second]
      proof
        (a INTER b) INTER a INTER c = a INTER b INTER c [first2] by SET_TAC [], hyp, hyp2, hyp3;
        prob p (a INTER b UNION a INTER c) =
        prob p (a INTER b) + prob p (a INTER c) - prob p (a INTER b INTER c)
        ==> prob p a +
            (prob p b + prob p c - prob p (b INTER c)) -
            (prob p (a INTER b) +
             prob p (a INTER c) - prob p (a INTER b INTER c)) =
            prob p a +
            prob p b +
            prob p c -
            prob p (a INTER b) -
            prob p (a INTER c) -
            prob p (b INTER c) +
            prob p (a INTER b INTER c) [second2] by REAL_ARITH_TAC, hyp, hyp2, hyp3;
        prob p (a INTER b UNION a INTER c) =
        prob p (a INTER b) +
        prob p (a INTER c) - prob p ((a INTER b) INTER a INTER c)
        ==> prob p a +
            (prob p b + prob p c - prob p (b INTER c)) -
            (prob p (a INTER b) +
             prob p (a INTER c) - prob p ((a INTER b) INTER a INTER c)) =
            prob p a +
            prob p b +
            prob p c -
            prob p (a INTER b) -
            prob p (a INTER c) -
            prob p (b INTER c) +
            prob p (a INTER b INTER c) [sufficient6] by SUBGOAL_THEN
          `((a:A->bool) INTER b) INTER (a INTER c) = a INTER (b INTER c)`
          (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, first2, second2;
        (a INTER b IN prob_events p /\ a INTER c IN prob_events p
         ==> prob p (a INTER b UNION a INTER c) =
             prob p (a INTER b) +
             prob p (a INTER c) - prob p ((a INTER b) INTER a INTER c))
        ==> prob p a + prob p (b UNION c) - prob p (a INTER b UNION a INTER c) =
            prob p a +
            prob p b +
            prob p c -
            prob p (a INTER b) -
            prob p (a INTER c) -
            prob p (b INTER c) +
            prob p (a INTER b INTER c) [sufficient5] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], hyp, hyp2, hyp3, sufficient6;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `a INTER b:A->bool`;
           `a INTER c:A->bool`] PROB_UNION), hyp, hyp2, hyp3, sufficient5;
    qed by SUBGOAL_THEN
      `(a:A->bool) INTER (b UNION c) = (a INTER b) UNION (a INTER c)`
      SUBST1_TAC, hyp, hyp2, hyp3, first, second;
    (b IN prob_events p /\ c IN prob_events p
     ==> prob p (b UNION c) = prob p b + prob p c - prob p (b INTER c))
    ==> prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c)) =
        prob p a +
        prob p b +
        prob p c -
        prob p (a INTER b) -
        prob p (a INTER c) -
        prob p (b INTER c) +
        prob p (a INTER b INTER c) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
  qed by MP_TAC
    (ISPECL
       [`p:A prob_space`;
       `b:A->bool`;
       `c:A->bool`] PROB_UNION), hyp, hyp2, sufficient3;
  (a IN prob_events p /\ b UNION c IN prob_events p
   ==> prob p (a UNION b UNION c) =
       prob p a + prob p (b UNION c) - prob p (a INTER (b UNION c)))
  ==> prob p (a UNION b UNION c) =
      prob p a +
      prob p b +
      prob p c -
      prob p (a INTER b) -
      prob p (a INTER c) -
      prob p (b INTER c) +
      prob p (a INTER b INTER c) [sufficient] by ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `a:A->bool`;
     `b UNION c:A->bool`] PROB_UNION), hyp, sufficient;
|miz}));;

let PROB_SUBADDITIVE = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p (a UNION b) <= prob p a + prob p b`,
   ("@binding:Probability/measure.ml:589:4:PROB_SUBADDITIVE:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p
==> prob p (a UNION b) <= prob p a + prob p b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  a INTER b IN prob_events p [sufficient3] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], hyp;
  &0 <= prob p (a INTER b) [sufficient2] by MATCH_MP_TAC PROB_POSITIVE, sufficient3;
  prob p a + prob p b - prob p (a INTER b) <= prob p a + prob p b [sufficient] by MATCH_MP_TAC (REAL_ARITH `&0 <= z ==> x + y - z <= x + y`), sufficient2;
qed by ASM_SIMP_TAC [PROB_UNION], hyp, sufficient;
|miz}));;

let PROB_SUBADDITIVE_3 = Miz3_inline.prove
  (`!p:A prob_space a b c.
      a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
      ==> prob p (a UNION b UNION c) <= prob p a + prob p b + prob p c`,
   ("@binding:Probability/measure.ml:599:4:PROB_SUBADDITIVE_3:0", {miz|!(p:(A)prob_space) a b c. (a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
==> prob p (a UNION b UNION c) <= prob p a + prob p b + prob p c)
proof
  let p be (A)prob_space;
  let a b c be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p [hyp];
  a INTER b INTER c IN prob_events p /\
  a INTER b IN prob_events p /\
  a INTER b INTER c SUBSET a INTER b [sufficient4] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SET_TAC []), hyp;
  prob p (a INTER b INTER c) <= prob p (a INTER b) [sufficient3] by MATCH_MP_TAC PROB_MONO, sufficient4;
  &0 <= prob p (a INTER c) /\
  &0 <= prob p (b INTER c) /\
  prob p (a INTER b INTER c) <= prob p (a INTER b) [sufficient2] by ASM_SIMP_TAC [PROB_POSITIVE; PROB_INTER_IN_EVENTS], hyp, sufficient3;
  prob p a +
  prob p b +
  prob p c - prob p (a INTER b) - prob p (a INTER c) - prob p (b INTER c) +
  prob p (a INTER b INTER c) <=
  prob p a + prob p b + prob p c [sufficient] by MATCH_MP_TAC
    (REAL_ARITH
       `&0 <= ac /\ &0 <= bc /\ abc <= ab
        ==> a + b + c - ab - ac - bc + abc <= a + b + c`), sufficient2;
qed by ASM_SIMP_TAC [PROB_UNION_3], hyp, sufficient;
|miz}));;

(* General inclusion-exclusion for finite families of events *)

let PROB_INCLUSION_EXCLUSION = Miz3_inline.prove
  (`!p:A prob_space A.
      FINITE A /\ A SUBSET prob_events p
      ==> prob p (UNIONS A) =
          sum {B | B SUBSET A /\ ~(B = {})}
              (\B. (-- &1) pow (CARD B + 1) * prob p (INTERS B))`,
   ("@binding:Probability/measure.ml:613:4:PROB_INCLUSION_EXCLUSION:0", {miz|!(p:(A)prob_space) A. (FINITE A /\ A SUBSET prob_events p
==> prob p (UNIONS A) =
    sum {B | B SUBSET A /\ ~(B = {})}
    (\B. -- &1 pow (CARD B + 1) * prob p (INTERS B)))
proof
  let p be (A)prob_space;
  let A be (A->bool)->bool;
  assume FINITE A /\ A SUBSET prob_events p [hyp];
  exists P.
      (forall s t.
           P s /\ P t /\ DISJOINT s t
           ==> prob p (s UNION t) = prob p s + prob p t) /\
      P {} /\
      (forall s t.
           P s /\ P t ==> P (s INTER t) /\ P (s UNION t) /\ P (s DIFF t)) /\
      FINITE A /\
      (forall a. a IN A ==> P a) [sufficient]
  proof
    take \s. s IN prob_events p;
    forall s t.
        s IN prob_events p /\ t IN prob_events p /\ DISJOINT s t
        ==> prob p (s UNION t) = prob p s + prob p t [branch]
    proof
      let s t be A->bool;
      assume s IN prob_events p /\ t IN prob_events p /\ DISJOINT s t [hyp2];
    qed by MATCH_MP_TAC PROB_ADDITIVE, hyp2;
    forall s t.
        s IN prob_events p /\ t IN prob_events p
        ==> s INTER t IN prob_events p /\
            s UNION t IN prob_events p /\
            s DIFF t IN prob_events p [branch2]
    proof
      now [branch3]
        let s t be A->bool;
        assume s IN prob_events p [hyp3];
        assume t IN prob_events p [hyp4];
        thus s INTER t IN prob_events p
        proof
          s IN prob_events p /\ t IN prob_events p [sufficient3] by ASM_REWRITE_TAC [], hyp3, hyp4;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient3;
      end;
      now [branch4]
        let s t be A->bool;
        assume s IN prob_events p [hyp5];
        assume t IN prob_events p [hyp6];
        thus s UNION t IN prob_events p
        proof
          s IN prob_events p /\ t IN prob_events p [sufficient4] by ASM_REWRITE_TAC [], hyp5, hyp6;
        qed by MATCH_MP_TAC PROB_UNION_IN_EVENTS, sufficient4;
      end;
      now [branch5]
        let s t be A->bool;
        assume s IN prob_events p [hyp7];
        assume t IN prob_events p [hyp8];
        thus s DIFF t IN prob_events p
        proof
          s IN prob_events p /\ t IN prob_events p [sufficient5] by ASM_REWRITE_TAC [], hyp7, hyp8;
        qed by MATCH_MP_TAC PROB_DIFF_IN_EVENTS, sufficient5;
      end;
    qed by REPEAT STRIP_TAC, hyp, branch3, branch4, branch5;
    forall a. a IN A ==> a IN prob_events p [branch6] by ASM SET_TAC [], hyp;
    (forall s t.
         s IN prob_events p /\ t IN prob_events p /\ DISJOINT s t
         ==> prob p (s UNION t) = prob p s + prob p t) /\
    (forall s t.
         s IN prob_events p /\ t IN prob_events p
         ==> s INTER t IN prob_events p /\
             s UNION t IN prob_events p /\
             s DIFF t IN prob_events p) /\
    (forall a. a IN A ==> a IN prob_events p) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch6;
  qed by ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], hyp, sufficient2;
qed by MATCH_MP_TAC INCLUSION_EXCLUSION_REAL_RESTRICTED, sufficient;
|miz}));;

(* Boole's inequality for finite families of events *)

let PROB_SUBADDITIVE_FINITE = Miz3_inline.prove
  (`!p:A prob_space A.
      FINITE A /\ A SUBSET prob_events p
      ==> prob p (UNIONS A) <= sum A (prob p)`,
   ("@binding:Probability/measure.ml:632:4:PROB_SUBADDITIVE_FINITE:0", {miz|!(p:(A)prob_space) A. (FINITE A /\ A SUBSET prob_events p
==> prob p (UNIONS A) <= sum A (prob p))
proof
  let p be (A)prob_space;
  ({} SUBSET prob_events p ==> prob p (UNIONS {}) <= sum {} (prob p)) /\
  (forall x A.
       (A SUBSET prob_events p ==> prob p (UNIONS A) <= sum A (prob p)) /\
       ~(x IN A) /\
       FINITE A
       ==> x INSERT A SUBSET prob_events p
       ==> prob p (UNIONS (x INSERT A)) <= sum (x INSERT A) (prob p)) [sufficient2]
  proof
    thus {} SUBSET prob_events p ==> prob p (UNIONS {}) <= sum {} (prob p) by REWRITE_TAC [UNIONS_0; SUM_CLAUSES; PROB_EMPTY; REAL_LE_REFL];
    thus forall x A.
        (A SUBSET prob_events p ==> prob p (UNIONS A) <= sum A (prob p)) /\
        ~(x IN A) /\
        FINITE A
        ==> x INSERT A SUBSET prob_events p
        ==> prob p (UNIONS (x INSERT A)) <= sum (x INSERT A) (prob p)
    proof
      let x be A->bool;
      let A be (A->bool)->bool;
      assume (A SUBSET prob_events p ==> prob p (UNIONS A) <= sum A (prob p)) /\
      ~(x IN A) /\
      FINITE A [hyp];
      A SUBSET prob_events p ==> prob p (UNIONS A) <= sum A (prob p) [part] by MESON_TAC, hyp;
      ~(x IN A) [part2] by MESON_TAC, hyp;
      FINITE A [part3] by MESON_TAC, hyp;
      assume x INSERT A SUBSET prob_events p [hyp2];
      exists y.
          prob p (x UNION UNIONS A) <= y /\ y <= prob p x + sum A (prob p) [sufficient4]
      proof
        take prob p x + prob p (UNIONS A);
        thus prob p (x UNION UNIONS A) <= prob p x + prob p (UNIONS A)
        proof
          x IN prob_events p /\ UNIONS A IN prob_events p [sufficient7]
          proof
            thus x IN prob_events p by ASM SET_TAC [], part, part2, part3, hyp2;
            thus UNIONS A IN prob_events p
            proof
              sigma_algebra (prob_events p) /\ A SUBSET prob_events p /\ FINITE A [sufficient8] by (ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN ASM SET_TAC []), part, part2, part3, hyp2;
            qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE, sufficient8;
          end;
        qed by MATCH_MP_TAC PROB_SUBADDITIVE, sufficient7;
        thus prob p x + prob p (UNIONS A) <= prob p x + sum A (prob p)
        proof
          A SUBSET prob_events p [sufficient6] by ASM SET_TAC [], part2, part3, hyp2;
          prob p (UNIONS A) <= sum A (prob p) [sufficient5] by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, hyp2, sufficient6;
        qed by MATCH_MP_TAC REAL_LE_LADD_IMP, sufficient5;
      end;
      prob p (x UNION UNIONS A) <= prob p x + sum A (prob p) [sufficient3] by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
    qed by ASM_SIMP_TAC [UNIONS_INSERT; SUM_CLAUSES], part, part2, part3, hyp2, sufficient3;
  end;
  forall A.
      FINITE A
      ==> A SUBSET prob_events p
      ==> prob p (UNIONS A) <= sum A (prob p) [sufficient] by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ], sufficient;
|miz}));;

let PROB_DIFF = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p (a DIFF b) = prob p a - prob p (a INTER b)`,
   ("@binding:Probability/measure.ml:650:4:PROB_DIFF:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p
==> prob p (a DIFF b) = prob p a - prob p (a INTER b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  a = a INTER b UNION a DIFF b [first] by SET_TAC [], hyp;
  a = a INTER b UNION a DIFF b
  ==> prob p (a DIFF b) = prob p a - prob p (a INTER b) [second]
  proof
    prob p (a INTER b UNION a DIFF b) =
    prob p (a INTER b) + prob p (a DIFF b) [first2]
    proof
      a INTER b IN prob_events p /\
      a DIFF b IN prob_events p /\
      DISJOINT (a INTER b) (a DIFF b) [sufficient2] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp;
    qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient2;
    prob p a = prob p (a INTER b) + prob p (a DIFF b)
    ==> prob p (a DIFF b) = prob p a - prob p (a INTER b) [second2] by REAL_ARITH_TAC, hyp;
    prob p a = prob p (a INTER b UNION a DIFF b)
    ==> prob p (a DIFF b) = prob p a - prob p (a INTER b) [sufficient] by SUBGOAL_THEN
      `prob p ((a INTER b) UNION (a DIFF b):A->bool) =
          prob p (a INTER b) + prob p (a DIFF b)`
      SUBST1_TAC, hyp, first2, second2;
  qed by DISCH_THEN
    (fun th -> MP_TAC (AP_TERM `prob (p:A prob_space)` th)), hyp, sufficient;
qed by SUBGOAL_THEN `a:A->bool = (a INTER b) UNION (a DIFF b)` MP_TAC, hyp, first, second;
|miz}));;

let PROB_DIFF_SUBSET = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
      ==> prob p (b DIFF a) = prob p b - prob p a`,
   ("@binding:Probability/measure.ml:667:4:PROB_DIFF_SUBSET:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
==> prob p (b DIFF a) = prob p b - prob p a)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ a SUBSET b [hyp];
  prob p (b INTER a) = prob p a [sufficient2] by (AP_TERM_TAC THEN ASM SET_TAC []), hyp;
  prob p b - prob p (b INTER a) = prob p b - prob p a [sufficient] by AP_TERM_TAC, sufficient2;
qed by ASM_SIMP_TAC [PROB_DIFF], hyp, sufficient;
|miz}));;

(* Countable unions of events are events *)
let PROB_COUNTABLE_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space s.
      s SUBSET prob_events p /\ COUNTABLE s
      ==> UNIONS s IN prob_events p`,
   ("@binding:Probability/measure.ml:676:4:PROB_COUNTABLE_UNION_IN_EVENTS:0", {miz|!(p:(A)prob_space) s. (s SUBSET prob_events p /\ COUNTABLE s ==> UNIONS s IN prob_events p)
proof
  let p be (A)prob_space;
  let s be (A->bool)->bool;
  assume s SUBSET prob_events p /\ COUNTABLE s [hyp];
  s SUBSET prob_events p [part] by MESON_TAC, hyp;
  COUNTABLE s [part2] by MESON_TAC, hyp;
  UNIONS (prob_events p) IN prob_events p /\
  (forall a.
       a IN prob_events p
       ==> UNIONS (prob_events p) DIFF a IN prob_events p) /\
  (forall s.
       s SUBSET prob_events p /\ COUNTABLE s
       ==> UNIONS s IN prob_events p)
  ==> UNIONS s IN prob_events p [sufficient2]
  proof
    assume UNIONS (prob_events p) IN prob_events p /\
    (forall a.
         a IN prob_events p
         ==> UNIONS (prob_events p) DIFF a IN prob_events p) /\
    (forall s.
         s SUBSET prob_events p /\ COUNTABLE s
         ==> UNIONS s IN prob_events p) [hyp2];
    UNIONS (prob_events p) IN prob_events p [part3] by MESON_TAC, hyp2;
    forall a.
        a IN prob_events p
        ==> UNIONS (prob_events p) DIFF a IN prob_events p [part4] by MESON_TAC, hyp2;
    forall s.
        s SUBSET prob_events p /\ COUNTABLE s ==> UNIONS s IN prob_events p [part5] by MESON_TAC, hyp2;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, hyp;
  sigma_algebra (prob_events p) ==> UNIONS s IN prob_events p [sufficient] by REWRITE_TAC [sigma_algebra], sufficient2;
qed by MP_TAC (SPEC `p:A prob_space` PROB_SPACE_SIGMA_ALGEBRA), part, part2, sufficient;
|miz}));;

let PROB_FINITE_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space s.
      s SUBSET prob_events p /\ FINITE s
      ==> UNIONS s IN prob_events p`,
   ("@binding:Probability/measure.ml:686:4:PROB_FINITE_UNION_IN_EVENTS:0", {miz|!(p:(A)prob_space) s. (s SUBSET prob_events p /\ FINITE s ==> UNIONS s IN prob_events p)
proof
  let p be (A)prob_space;
  let s be (A->bool)->bool;
  assume s SUBSET prob_events p /\ FINITE s [hyp];
  s SUBSET prob_events p /\ COUNTABLE s [sufficient] by ASM_SIMP_TAC [FINITE_IMP_COUNTABLE], hyp;
qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient;
|miz}));;

let PROB_COUNTABLE_INTERS_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space s.
      s SUBSET prob_events p /\ COUNTABLE s /\ ~(s = {})
      ==> INTERS s IN prob_events p`,
   ("@binding:Probability/measure.ml:694:4:PROB_COUNTABLE_INTERS_IN_EVENTS:0", {miz|!(p:(A)prob_space) s. (s SUBSET prob_events p /\ COUNTABLE s /\ ~(s = {})
==> INTERS s IN prob_events p)
proof
  let p be (A)prob_space;
  let s be (A->bool)->bool;
  assume s SUBSET prob_events p /\ COUNTABLE s /\ ~(s = {}) [hyp];
  INTERS s =
  prob_carrier p DIFF UNIONS (IMAGE (\a. prob_carrier p DIFF a) s) [first]
  proof
    ~(s = {}) /\ (forall a. a IN s ==> a SUBSET prob_carrier p) [sufficient] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PROB_EVENT_SUBSET; SUBSET]), hyp;
  qed by MATCH_MP_TAC INTERS_COMPL_UNIONS, sufficient;
  prob_carrier p DIFF UNIONS (IMAGE (\a. prob_carrier p DIFF a) s) IN
  prob_events p [second]
  proof
    forall x. x IN s ==> prob_carrier p DIFF x IN prob_events p [sufficient5]
    proof
      let x be A->bool;
      assume x IN s [hyp2];
      x IN prob_events p [sufficient6] by ASM_MESON_TAC [SUBSET], hyp, hyp2;
    qed by MATCH_MP_TAC PROB_COMPL_IN_EVENTS, sufficient6;
    IMAGE (\a. prob_carrier p DIFF a) s SUBSET prob_events p [sufficient4] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient5;
    IMAGE (\a. prob_carrier p DIFF a) s SUBSET prob_events p /\
    COUNTABLE (IMAGE (\a. prob_carrier p DIFF a) s) [sufficient3] by ASM_SIMP_TAC [COUNTABLE_IMAGE], hyp, sufficient4;
    UNIONS (IMAGE (\a. prob_carrier p DIFF a) s) IN prob_events p [sufficient2] by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient3;
  qed by MATCH_MP_TAC PROB_COMPL_IN_EVENTS, sufficient2;
qed by SUBGOAL_THEN
  `INTERS s:A->bool =
      prob_carrier p DIFF UNIONS (IMAGE (\a. prob_carrier p DIFF a) s)`
  SUBST1_TAC, hyp, first, second;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Conditional Probability                                                   *)
(* ------------------------------------------------------------------------- *)

let cond_prob = new_definition
  `cond_prob (p:(A)prob_space) a b = prob p (a INTER b) / prob p b`;;

let BAYES_THEOREM = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      ~(prob p a = &0) /\ ~(prob p b = &0)
      ==> cond_prob p a b * prob p b = cond_prob p b a * prob p a`,
   ("@binding:Probability/measure.ml:721:4:BAYES_THEOREM:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\
b IN prob_events p /\
~(prob p a = &0) /\
~(prob p b = &0)
==> cond_prob p a b * prob p b = cond_prob p b a * prob p a)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\
  b IN prob_events p /\
  ~(prob p a = &0) /\
  ~(prob p b = &0) [hyp];
  prob p (a INTER b) / prob p b * prob p b = prob p (a INTER b) [first] by MATCH_MP_TAC REAL_DIV_RMUL, hyp;
  prob p (a INTER b) = prob p (b INTER a) / prob p a * prob p a [second]
  proof
    prob p (b INTER a) / prob p a * prob p a = prob p (b INTER a) [first2] by MATCH_MP_TAC REAL_DIV_RMUL, hyp;
    prob p (a INTER b) = prob p (b INTER a) [second2] by REWRITE_TAC [INTER_COMM];
  qed by SUBGOAL_THEN
    `prob p ((b:A->bool) INTER a) / prob p a * prob p a =
        prob p (b INTER a)`
    SUBST1_TAC, hyp, first2, second2;
  prob p (a INTER b) / prob p b * prob p b =
  prob p (b INTER a) / prob p a * prob p a [sufficient] by SUBGOAL_THEN
    `prob p ((a:A->bool) INTER b) / prob p b * prob p b =
        prob p (a INTER b)`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [cond_prob], sufficient;
|miz}));;

let COND_PROB_BOUNDS = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b
      ==> &0 <= cond_prob p a b /\ cond_prob p a b <= &1`,
   ("@binding:Probability/measure.ml:738:4:COND_PROB_BOUNDS:0", {miz|!p (a :A->bool) b.
    (a :A->bool) IN prob_events p /\
    b IN prob_events p /\
    real_lt (real_of_num 0) (prob p b)
    ==> real_le (real_of_num 0) (cond_prob p (a :A->bool) b) /\
        real_le (cond_prob p (a :A->bool) b) (real_of_num 1) [1]
proof
  !(p :(A)prob_space) a b.
      real_lt (real_of_num 0) (prob (p :(A)prob_space) b)
      ==> b IN prob_events (p :(A)prob_space)
      ==> a IN prob_events (p :(A)prob_space)
      ==> real_le (real_of_num 0) (cond_prob (p :(A)prob_space) a b) [2]
  proof
    let p be (A)prob_space;
    let a b be A->bool;
    assume real_lt (real_of_num 0) (prob p b) [3];
    assume b IN prob_events p [4];
    assume a IN prob_events p [5];
    real_le (real_of_num 0) (prob p (a INTER b)) /\
    real_le (real_of_num 0) (prob p b) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [PROB_POSITIVE; PROB_INTER_IN_EVENTS; REAL_LT_IMP_LE]),5,4,3;
    real_le (real_of_num 0) (real_div (prob p (a INTER b)) (prob p b)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [cond_prob]),5,4,3,7;
  !(p :(A)prob_space) a b.
      real_lt (real_of_num 0) (prob (p :(A)prob_space) b)
      ==> b IN prob_events (p :(A)prob_space)
      ==> a IN prob_events (p :(A)prob_space)
      ==> real_le (cond_prob (p :(A)prob_space) a b) (real_of_num 1) [8]
  proof
    let p be (A)prob_space;
    let a b be A->bool;
    assume real_lt (real_of_num 0) (prob p b) [9];
    assume b IN prob_events p [10];
    assume a IN prob_events p [11];
    a INTER b SUBSET b [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (SET_TAC []),11,10,9;
    a INTER b IN prob_events p /\ b IN prob_events p /\ a INTER b SUBSET b [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]),11,10,9,12;
    real_le (prob p (a INTER b)) (prob p b) [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PROB_MONO),11,10,9,13;
    real_le (prob p (a INTER b)) (real_mul (real_of_num 1) (prob p b)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID]),11,10,9,14;
    real_le (real_div (prob p (a INTER b)) (prob p b)) (real_of_num 1) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ]),11,10,9,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [cond_prob]),11,10,9,16;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
|miz}));;

let PROB_TOTAL_TWO = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      a UNION b = prob_carrier p /\ DISJOINT a b
      ==> !c. c IN prob_events p
              ==> prob p c = prob p (c INTER a) + prob p (c INTER b)`,
   ("@binding:Probability/measure.ml:750:4:PROB_TOTAL_TWO:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\
b IN prob_events p /\
a UNION b = prob_carrier p /\
DISJOINT a b
==> (forall c.
         c IN prob_events p
         ==> prob p c = prob p (c INTER a) + prob p (c INTER b)))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\
  b IN prob_events p /\
  a UNION b = prob_carrier p /\
  DISJOINT a b [hyp];
  a IN prob_events p [part] by MESON_TAC, hyp;
  b IN prob_events p [part2] by MESON_TAC, hyp;
  a UNION b = prob_carrier p [part3] by MESON_TAC, hyp;
  DISJOINT a b [part4] by MESON_TAC, hyp;
  let c be A->bool;
  assume c IN prob_events p [hyp2];
  c = c INTER a UNION c INTER b [first]
  proof
    c SUBSET prob_carrier p [first2] by MATCH_MP_TAC PROB_EVENT_SUBSET, hyp2;
    c SUBSET prob_carrier p ==> c = c INTER a UNION c INTER b [second] by ASM SET_TAC [], part, part2, part3, part4, hyp2;
  qed by SUBGOAL_THEN `c SUBSET prob_carrier (p:A prob_space)` MP_TAC, part, part2, part3, part4, hyp2, first2, second;
  c = c INTER a UNION c INTER b
  ==> prob p c = prob p (c INTER a) + prob p (c INTER b) [second2]
  proof
    a INTER b = {} ==> DISJOINT (c INTER a) (c INTER b) [sufficient4] by SET_TAC [], part, part2, part3, hyp2;
    DISJOINT (c INTER a) (c INTER b) [sufficient3] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [DISJOINT])), part, part2, part3, part4, hyp2, sufficient4;
    c INTER a IN prob_events p /\
    c INTER b IN prob_events p /\
    DISJOINT (c INTER a) (c INTER b) [sufficient2] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], part, part2, part3, part4, hyp2, sufficient3;
    prob p (c INTER a UNION c INTER b) =
    prob p (c INTER a) + prob p (c INTER b) [sufficient] by MATCH_MP_TAC PROB_ADDITIVE, sufficient2;
  qed by DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]), part, part2, part3, part4, hyp2, sufficient;
qed by SUBGOAL_THEN `c:A->bool = (c INTER a) UNION (c INTER b)` MP_TAC, part, part2, part3, part4, hyp2, first, second2;
|miz}));;

(* Probability-zero closure under union *)
let PROB_ZERO_UNION = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      prob p a = &0 /\ prob p b = &0
      ==> prob p (a UNION b) = &0`,
   ("@binding:Probability/measure.ml:769:4:PROB_ZERO_UNION:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\
b IN prob_events p /\
prob p a = &0 /\
prob p b = &0
==> prob p (a UNION b) = &0)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\
  b IN prob_events p /\
  prob p a = &0 /\
  prob p b = &0 [hyp];
  prob p (a UNION b) <= &0 /\ &0 <= prob p (a UNION b) [sufficient]
  proof
    thus prob p (a UNION b) <= &0
    proof
      (a IN prob_events p /\ b IN prob_events p
       ==> prob p (a UNION b) <= prob p a + prob p b)
      ==> prob p (a UNION b) <= &0 [sufficient3] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `a:A->bool`;
         `b:A->bool`] PROB_SUBADDITIVE), hyp, sufficient3;
    thus &0 <= prob p (a UNION b)
    proof
      a UNION b IN prob_events p [sufficient2] by ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], hyp;
    qed by MATCH_MP_TAC PROB_POSITIVE, sufficient2;
  end;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient;
|miz}));;

(* Probability-one closure under intersection *)
let PROB_ONE_INTER = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      prob p a = &1 /\ prob p b = &1
      ==> prob p (a INTER b) = &1`,
   ("@binding:Probability/measure.ml:783:4:PROB_ONE_INTER:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\
b IN prob_events p /\
prob p a = &1 /\
prob p b = &1
==> prob p (a INTER b) = &1)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\
  b IN prob_events p /\
  prob p a = &1 /\
  prob p b = &1 [hyp];
  prob p (a INTER b) <= &1 /\ &1 <= prob p (a INTER b) [sufficient]
  proof
    thus prob p (a INTER b) <= &1
    proof
      a INTER b IN prob_events p [sufficient5] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], hyp;
    qed by MATCH_MP_TAC PROB_LE_1, sufficient5;
    thus &1 <= prob p (a INTER b)
    proof
      (a UNION b IN prob_events p ==> prob p (a UNION b) <= &1)
      ==> prob p (a UNION b) = &1 + &1 - prob p (a INTER b)
      ==> &1 <= prob p (a INTER b) [sufficient4] by (ASM_SIMP_TAC [PROB_UNION_IN_EVENTS] THEN REAL_ARITH_TAC), hyp;
      prob p (a UNION b) = &1 + &1 - prob p (a INTER b)
      ==> &1 <= prob p (a INTER b) [sufficient3] by MP_TAC
        (ISPECL [`p:A prob_space`; `a UNION b:A->bool`]
           PROB_LE_1), hyp, sufficient4;
      (a IN prob_events p /\ b IN prob_events p
       ==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b))
      ==> &1 <= prob p (a INTER b) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `a:A->bool`;
         `b:A->bool`] PROB_UNION), hyp, sufficient2;
  end;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient;
|miz}));;

(* P(A)=0 implies P(A INTER B) = 0 *)
let PROB_ZERO_INTER = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
      ==> prob p (a INTER b) = &0`,
   ("@binding:Probability/measure.ml:800:4:PROB_ZERO_INTER:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
==> prob p (a INTER b) = &0)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ prob p a = &0 [hyp];
  prob p (a INTER b) <= &0 /\ &0 <= prob p (a INTER b) [sufficient]
  proof
    thus prob p (a INTER b) <= &0
    proof
      (a INTER b IN prob_events p /\ a IN prob_events p /\ a INTER b SUBSET a
       ==> prob p (a INTER b) <= prob p a)
      ==> prob p (a INTER b) <= &0 [sufficient3] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; INTER_SUBSET], hyp;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `a INTER b:A->bool`;
         `a:A->bool`] PROB_MONO), hyp, sufficient3;
    thus &0 <= prob p (a INTER b)
    proof
      a INTER b IN prob_events p [sufficient2] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], hyp;
    qed by MATCH_MP_TAC PROB_POSITIVE, sufficient2;
  end;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient;
|miz}));;

(* P(A)=1 implies P(A UNION B) = 1 *)
let PROB_ONE_UNION = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
      ==> prob p (a UNION b) = &1`,
   ("@binding:Probability/measure.ml:813:4:PROB_ONE_UNION:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
==> prob p (a UNION b) = &1)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ prob p a = &1 [hyp];
  prob p (a UNION b) <= &1 /\ &1 <= prob p (a UNION b) [sufficient]
  proof
    thus prob p (a UNION b) <= &1
    proof
      a UNION b IN prob_events p [sufficient3] by ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], hyp;
    qed by MATCH_MP_TAC PROB_LE_1, sufficient3;
    thus &1 <= prob p (a UNION b)
    proof
      (a IN prob_events p /\ a UNION b IN prob_events p /\ a SUBSET a UNION b
       ==> prob p a <= prob p (a UNION b))
      ==> &1 <= prob p (a UNION b) [sufficient2] by ASM_SIMP_TAC [PROB_UNION_IN_EVENTS; SUBSET_UNION], hyp;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `a:A->bool`;
         `a UNION b:A->bool`] PROB_MONO), hyp, sufficient2;
  end;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient;
|miz}));;

(* Bonferroni inequality: P(A INTER B) >= P(A) + P(B) - 1 *)
let PROB_INTER_LOWER_BOUND = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p a + prob p b - &1 <= prob p (a INTER b)`,
   ("@binding:Probability/measure.ml:825:4:PROB_INTER_LOWER_BOUND:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p
==> prob p a + prob p b - &1 <= prob p (a INTER b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  (a UNION b IN prob_events p ==> prob p (a UNION b) <= &1)
  ==> (a IN prob_events p /\ b IN prob_events p
       ==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b))
  ==> prob p a + prob p b - &1 <= prob p (a INTER b) [sufficient2] by (ASM_SIMP_TAC [PROB_UNION_IN_EVENTS] THEN REAL_ARITH_TAC), hyp;
  (a IN prob_events p /\ b IN prob_events p
   ==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b))
  ==> prob p a + prob p b - &1 <= prob p (a INTER b) [sufficient] by MP_TAC
    (ISPECL [`p:A prob_space`; `a UNION b:A->bool`]
       PROB_LE_1), hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `a:A->bool`;
     `b:A->bool`] PROB_UNION), hyp, sufficient;
|miz}));;

(* Symmetric difference: P(A Delta B) = P(A) + P(B) - 2*P(A INTER B) *)
let PROB_SYMMETRIC_DIFFERENCE = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p ((a DIFF b) UNION (b DIFF a)) =
          prob p a + prob p b - &2 * prob p (a INTER b)`,
   ("@binding:Probability/measure.ml:837:4:PROB_SYMMETRIC_DIFFERENCE:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p
==> prob p (a DIFF b UNION b DIFF a) =
    prob p a + prob p b - &2 * prob p (a INTER b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p [hyp];
  DISJOINT (a DIFF b) (b DIFF a) [fact] by SET_TAC [], hyp;
  prob p (a DIFF b UNION b DIFF a) =
  prob p (a DIFF b) + prob p (b DIFF a)
  ==> prob p (a DIFF b) + prob p (b DIFF a) =
      prob p a + prob p b - &2 * prob p (a INTER b) [sufficient2]
  proof
    assume prob p (a DIFF b UNION b DIFF a) =
    prob p (a DIFF b) + prob p (b DIFF a) [hyp2];
    prob p (a DIFF b) = prob p a - prob p (a INTER b)
    ==> prob p (a DIFF b) + prob p (b DIFF a) =
        prob p a + prob p b - &2 * prob p (a INTER b) [sufficient4]
    proof
      assume prob p (a DIFF b) = prob p a - prob p (a INTER b) [hyp3];
      b INTER a = a INTER b [first] by SET_TAC [], hyp, fact, hyp2, hyp3;
      prob p (b DIFF a) = prob p b - prob p (a INTER b)
      ==> prob p a - prob p (a INTER b) + prob p (b DIFF a) =
          prob p a + prob p b - &2 * prob p (a INTER b) [second]
      proof
        assume prob p (b DIFF a) = prob p b - prob p (a INTER b) [hyp4];
      qed by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp, fact, hyp2, hyp3, hyp4;
      prob p (b DIFF a) = prob p b - prob p (b INTER a)
      ==> prob p a - prob p (a INTER b) + prob p (b DIFF a) =
          prob p a + prob p b - &2 * prob p (a INTER b) [sufficient6] by SUBGOAL_THEN `b INTER a = a INTER b:A->bool` SUBST1_TAC, hyp, fact, hyp2, hyp3, first, second;
      (b IN prob_events p /\ a IN prob_events p
       ==> prob p (b DIFF a) = prob p b - prob p (b INTER a))
      ==> prob p (a DIFF b) + prob p (b DIFF a) =
          prob p a + prob p b - &2 * prob p (a INTER b) [sufficient5] by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp3, sufficient6;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `b:A->bool`;
         `a:A->bool`] PROB_DIFF), hyp, fact, hyp2, hyp3, sufficient5;
    (a IN prob_events p /\ b IN prob_events p
     ==> prob p (a DIFF b) = prob p a - prob p (a INTER b))
    ==> prob p (a DIFF b) + prob p (b DIFF a) =
        prob p a + prob p b - &2 * prob p (a INTER b) [sufficient3] by ASM_REWRITE_TAC [], hyp, fact, hyp2, sufficient4;
  qed by MP_TAC
    (ISPECL
       [`p:A prob_space`;
       `a:A->bool`;
       `b:A->bool`] PROB_DIFF), hyp, fact, hyp2, sufficient3;
  (a DIFF b IN prob_events p /\
   b DIFF a IN prob_events p /\
   DISJOINT (a DIFF b) (b DIFF a)
   ==> prob p (a DIFF b UNION b DIFF a) =
       prob p (a DIFF b) + prob p (b DIFF a))
  ==> prob p (a DIFF b UNION b DIFF a) =
      prob p a + prob p b - &2 * prob p (a INTER b) [sufficient] by ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS], hyp, fact, sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `a DIFF b:A->bool`;
     `b DIFF a:A->bool`] PROB_ADDITIVE), hyp, fact, sufficient;
|miz}));;


(* ========================================================================= *)
(* Signed measures and positive/negative sets                                *)
(* ========================================================================= *)

(* A signed measure is a countably additive real-valued set function with    *)
(* mu({}) = 0. Unlike a probability measure, it can take negative values.    *)

let signed_measure = new_definition
  `signed_measure (p:A prob_space) (mu:(A->bool)->real) <=>
   mu {} = &0 /\
   (!A. (!n. A n IN prob_events p) /\
        (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
        ==> ((\n. mu(A n)) real_sums mu(UNIONS {A n | n IN (:num)})) (from 0))`;;

(* A positive set for mu: every measurable subset has nonneg mu-measure *)
let positive_set = new_definition
  `positive_set (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) <=>
   A IN prob_events p /\
   (!B. B IN prob_events p /\ B SUBSET A ==> &0 <= mu B)`;;

(* A negative set for mu: every measurable subset has nonpos mu-measure *)
let negative_set = new_definition
  `negative_set (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) <=>
   A IN prob_events p /\
   (!B. B IN prob_events p /\ B SUBSET A ==> mu B <= &0)`;;

let SIGNED_MEASURE_EMPTY = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu ==> mu {} = &0`,
  ("@binding:Probability/measure.ml:883:4:SIGNED_MEASURE_EMPTY:0", {miz|!(p:(A)prob_space) mu. (signed_measure p mu ==> mu {} = &0) by SIMP_TAC [signed_measure];
|miz}));;

(* Finite additivity for signed measures - follows PROB_ADDITIVE pattern *)
let SIGNED_MEASURE_FINITELY_ADDITIVE = Miz3_inline.prove
 (`!p:A prob_space mu a b.
     signed_measure p mu /\
     a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b
     ==> mu(a UNION b) = mu a + mu b`,
  ("@binding:Probability/measure.ml:888:4:SIGNED_MEASURE_FINITELY_ADDITIVE:0", {miz|!(p:(A)prob_space) mu a b. (signed_measure p mu /\
a IN prob_events p /\
b IN prob_events p /\
DISJOINT a b
==> mu (a UNION b) = mu a + mu b)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  let a b be A->bool;
  assume signed_measure p mu /\
  a IN prob_events p /\
  b IN prob_events p /\
  DISJOINT a b [hyp];
  signed_measure p mu [part] by MESON_TAC, hyp;
  a IN prob_events p [part2] by MESON_TAC, hyp;
  b IN prob_events p [part3] by MESON_TAC, hyp;
  DISJOINT a b [part4] by MESON_TAC, hyp;
  ((((==>) :bool->bool->bool)
    ((((/\) :bool->bool->bool)
      ((((=) :real->real->bool) ((mu :(A->bool)->real) (EMPTY :A->bool)))
       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
     (((!) :((num->A->bool)->bool)->bool)
      (\(A :num->A->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((IN) :(A->bool)->((A->bool)->bool)->bool)
               ((A :num->A->bool) (n :num)))
              ((prob_events :(A)prob_space->(A->bool)->bool)
               (p :(A)prob_space))))))
          (((!) :(num->bool)->bool)
           (\(i :num).
            (((!) :(num->bool)->bool)
             (\(j :num).
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (i :num)) (j :num))))
               (((DISJOINT :(A->bool)->(A->bool)->bool)
                 ((A :num->A->bool) (i :num)))
                ((A :num->A->bool) (j :num))))))))))
        (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(n :num).
            ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
          ((mu :(A->bool)->real)
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))))
   ((((=) :real->real->bool)
     ((mu :(A->bool)->real)
      ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
       (b :A->bool))))
    (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
     ((mu :(A->bool)->real) (b :A->bool))))) [sufficient]
  proof
    assume ((((/\) :bool->bool->bool)
      ((((=) :real->real->bool) ((mu :(A->bool)->real) (EMPTY :A->bool)))
       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
     (((!) :((num->A->bool)->bool)->bool)
      (\(A :num->A->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((IN) :(A->bool)->((A->bool)->bool)->bool)
               ((A :num->A->bool) (n :num)))
              ((prob_events :(A)prob_space->(A->bool)->bool)
               (p :(A)prob_space))))))
          (((!) :(num->bool)->bool)
           (\(i :num).
            (((!) :(num->bool)->bool)
             (\(j :num).
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (i :num)) (j :num))))
               (((DISJOINT :(A->bool)->(A->bool)->bool)
                 ((A :num->A->bool) (i :num)))
                ((A :num->A->bool) (j :num))))))))))
        (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(n :num).
            ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
          ((mu :(A->bool)->real)
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))) [hyp2];
    mu {} = &0 [part5] by MESON_TAC, hyp2;
    (((!) :((num->A->bool)->bool)->bool)
     (\(A :num->A->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((A :num->A->bool) (n :num)))
             ((prob_events :(A)prob_space->(A->bool)->bool)
              (p :(A)prob_space))))))
         (((!) :(num->bool)->bool)
          (\(i :num).
           (((!) :(num->bool)->bool)
            (\(j :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (i :num)) (j :num))))
              (((DISJOINT :(A->bool)->(A->bool)->bool)
                ((A :num->A->bool) (i :num))) ((A :num->A->bool) (j :num))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num). ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
         ((mu :(A->bool)->real)
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))) [part6] by MESON_TAC, hyp2;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
            ((\(n :num).
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool)))) (n :num)))
           ((prob_events :(A)prob_space->(A->bool)->bool)
            (p :(A)prob_space))))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((!) :(num->bool)->bool)
          (\(j :num).
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (i :num)) (j :num))))
            (((DISJOINT :(A->bool)->(A->bool)->bool)
              ((\(n :num).
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))) (i :num)))
             ((\(n :num).
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (b :A->bool)) (EMPTY :A->bool)))) (j :num))))))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         ((mu :(A->bool)->real)
          ((\(n :num).
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (b :A->bool)) (EMPTY :A->bool)))) (n :num)))))
       ((mu :(A->bool)->real)
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((\(n :num).
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))) (n :num))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [fact] by SPEC
      (parse_term
         "(\\n. if n = 0 then a\n          else if n = 1 then b\n          else ({}:A->bool)):num->A->bool"), part6;
    (forall n.
         (if n = 0 then a else if n = 1 then b else {}) IN prob_events p) /\
    (forall i j.
         ~(i = j)
         ==> DISJOINT (if i = 0 then a else if i = 1 then b else {})
             (if j = 0 then a else if j = 1 then b else {})) [first]
    proof
      thus forall n.
          (if n = 0 then a else if n = 1 then b else {}) IN prob_events p
      proof
        let n be num;
        cases;
        suppose n = 0 [case_hyp17];
        qed by ASM_REWRITE_TAC [], part2, case_hyp17;
        suppose ~(n = 0) [case_hyp18];
          (if n = 1 then b else {}) IN prob_events p [reduced]
          proof
            cases;
            suppose n = 1 [case_hyp19];
            qed by ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], part2, part3, part4, part5, case_hyp18, case_hyp19;
            suppose ~(n = 1) [case_hyp20];
            qed by ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], part2, part3, part4, part5, case_hyp18, case_hyp20;
          end;
        qed by REWRITE_TAC, case_hyp18, reduced;
      end;
      thus forall i j.
          ~(i = j)
          ==> DISJOINT (if i = 0 then a else if i = 1 then b else {})
              (if j = 0 then a else if j = 1 then b else {})
      proof
        let i j be num;
        assume ~(i = j) [hyp3];
        cases;
        suppose i = 0 [case_hyp];
          cases;
          suppose j = 0 [case_hyp2];
          qed by ASM_MESON_TAC [], part2, part3, part4, part5, hyp3, case_hyp, case_hyp2;
          suppose ~(j = 0) [case_hyp3];
            cases;
            suppose j = 1 [case_hyp4];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp, case_hyp3, case_hyp4;
            suppose ~(j = 1) [case_hyp5];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp, case_hyp3, case_hyp5;
          end;
        end;
        suppose ~(i = 0) [case_hyp6];
          cases;
          suppose j = 0 [case_hyp7];
            cases;
            suppose i = 1 [case_hyp8];
              DISJOINT b a [sufficient4] by (ONCE_REWRITE_TAC [DISJOINT_SYM] THEN ASM_REWRITE_TAC []), part2, part3, part4, part5, hyp3, case_hyp6, case_hyp7, case_hyp8;
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp7, case_hyp8, sufficient4;
            suppose ~(i = 1) [case_hyp9];
            qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp7, case_hyp9;
          end;
          suppose ~(j = 0) [case_hyp10];
            cases;
            suppose i = 1 [case_hyp11];
              cases;
              suppose j = 1 [case_hyp12];
              qed by ASM_MESON_TAC [], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp10, case_hyp11, case_hyp12;
              suppose ~(j = 1) [case_hyp13];
              qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp10, case_hyp11, case_hyp13;
            end;
            suppose ~(i = 1) [case_hyp14];
              cases;
              suppose j = 1 [case_hyp15];
              qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp10, case_hyp14, case_hyp15;
              suppose ~(j = 1) [case_hyp16];
              qed by ASM_REWRITE_TAC [DISJOINT_EMPTY], part2, part3, part4, part5, hyp3, case_hyp6, case_hyp10, case_hyp14, case_hyp16;
            end;
          end;
        end;
      end;
    end;
    ((((==>) :bool->bool->bool)
      (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          ((mu :(A->bool)->real)
           ((((COND :bool->(A->bool)->(A->bool)->A->bool)
              ((((=) :num->num->bool) (n :num))
               ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (b :A->bool)) (EMPTY :A->bool))))))
        ((mu :(A->bool)->real)
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                ((((IN) :num->(num->bool)->bool) (n :num))
                 (UNIV :num->bool)))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (b :A->bool)) (EMPTY :A->bool)))))))))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
     ((((=) :real->real->bool)
       ((mu :(A->bool)->real)
        ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
         (b :A->bool))))
      (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
       ((mu :(A->bool)->real) (b :A->bool))))) [second]
    proof
      UNIONS {if n = 0 then a else if n = 1 then b else {} | n IN (:num)} =
      a UNION b [first2]
      proof
        forall x.
            (exists n. x IN (if n = 0 then a else if n = 1 then b else {})) <=>
            x IN a \/ x IN b [sufficient5]
        proof
          let x be A;
          (exists n. x IN (if n = 0 then a else if n = 1 then b else {}))
          ==> x IN a \/ x IN b [forward]
          proof
            now [sufficient6]
              let n be num;
              thus x IN (if n = 0 then a else if n = 1 then b else {})
              ==> x IN a \/ x IN b
              proof
                cases;
                suppose n = 0 [case_hyp21];
                  x IN a ==> x IN a \/ x IN b [reduced2] by MESON_TAC [], part2, part3, part4, part5, case_hyp21;
                qed by REWRITE_TAC, case_hyp21, reduced2;
                suppose ~(n = 0) [case_hyp22];
                  x IN (if n = 1 then b else {}) ==> x IN a \/ x IN b [reduced3]
                  proof
                    cases;
                    suppose n = 1 [case_hyp23];
                      x IN b ==> x IN a \/ x IN b [reduced4] by MESON_TAC [], part2, part3, part4, part5, case_hyp22, case_hyp23;
                    qed by REWRITE_TAC, case_hyp23, reduced4;
                    suppose ~(n = 1) [case_hyp24];
                    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [NOT_IN_EMPTY]), part2, part3, part4, part5, case_hyp22, case_hyp24;
                  end;
                qed by REWRITE_TAC, case_hyp22, reduced3;
              end;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC), part2, part3, part4, part5, sufficient6;
          x IN a \/ x IN b
          ==> (exists n. x IN (if n = 0 then a else if n = 1 then b else {})) [backward]
          proof
            now [first3]
              assume x IN a [hyp4];
              thus exists n. x IN (if n = 0 then a else if n = 1 then b else {})
              proof
                take 0;
              qed by ASM_REWRITE_TAC [], hyp4;
            end;
            now [second2]
              assume x IN b [hyp5];
              thus exists n. x IN (if n = 0 then a else if n = 1 then b else {})
              proof
                take 1;
              qed by ASM_REWRITE_TAC [ARITH_EQ], hyp5;
            end;
          qed by STRIP_TAC, part2, part3, part4, part5, first3, second2;
        qed by EQ_TAC, forward, backward;
      qed by REWRITE_TAC
        [UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM; IN_UNION; NOT_IN_EMPTY], sufficient5;
      ((((==>) :bool->bool->bool)
        (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(n :num).
            ((mu :(A->bool)->real)
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (b :A->bool)) (EMPTY :A->bool))))))
          ((mu :(A->bool)->real)
           ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
            (b :A->bool))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
       ((((=) :real->real->bool)
         ((mu :(A->bool)->real)
          ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
           (b :A->bool))))
        (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
         ((mu :(A->bool)->real) (b :A->bool))))) [second3]
      proof
        assume (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(n :num).
            ((mu :(A->bool)->real)
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (b :A->bool)) (EMPTY :A->bool))))))
          ((mu :(A->bool)->real)
           ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
            (b :A->bool))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [hyp6];
        exists N.
            forall n.
                N <= n
                ==> sum (0..n)
                    (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                    mu a + mu b [sufficient10]
        proof
          take 1;
          now [sufficient11]
            let N be num;
            thus 1 <= N
            ==> sum (0..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b
            proof
              assume 1 <= N [hyp7];
              0 <= N [first4] by ASM_ARITH_TAC;
              sum (0..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
              (\n. mu (if n = 0 then a else if n = 1 then b else {})) 0 +
              sum (0 + 1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {}))
              ==> sum (0..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                  mu a + mu b [second4]
              proof
                sum (2..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) = &0 [first5]
                proof
                  forall i.
                      2 <= i /\ i <= N
                      ==> (\n. mu (if n = 0 then a else if n = 1 then b else {})) i = &0 [sufficient20]
                  proof
                    let i be num;
                    assume 2 <= i /\ i <= N [hyp8];
                    2 <= i [part7] by MESON_TAC, hyp8;
                    i <= N [part8] by MESON_TAC, hyp8;
                    ~(i = 0) /\ ~(i = 1) [first6] by ASM_ARITH_TAC, part2, part3, part4, part5, hyp6, hyp7, part7, part8;
                  qed by SUBGOAL_THEN (parse_term "~(i = 0) /\\ ~(i = 1)")
                    (fun th -> REWRITE_TAC [th]), part2, part3, part4, part5, hyp6, hyp7, part7, part8, first6, part5;
                qed by MATCH_MP_TAC SUM_EQ_0_NUMSEG, sufficient20;
                mu a + mu b + &0 = mu a + mu b [second5] by REAL_ARITH_TAC, part2, part3, part4, part5, hyp6, hyp7;
                mu a +
                mu b +
                sum (2..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b [sufficient19] by SUBGOAL_THEN
                  (parse_term
                     "sum (2..N) (\\n. (mu:(A->bool)->real)\n    (if n = 0 then a else if n = 1 then b else ({}:A->bool))) = &0")
                  SUBST1_TAC, part2, part3, part4, part5, hyp6, hyp7, first5, second5;
                mu a +
                mu (if 1 = 0 then a else b) +
                sum (1 + 1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b [sufficient18] by CONV_TAC NUM_REDUCE_CONV, part2, part3, part4, part5, hyp6, hyp7, sufficient19;
                sum (1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu (if 1 = 0 then a else b) +
                sum (1 + 1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {}))
                ==> mu a +
                    sum (1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                    mu a + mu b [sufficient17] by DISCH_THEN SUBST1_TAC, part2, part3, part4, part5, hyp6, hyp7, sufficient18;
                (1 <= N
                 ==> sum (1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                     (\n. mu (if n = 0 then a else if n = 1 then b else {})) 1 +
                     sum (1 + 1..N)
                     (\n. mu (if n = 0 then a else if n = 1 then b else {})))
                ==> mu a +
                    sum (1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                    mu a + mu b [sufficient16] by ASM_REWRITE_TAC [], part2, part3, part4, part5, hyp6, hyp7, sufficient17;
                mu a +
                sum (1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b [sufficient15] by MP_TAC
                  (SPECL
                     [parse_term
                        "\\n. (mu:(A->bool)->real) (if n = 0 then a\n                  else if n = 1 then b else ({}:A->bool))";
                     parse_term "1";
                     parse_term "N:num"] SUM_CLAUSES_LEFT), part2, part3, part4, part5, hyp6, hyp7, sufficient16;
                mu (if 0 = 0 then a else if 0 = 1 then b else {}) +
                sum (0 + 1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b [sufficient14] by CONV_TAC NUM_REDUCE_CONV, part2, part3, part4, part5, hyp6, hyp7, sufficient15;
                (\n. mu (if n = 0 then a else if n = 1 then b else {})) 0 +
                sum (0 + 1..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                mu a + mu b [sufficient13] by TRY BETA_TAC, part2, part3, part4, part5, hyp6, hyp7, sufficient14;
              qed by DISCH_THEN SUBST1_TAC, part2, part3, part4, part5, hyp6, hyp7, sufficient13;
              (0 <= N
               ==> sum (0..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                   (\n. mu (if n = 0 then a else if n = 1 then b else {})) 0 +
                   sum (0 + 1..N)
                   (\n. mu (if n = 0 then a else if n = 1 then b else {})))
              ==> sum (0..N) (\n. mu (if n = 0 then a else if n = 1 then b else {})) =
                  mu a + mu b [sufficient12] by ANTS_TAC, part2, part3, part4, part5, hyp6, hyp7, first4, second4;
            qed by MP_TAC
              (SPECL
                 [parse_term
                    "\\n. (mu:(A->bool)->real) (if n = 0 then a\n                  else if n = 1 then b else ({}:A->bool))";
                 parse_term "0";
                 parse_term "N:num"] SUM_CLAUSES_LEFT), part2, part3, part4, part5, hyp6, hyp7, sufficient12;
          end;
        qed by X_GEN_TAC (parse_term "N:num"), part2, part3, part4, part5, hyp6, sufficient11;
        eventually
        (\x.
             (\n.
                  sum (0..n)
                  (\n. mu (if n = 0 then a else if n = 1 then b else {})))
             x =
             mu a + mu b)
        sequentially [sufficient9] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient10;
        ((\n.
              sum (0..n)
              (\n. mu (if n = 0 then a else if n = 1 then b else {}))) --->
         mu a + mu b)
        sequentially [sufficient8] by MATCH_MP_TAC REALLIM_EVENTUALLY, sufficient9;
        (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(n :num).
            ((mu :(A->bool)->real)
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                (b :A->bool)) (EMPTY :A->bool))))))
          (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
           ((mu :(A->bool)->real) (b :A->bool))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient7] by REWRITE_TAC [real_sums; FROM_0; INTER_UNIV], sufficient8;
      qed by SUBGOAL_THEN
        (parse_term
           "((\\n. (mu:(A->bool)->real) (if n = 0 then a\n                   else if n = 1 then b\n                   else ({}:A->bool))) real_sums\n     (mu a + mu b)) (from 0)")
        (fun h2 ->
           FIRST_X_ASSUM
             (fun h1 -> ACCEPT_TAC (MATCH_MP REAL_SERIES_UNIQUE (CONJ h1 h2)))), part2, part3, part4, part5, hyp6, sufficient7;
    qed by SUBGOAL_THEN
      (parse_term
         "UNIONS {(if n = 0 then a\n              else if n = 1 then b\n              else ({}:A->bool)) | n IN (:num)} = a UNION b")
      (fun th -> REWRITE_TAC [th]), part2, part3, part4, part5, first2, second3;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool))))
             ((prob_events :(A)prob_space->(A->bool)->bool)
              (p :(A)prob_space))))))
         (((!) :(num->bool)->bool)
          (\(i :num).
           (((!) :(num->bool)->bool)
            (\(j :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (i :num)) (j :num))))
              (((DISJOINT :(A->bool)->(A->bool)->bool)
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (i :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (i :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool))))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (j :num))
                   ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (j :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  (b :A->bool)) (EMPTY :A->bool)))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num).
           ((mu :(A->bool)->real)
            ((((COND :bool->(A->bool)->(A->bool)->A->bool)
               ((((=) :num->num->bool) (n :num))
                ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
             ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                ((((=) :num->num->bool) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (b :A->bool)) (EMPTY :A->bool))))))
         ((mu :(A->bool)->real)
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool)))
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
     ((((=) :real->real->bool)
       ((mu :(A->bool)->real)
        ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
         (b :A->bool))))
      (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
       ((mu :(A->bool)->real) (b :A->bool))))) [sufficient3] by ANTS_TAC, part2, part3, part4, part5, first, second;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((\(n :num).
                ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                   ((((=) :num->num->bool) (n :num))
                    ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   (b :A->bool)) (EMPTY :A->bool)))) (n :num)))
             ((prob_events :(A)prob_space->(A->bool)->bool)
              (p :(A)prob_space))))))
         (((!) :(num->bool)->bool)
          (\(i :num).
           (((!) :(num->bool)->bool)
            (\(j :num).
             ((((==>) :bool->bool->bool)
               (((~) :bool->bool)
                ((((=) :num->num->bool) (i :num)) (j :num))))
              (((DISJOINT :(A->bool)->(A->bool)->bool)
                ((\(n :num).
                  ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                     ((((=) :num->num->bool) (n :num))
                      ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                   ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                      ((((=) :num->num->bool) (n :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (b :A->bool)) (EMPTY :A->bool)))) (i :num)))
               ((\(n :num).
                 ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                    ((((=) :num->num->bool) (n :num))
                     ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                  ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                     ((((=) :num->num->bool) (n :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    (b :A->bool)) (EMPTY :A->bool)))) (j :num))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num).
           ((mu :(A->bool)->real)
            ((\(n :num).
              ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                 ((((=) :num->num->bool) (n :num))
                  ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
               ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                  ((((=) :num->num->bool) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 (b :A->bool)) (EMPTY :A->bool)))) (n :num)))))
         ((mu :(A->bool)->real)
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool)))
                ((\(n :num).
                  ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                     ((((=) :num->num->bool) (n :num))
                      ((NUMERAL :num->num) (_0 :num)))) (a :A->bool))
                   ((((COND :bool->(A->bool)->(A->bool)->A->bool)
                      ((((=) :num->num->bool) (n :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     (b :A->bool)) (EMPTY :A->bool)))) (n :num))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
     ((((=) :real->real->bool)
       ((mu :(A->bool)->real)
        ((((UNION) :(A->bool)->(A->bool)->A->bool) (a :A->bool))
         (b :A->bool))))
      (((real_add :real->real->real) ((mu :(A->bool)->real) (a :A->bool)))
       ((mu :(A->bool)->real) (b :A->bool))))) [sufficient2] by TRY BETA_TAC, part2, part3, part4, part5, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure])), part, part2, part3, part4, sufficient;
|miz}));;

(* Difference formula for signed measures *)
let SIGNED_MEASURE_DIFF = Miz3_inline.prove
 (`!p:A prob_space mu a b.
     signed_measure p mu /\
     a IN prob_events p /\ b IN prob_events p /\ b SUBSET a
     ==> mu(a DIFF b) = mu a - mu b`,
  ("@binding:Probability/measure.ml:972:4:SIGNED_MEASURE_DIFF:0", {miz|!(p:(A)prob_space) mu a b. (signed_measure p mu /\
a IN prob_events p /\
b IN prob_events p /\
b SUBSET a
==> mu (a DIFF b) = mu a - mu b)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  let a b be A->bool;
  assume signed_measure p mu /\
  a IN prob_events p /\
  b IN prob_events p /\
  b SUBSET a [hyp];
  b UNION a DIFF b = a [first] by ASM SET_TAC [], hyp;
  (signed_measure p mu /\
   b IN prob_events p /\
   a DIFF b IN prob_events p /\
   DISJOINT b (a DIFF b)
   ==> mu a = mu b + mu (a DIFF b))
  ==> mu (a DIFF b) = mu a - mu b [second]
  proof
    signed_measure p mu /\
    b IN prob_events p /\
    a DIFF b IN prob_events p /\
    DISJOINT b (a DIFF b) [first2] by (ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp;
    mu a = mu b + mu (a DIFF b) ==> mu (a DIFF b) = mu a - mu b [second2] by REAL_ARITH_TAC, hyp;
  qed by ANTS_TAC, hyp, first2, second2;
  (signed_measure p mu /\
   b IN prob_events p /\
   a DIFF b IN prob_events p /\
   DISJOINT b (a DIFF b)
   ==> mu (b UNION a DIFF b) = mu b + mu (a DIFF b))
  ==> mu (a DIFF b) = mu a - mu b [sufficient] by SUBGOAL_THEN `b UNION (a DIFF b) = a:A->bool` SUBST1_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `mu:(A->bool)->real`;
     `b:A->bool`;
     `a DIFF b:A->bool`] SIGNED_MEASURE_FINITELY_ADDITIVE), hyp, sufficient;
|miz}));;

(* Every probability measure is a signed measure *)
let PROB_IS_SIGNED_MEASURE = Miz3_inline.prove
 (`!p:A prob_space. signed_measure p (prob p)`,
  ("@binding:Probability/measure.ml:988:4:PROB_IS_SIGNED_MEASURE:0", {miz|!(p:(A)prob_space). (signed_measure p (prob p))
proof
  let p be (A)prob_space;
  (((!) :((num->A->bool)->bool)->bool)
   (\(A :num->A->bool).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
            ((A :num->A->bool) (n :num)))
           ((prob_events :(A)prob_space->(A->bool)->bool)
            (p :(A)prob_space))))))
       (((!) :(num->bool)->bool)
        (\(i :num).
         (((!) :(num->bool)->bool)
          (\(j :num).
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool) (i :num)) (j :num))))
            (((DISJOINT :(A->bool)->(A->bool)->bool)
              ((A :num->A->bool) (i :num))) ((A :num->A->bool) (j :num))))))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((A :num->A->bool) (n :num)))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))) [sufficient]
  proof
    let A be num->A->bool;
    assume (forall n. A n IN prob_events p) /\
    (forall i j. ~(i = j) ==> DISJOINT (A i) (A j)) [hyp];
  qed by MATCH_MP_TAC
    (REWRITE_RULE []
       (ISPEC `p:A prob_space` PROB_COUNTABLY_ADDITIVE)), hyp;
qed by REWRITE_TAC [signed_measure; PROB_EMPTY], sufficient;
|miz}));;

let POSITIVE_SET_EMPTY = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu ==> positive_set p mu {}`,
  ("@binding:Probability/measure.ml:996:4:POSITIVE_SET_EMPTY:0", {miz|!(p:(A)prob_space) mu. (signed_measure p mu ==> positive_set p mu {})
proof
  forall (p :(A)prob_space) mu.
      signed_measure (p :(A)prob_space) mu
      ==> (forall B.
               B IN prob_events (p :(A)prob_space) /\ B SUBSET {}
               ==> &0 <= mu B) [sufficient]
  proof
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp];
    let B be A->bool;
    assume B IN prob_events p /\ B SUBSET {} [hyp2];
    B = {} [first] by ASM SET_TAC [], hyp, hyp2;
    &0 <= mu {} [second] by ASM_MESON_TAC [signed_measure; REAL_LE_REFL], hyp, hyp2;
  qed by SUBGOAL_THEN `B = {}:A->bool` SUBST1_TAC, hyp, hyp2, first, second;
qed by REWRITE_TAC [positive_set; PROB_EMPTY_IN_EVENTS], sufficient;
|miz}));;

let NEGATIVE_SET_EMPTY = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu ==> negative_set p mu {}`,
  ("@binding:Probability/measure.ml:1003:4:NEGATIVE_SET_EMPTY:0", {miz|!(p:(A)prob_space) mu. (signed_measure p mu ==> negative_set p mu {})
proof
  forall (p :(A)prob_space) mu.
      signed_measure (p :(A)prob_space) mu
      ==> (forall B.
               B IN prob_events (p :(A)prob_space) /\ B SUBSET {}
               ==> mu B <= &0) [sufficient]
  proof
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp];
    let B be A->bool;
    assume B IN prob_events p /\ B SUBSET {} [hyp2];
    B = {} [first] by ASM SET_TAC [], hyp, hyp2;
    mu {} <= &0 [second] by ASM_MESON_TAC [signed_measure; REAL_LE_REFL], hyp, hyp2;
  qed by SUBGOAL_THEN `B = {}:A->bool` SUBST1_TAC, hyp, hyp2, first, second;
qed by REWRITE_TAC [negative_set; PROB_EMPTY_IN_EVENTS], sufficient;
|miz}));;

let POSITIVE_SET_SUBSET = Miz3_inline.prove
 (`!p:A prob_space mu A B.
     positive_set p mu A /\ B IN prob_events p /\ B SUBSET A
     ==> positive_set p mu B`,
  ("@binding:Probability/measure.ml:1010:4:POSITIVE_SET_SUBSET:0", {miz|!(p :(A)prob_space) mu A B.
    positive_set (p :(A)prob_space) mu A /\
    B IN prob_events (p :(A)prob_space) /\
    B SUBSET A
    ==> positive_set (p :(A)prob_space) mu B [1]
proof
  !mu A (B :A->bool) p.
      (B :A->bool) SUBSET A
      ==> (B :A->bool) IN prob_events p
      ==> (!(B :A->bool).
               (B :A->bool) IN prob_events p /\ (B :A->bool) SUBSET A
               ==> real_le (real_of_num 0) (mu (B :A->bool)))
      ==> A IN prob_events p
      ==> (B :A->bool) IN prob_events p [2]
  proof
    let mu be (A->bool)->real;
    let A B be A->bool;
    let p be (A)prob_space;
    assume B SUBSET A [3];
    assume B IN prob_events p [4];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B) [5];
    assume A IN prob_events p [6];
  qed by ACCEPT_TAC,4;
  !B A (B' :A->bool) p mu.
      (B' :A->bool) SUBSET B
      ==> (B' :A->bool) IN prob_events p
      ==> B SUBSET A
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B))
      ==> A IN prob_events p
      ==> real_le (real_of_num 0) (mu (B' :A->bool)) [7]
  proof
    let B A B' be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume B' SUBSET B [8];
    assume B' IN prob_events p [9];
    assume B SUBSET A [10];
    assume B IN prob_events p [11];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B) [12];
    assume A IN prob_events p [13];
    B' SUBSET A [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),13,11,10,9,8;
    B' IN prob_events p /\ B' SUBSET A [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),13,11,10,9,8,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),13,12,11,10,9,8,15;
  !p mu (A :A->bool) B.
      ((A :A->bool) IN prob_events p /\
       (!B.
            B IN prob_events p /\ B SUBSET (A :A->bool)
            ==> real_le (real_of_num 0) (mu B))) /\
      B IN prob_events p /\
      B SUBSET (A :A->bool)
      ==> B IN prob_events p /\
          (!B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (real_of_num 0) (mu B')) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [positive_set]),16;
|miz}));;

let NEGATIVE_SET_SUBSET = Miz3_inline.prove
 (`!p:A prob_space mu A B.
     negative_set p mu A /\ B IN prob_events p /\ B SUBSET A
     ==> negative_set p mu B`,
  ("@binding:Probability/measure.ml:1017:4:NEGATIVE_SET_SUBSET:0", {miz|!(p :(A)prob_space) mu A B.
    negative_set (p :(A)prob_space) mu A /\
    B IN prob_events (p :(A)prob_space) /\
    B SUBSET A
    ==> negative_set (p :(A)prob_space) mu B [1]
proof
  !mu A (B :A->bool) p.
      (B :A->bool) SUBSET A
      ==> (B :A->bool) IN prob_events p
      ==> (!(B :A->bool).
               (B :A->bool) IN prob_events p /\ (B :A->bool) SUBSET A
               ==> real_le (mu (B :A->bool)) (real_of_num 0))
      ==> A IN prob_events p
      ==> (B :A->bool) IN prob_events p [2]
  proof
    let mu be (A->bool)->real;
    let A B be A->bool;
    let p be (A)prob_space;
    assume B SUBSET A [3];
    assume B IN prob_events p [4];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0) [5];
    assume A IN prob_events p [6];
  qed by ACCEPT_TAC,4;
  !B A (B' :A->bool) p mu.
      (B' :A->bool) SUBSET B
      ==> (B' :A->bool) IN prob_events p
      ==> B SUBSET A
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0))
      ==> A IN prob_events p
      ==> real_le (mu (B' :A->bool)) (real_of_num 0) [7]
  proof
    let B A B' be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume B' SUBSET B [8];
    assume B' IN prob_events p [9];
    assume B SUBSET A [10];
    assume B IN prob_events p [11];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0) [12];
    assume A IN prob_events p [13];
    B' SUBSET A [14]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),13,11,10,9,8;
    B' IN prob_events p /\ B' SUBSET A [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),13,11,10,9,8,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),13,12,11,10,9,8,15;
  !p mu (A :A->bool) B.
      ((A :A->bool) IN prob_events p /\
       (!B.
            B IN prob_events p /\ B SUBSET (A :A->bool)
            ==> real_le (mu B) (real_of_num 0))) /\
      B IN prob_events p /\
      B SUBSET (A :A->bool)
      ==> B IN prob_events p /\
          (!B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (mu B') (real_of_num 0)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negative_set]),16;
|miz}));;

(* Union of two positive sets is positive *)
let POSITIVE_SET_UNION = Miz3_inline.prove
 (`!p:A prob_space mu A B.
     signed_measure p mu /\ positive_set p mu A /\ positive_set p mu B
     ==> positive_set p mu (A UNION B)`,
  ("@binding:Probability/measure.ml:1025:4:POSITIVE_SET_UNION:0", {miz|!(p :(A)prob_space) mu A B.
    signed_measure (p :(A)prob_space) mu /\
    positive_set (p :(A)prob_space) mu A /\
    positive_set (p :(A)prob_space) mu B
    ==> positive_set (p :(A)prob_space) mu (A UNION B) [1]
proof
  !mu A B p.
      (!(B' :A->bool).
           (B' :A->bool) IN prob_events p /\ (B' :A->bool) SUBSET B
           ==> real_le (real_of_num 0) (mu (B' :A->bool)))
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B))
      ==> A IN prob_events p
      ==> signed_measure p mu
      ==> A UNION B IN prob_events p [2]
  proof
    let mu be (A->bool)->real;
    let A B be A->bool;
    let p be (A)prob_space;
    assume !B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (real_of_num 0) (mu B') [3];
    assume B IN prob_events p [4];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B) [5];
    assume A IN prob_events p [6];
    assume signed_measure p mu [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_UNION_IN_EVENTS]),7,6,5,4,3;
  !B A (B' :A->bool) p mu.
      (B' :A->bool) SUBSET A UNION B
      ==> (B' :A->bool) IN prob_events p
      ==> (!(B' :A->bool).
               (B' :A->bool) IN prob_events p /\ (B' :A->bool) SUBSET B
               ==> real_le (real_of_num 0) (mu (B' :A->bool)))
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B))
      ==> A IN prob_events p
      ==> signed_measure p mu
      ==> real_le (real_of_num 0) (mu (B' :A->bool)) [8]
  proof
    let B A B' be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume B' SUBSET A UNION B [9];
    assume B' IN prob_events p [10];
    assume !B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (real_of_num 0) (mu B') [11];
    assume B IN prob_events p [12];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (real_of_num 0) (mu B) [13];
    assume A IN prob_events p [14];
    assume signed_measure p mu [15];
    B' = B' INTER A UNION B' INTER (B DIFF A) [16]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),15,14,13,12,11,10,9;
    B' INTER A IN prob_events p [17]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]),15,14,13,12,11,10,9;
    B' INTER A IN prob_events p
    ==> real_le (real_of_num 0) (mu (B' INTER A UNION B' INTER (B DIFF A))) [18]
    proof
      assume B' INTER A IN prob_events p [19];
      B' INTER (B DIFF A) IN prob_events p [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_DIFF_IN_EVENTS]),15,14,13,12,11,10,9,19;
      B' INTER (B DIFF A) IN prob_events p
      ==> real_le (real_of_num 0)
          (mu (B' INTER A UNION B' INTER (B DIFF A))) [21]
      proof
        assume B' INTER (B DIFF A) IN prob_events p [22];
        DISJOINT (B' INTER A) (B' INTER (B DIFF A)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        B' INTER A SUBSET A [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        real_le (real_of_num 0) (mu (B' INTER A)) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "B' INTER A SUBSET A:A->bool")
  (fun th -> ASM_MESON_TAC [th])),15,14,13,12,11,10,9,19,22,24;
        B' INTER (B DIFF A) SUBSET B [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        real_le (real_of_num 0) (mu (B' INTER (B DIFF A))) [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "B' INTER (B DIFF A) SUBSET B:A->bool")
  (fun th -> ASM_MESON_TAC [th])),15,14,13,12,11,10,9,19,22,26;
        real_le (real_of_num 0) (mu (B' INTER A)) /\
        real_le (real_of_num 0) (mu (B' INTER (B DIFF A))) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,14,13,12,11,10,9,19,22,25,27;
        real_le (real_of_num 0)
        (real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A)))) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD),15,14,13,12,11,10,9,19,22,28;
        mu (B' INTER A UNION B' INTER (B DIFF A)) =
        real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A)))
        ==> real_le (real_of_num 0)
            (mu (B' INTER A UNION B' INTER (B DIFF A))) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),15,14,13,12,11,10,9,19,22,29;
        (DISJOINT (B' INTER A) (B' INTER (B DIFF A))
         ==> mu (B' INTER A UNION B' INTER (B DIFF A)) =
             real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A))))
        ==> real_le (real_of_num 0)
            (mu (B' INTER A UNION B' INTER (B DIFF A))) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,14,13,12,11,10,9,19,22,23,30;
        (signed_measure p mu /\
         B' INTER A IN prob_events p /\
         B' INTER (B DIFF A) IN prob_events p /\
         DISJOINT (B' INTER A) (B' INTER (B DIFF A))
         ==> mu (B' INTER A UNION B' INTER (B DIFF A)) =
             real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A))))
        ==> real_le (real_of_num 0)
            (mu (B' INTER A UNION B' INTER (B DIFF A))) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,14,13,12,11,10,9,19,22,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "mu:(A->bool)->real";
     parse_term "B' INTER A:A->bool";
     parse_term "B' INTER (B DIFF A):A->bool"]
     SIGNED_MEASURE_FINITELY_ADDITIVE)),15,14,13,12,11,10,9,19,22,32;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "B' INTER (B DIFF A) IN prob_events (p:A prob_space)")
  ASSUME_TAC),15,14,13,12,11,10,9,19,20,21;
    real_le (real_of_num 0) (mu (B' INTER A UNION B' INTER (B DIFF A))) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "B' INTER A IN prob_events (p:A prob_space)")
  ASSUME_TAC),15,14,13,12,11,10,9,17,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "B' = (B' INTER A) UNION (B' INTER (B DIFF A)):A->bool")
  SUBST1_TAC),15,14,13,12,11,10,9,16,33;
  !(p :(A)prob_space) mu A B.
      signed_measure (p :(A)prob_space) mu /\
      (A IN prob_events (p :(A)prob_space) /\
       (!B.
            B IN prob_events (p :(A)prob_space) /\ B SUBSET A
            ==> real_le (real_of_num 0) (mu B))) /\
      B IN prob_events (p :(A)prob_space) /\
      (!B'.
           B' IN prob_events (p :(A)prob_space) /\ B' SUBSET B
           ==> real_le (real_of_num 0) (mu B'))
      ==> A UNION B IN prob_events (p :(A)prob_space) /\
          (!B'.
               B' IN prob_events (p :(A)prob_space) /\
               B' SUBSET A UNION B
               ==> real_le (real_of_num 0) (mu B')) [34]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [positive_set]),34;
|miz}));;

(* Union of two negative sets is negative *)
let NEGATIVE_SET_UNION = Miz3_inline.prove
 (`!p:A prob_space mu A B.
     signed_measure p mu /\ negative_set p mu A /\ negative_set p mu B
     ==> negative_set p mu (A UNION B)`,
  ("@binding:Probability/measure.ml:1052:4:NEGATIVE_SET_UNION:0", {miz|!(p :(A)prob_space) mu A B.
    signed_measure (p :(A)prob_space) mu /\
    negative_set (p :(A)prob_space) mu A /\
    negative_set (p :(A)prob_space) mu B
    ==> negative_set (p :(A)prob_space) mu (A UNION B) [1]
proof
  !mu A B p.
      (!(B' :A->bool).
           (B' :A->bool) IN prob_events p /\ (B' :A->bool) SUBSET B
           ==> real_le (mu (B' :A->bool)) (real_of_num 0))
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0))
      ==> A IN prob_events p
      ==> signed_measure p mu
      ==> A UNION B IN prob_events p [2]
  proof
    let mu be (A->bool)->real;
    let A B be A->bool;
    let p be (A)prob_space;
    assume !B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (mu B') (real_of_num 0) [3];
    assume B IN prob_events p [4];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0) [5];
    assume A IN prob_events p [6];
    assume signed_measure p mu [7];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_UNION_IN_EVENTS]),7,6,5,4,3;
  !B A (B' :A->bool) p mu.
      (B' :A->bool) SUBSET A UNION B
      ==> (B' :A->bool) IN prob_events p
      ==> (!(B' :A->bool).
               (B' :A->bool) IN prob_events p /\ (B' :A->bool) SUBSET B
               ==> real_le (mu (B' :A->bool)) (real_of_num 0))
      ==> B IN prob_events p
      ==> (!B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0))
      ==> A IN prob_events p
      ==> signed_measure p mu
      ==> real_le (mu (B' :A->bool)) (real_of_num 0) [8]
  proof
    let B A B' be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume B' SUBSET A UNION B [9];
    assume B' IN prob_events p [10];
    assume !B'.
               B' IN prob_events p /\ B' SUBSET B
               ==> real_le (mu B') (real_of_num 0) [11];
    assume B IN prob_events p [12];
    assume !B.
               B IN prob_events p /\ B SUBSET A
               ==> real_le (mu B) (real_of_num 0) [13];
    assume A IN prob_events p [14];
    assume signed_measure p mu [15];
    B' = B' INTER A UNION B' INTER (B DIFF A) [16]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),15,14,13,12,11,10,9;
    B' INTER A IN prob_events p [17]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]),15,14,13,12,11,10,9;
    B' INTER A IN prob_events p
    ==> real_le (mu (B' INTER A UNION B' INTER (B DIFF A))) (real_of_num 0) [18]
    proof
      assume B' INTER A IN prob_events p [19];
      B' INTER (B DIFF A) IN prob_events p [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_DIFF_IN_EVENTS]),15,14,13,12,11,10,9,19;
      B' INTER (B DIFF A) IN prob_events p
      ==> real_le (mu (B' INTER A UNION B' INTER (B DIFF A)))
          (real_of_num 0) [21]
      proof
        assume B' INTER (B DIFF A) IN prob_events p [22];
        DISJOINT (B' INTER A) (B' INTER (B DIFF A)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        B' INTER A SUBSET A [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        real_le (mu (B' INTER A)) (real_of_num 0) [25] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "B' INTER A SUBSET A:A->bool")
  (fun th -> ASM_MESON_TAC [th])),15,14,13,12,11,10,9,19,22,24;
        B' INTER (B DIFF A) SUBSET B [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),15,14,13,12,11,10,9,19,22;
        real_le (mu (B' INTER (B DIFF A))) (real_of_num 0) [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "B' INTER (B DIFF A) SUBSET B:A->bool")
  (fun th -> ASM_MESON_TAC [th])),15,14,13,12,11,10,9,19,22,26;
        real_le (mu (B' INTER A)) (real_of_num 0) /\
        real_le (mu (B' INTER (B DIFF A))) (real_of_num 0) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),15,14,13,12,11,10,9,19,22,25,27;
        real_le (real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A))))
        (real_of_num 0) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= &0 /\\ b <= &0 ==> a + b <= &0"))),15,14,13,12,11,10,9,19,22,28;
        mu (B' INTER A UNION B' INTER (B DIFF A)) =
        real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A)))
        ==> real_le (mu (B' INTER A UNION B' INTER (B DIFF A)))
            (real_of_num 0) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),15,14,13,12,11,10,9,19,22,29;
        (DISJOINT (B' INTER A) (B' INTER (B DIFF A))
         ==> mu (B' INTER A UNION B' INTER (B DIFF A)) =
             real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A))))
        ==> real_le (mu (B' INTER A UNION B' INTER (B DIFF A)))
            (real_of_num 0) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),15,14,13,12,11,10,9,19,22,23,30;
        (signed_measure p mu /\
         B' INTER A IN prob_events p /\
         B' INTER (B DIFF A) IN prob_events p /\
         DISJOINT (B' INTER A) (B' INTER (B DIFF A))
         ==> mu (B' INTER A UNION B' INTER (B DIFF A)) =
             real_add (mu (B' INTER A)) (mu (B' INTER (B DIFF A))))
        ==> real_le (mu (B' INTER A UNION B' INTER (B DIFF A)))
            (real_of_num 0) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,14,13,12,11,10,9,19,22,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "mu:(A->bool)->real";
     parse_term "B' INTER A:A->bool";
     parse_term "B' INTER (B DIFF A):A->bool"]
     SIGNED_MEASURE_FINITELY_ADDITIVE)),15,14,13,12,11,10,9,19,22,32;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "B' INTER (B DIFF A) IN prob_events (p:A prob_space)")
  ASSUME_TAC),15,14,13,12,11,10,9,19,20,21;
    real_le (mu (B' INTER A UNION B' INTER (B DIFF A))) (real_of_num 0) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "B' INTER A IN prob_events (p:A prob_space)")
  ASSUME_TAC),15,14,13,12,11,10,9,17,18;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "B' = (B' INTER A) UNION (B' INTER (B DIFF A)):A->bool")
  SUBST1_TAC),15,14,13,12,11,10,9,16,33;
  !(p :(A)prob_space) mu A B.
      signed_measure (p :(A)prob_space) mu /\
      (A IN prob_events (p :(A)prob_space) /\
       (!B.
            B IN prob_events (p :(A)prob_space) /\ B SUBSET A
            ==> real_le (mu B) (real_of_num 0))) /\
      B IN prob_events (p :(A)prob_space) /\
      (!B'.
           B' IN prob_events (p :(A)prob_space) /\ B' SUBSET B
           ==> real_le (mu B') (real_of_num 0))
      ==> A UNION B IN prob_events (p :(A)prob_space) /\
          (!B'.
               B' IN prob_events (p :(A)prob_space) /\
               B' SUBSET A UNION B
               ==> real_le (mu B') (real_of_num 0)) [34]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [negative_set]),34;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Phase 2: Countable union of positive sets, monotonicity, extraction    *)
(* ---------------------------------------------------------------------- *)

let IMAGE_NUMSEG_IN_EVENTS = Miz3_inline.prove
 (`!p:A prob_space A n.
     (!m. A m IN prob_events p)
     ==> UNIONS(IMAGE A (0..n)) IN prob_events p`,
  ("@binding:Probability/measure.ml:1083:4:IMAGE_NUMSEG_IN_EVENTS:0", {miz|!(p:(A)prob_space) A n. ((forall m. A m IN prob_events p)
==> UNIONS (IMAGE A (0..n)) IN prob_events p)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  let n be num;
  assume forall m. A m IN prob_events p [hyp];
  IMAGE A (0..n) SUBSET prob_events p /\ FINITE (IMAGE A (0..n)) [sufficient]
  proof
    thus IMAGE A (0..n) SUBSET prob_events p by (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC []), hyp;
    thus FINITE (IMAGE A (0..n)) by SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG];
  end;
qed by MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS, sufficient;
|miz}));;

let POSITIVE_SET_COUNTABLE_UNION = Miz3_inline.prove
 (`!p:A prob_space mu A.
     signed_measure p mu /\ (!n. positive_set p mu (A n))
     ==> positive_set p mu (UNIONS {A n | n IN (:num)})`,
  ("@binding:Probability/measure.ml:1093:4:POSITIVE_SET_COUNTABLE_UNION:0", {miz|!(p:(A)prob_space) mu A. (signed_measure p mu /\ (forall n. positive_set p mu (A n))
==> positive_set p mu (UNIONS {A n | n IN (:num)}))
proof
  now [first]
    let mu be (A->bool)->real;
    let A be num->A->bool;
    let p be (A)prob_space;
    assume signed_measure p mu [hyp];
    assume forall n.
        A n IN prob_events p /\
        (forall B. B IN prob_events p /\ B SUBSET A n ==> &0 <= mu B) [hyp2];
    thus UNIONS {A n | n IN (:num)} IN prob_events p
    proof
      {A n | n IN (:num)} SUBSET prob_events p /\
      COUNTABLE {A n | n IN (:num)} [sufficient2]
      proof
        thus {A n | n IN (:num)} SUBSET prob_events p by (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_UNIV] THEN ASM_MESON_TAC []), hyp, hyp2;
        thus COUNTABLE {A n | n IN (:num)}
        proof
          COUNTABLE (:num) [sufficient4] by REWRITE_TAC [NUM_COUNTABLE];
          COUNTABLE (IMAGE A (:num)) [sufficient3] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient4;
        qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient3;
      end;
    qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient2;
  end;
  now [second]
    let A be num->A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let B be A->bool;
    assume signed_measure p mu [hyp3];
    assume forall n.
        A n IN prob_events p /\
        (forall B. B IN prob_events p /\ B SUBSET A n ==> &0 <= mu B) [hyp4];
    assume B IN prob_events p [hyp5];
    assume B SUBSET UNIONS {A n | n IN (:num)} [hyp6];
    thus &0 <= mu B
    proof
      forall n. A n IN prob_events p [fact] by ASM_MESON_TAC [], hyp3, hyp4, hyp5, hyp6;
      set D = \n. B INTER (A n DIFF UNIONS {A j | j < n}) [definition];
      (\n. B INTER (A n DIFF UNIONS {A j | j < n})) = D [fold] by SYM, definition;
      forall n. D n IN prob_events p [fact2]
      proof
        let n be num;
        {A j | j < n} SUBSET prob_events p /\ FINITE {A j | j < n} [sufficient30]
        proof
          thus {A j | j < n} SUBSET prob_events p by (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, hyp6, fact, fold;
          thus FINITE {A j | j < n}
          proof
            exists t. FINITE t /\ {A j | j < n} SUBSET t [sufficient31]
            proof
              take IMAGE A {j | j < n};
              thus FINITE (IMAGE A {j | j < n})
              proof
                FINITE {j | j < n} [sufficient32] by REWRITE_TAC [FINITE_NUMSEG_LT];
              qed by MATCH_MP_TAC FINITE_IMAGE, sufficient32;
              thus {A j | j < n} SUBSET IMAGE A {j | j < n} by (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC []), hyp3, hyp4, hyp5, hyp6, fact, fold;
            end;
          qed by MATCH_MP_TAC FINITE_SUBSET, sufficient31;
        end;
        UNIONS {A j | j < n} IN prob_events p [sufficient29] by MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS, sufficient30;
        A n IN prob_events p /\ UNIONS {A j | j < n} IN prob_events p [sufficient28] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, sufficient29;
        A n DIFF UNIONS {A j | j < n} IN prob_events p [sufficient27] by MATCH_MP_TAC PROB_DIFF_IN_EVENTS, sufficient28;
        B IN prob_events p /\ A n DIFF UNIONS {A j | j < n} IN prob_events p [sufficient26] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, sufficient27;
        B INTER (A n DIFF UNIONS {A j | j < n}) IN prob_events p [sufficient25] by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient26;
      qed by EXPAND_TAC "D", hyp3, hyp4, hyp5, hyp6, fact, fold, sufficient25;
      forall i j. ~(i = j) ==> DISJOINT (D i) (D j) [fact3]
      proof
        let i j be num;
        assume ~(i = j) [hyp14];
        forall x.
            ~((x IN B /\ x IN A i /\ ~(exists j. j < i /\ x IN A j)) /\
              x IN B /\
              x IN A j /\
              ~(exists j'. j' < j /\ x IN A j')) [sufficient21]
        proof
          let x be A;
          x IN B /\ x IN A i /\ x IN B /\ x IN A j
          ==> (exists j. j < i /\ x IN A j) \/ (exists j'. j' < j /\ x IN A j') [sufficient22]
          proof
            assume x IN B /\ x IN A i /\ x IN B /\ x IN A j [hyp15];
            x IN B [part5] by MESON_TAC, hyp15;
            x IN A i [part6] by MESON_TAC, hyp15;
            x IN B [part7] by MESON_TAC, hyp15;
            x IN A j [part8] by MESON_TAC, hyp15;
            now [first3]
              assume i < j [hyp16];
              thus (exists j. j < i /\ x IN A j) \/ (exists j'. j' < j /\ x IN A j')
              proof
                exists j'. j' < j /\ x IN A j' [sufficient23]
                proof
                  take i;
                qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp16;
              qed by DISJ2_TAC, hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp16, sufficient23;
            end;
            now [second3]
              assume j < i \/ i = j [hyp17];
              thus (exists j. j < i /\ x IN A j) \/ (exists j'. j' < j /\ x IN A j')
              proof
                now [first4]
                  assume j < i [hyp18];
                  thus (exists j. j < i /\ x IN A j) \/ (exists j'. j' < j /\ x IN A j')
                  proof
                    exists j. j < i /\ x IN A j [sufficient24] by (EXISTS_TAC (parse_term "j:num") THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp18;
                  qed by DISJ1_TAC, hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp18, sufficient24;
                end;
                now [second4]
                  assume i = j [hyp19];
                  thus (exists j. j < i /\ x IN A j) \/ (exists j'. j' < j /\ x IN A j') by ASM_MESON_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp19;
                end;
              qed by FIRST_X_ASSUM DISJ_CASES_TAC, hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, hyp17, first4, second4;
            end;
          qed by DISJ_CASES_TAC (SPECL [parse_term "i:num"; parse_term "j:num"] LT_CASES), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, part7, part6, part8, first3, second3;
        qed by REWRITE_TAC
          [TAUT
             (parse_term
                "~((a /\\ b /\\ ~c) /\\ d /\\ e /\\ ~f) <=>\n     a /\\ b /\\ d /\\ e ==> c \\/ f")], sufficient22;
        DISJOINT (B INTER (A i DIFF UNIONS {A j | j < i}))
        (B INTER (A j DIFF UNIONS {A j' | j' < j})) [sufficient20] by REWRITE_TAC
          [DISJOINT;
          EXTENSION;
          IN_INTER;
          NOT_IN_EMPTY;
          IN_DIFF;
          UNIONS_GSPEC;
          IN_ELIM_THM], sufficient21;
      qed by EXPAND_TAC "D", hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, hyp14, sufficient20;
      UNIONS {D n | n IN (:num)} = B [fact4]
      proof
        forall x.
            (exists n. x IN B /\ x IN A n /\ ~(exists j. j < n /\ x IN A j)) <=>
            x IN B [sufficient11]
        proof
          let x be A;
          (exists n. x IN B /\ x IN A n /\ ~(exists j. j < n /\ x IN A j))
          ==> x IN B [forward] by MESON_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3;
          x IN B
          ==> (exists n. x IN B /\ x IN A n /\ ~(exists j. j < n /\ x IN A j)) [backward]
          proof
            assume x IN B [hyp9];
            exists m. x IN A m [first2]
            proof
              x IN B ==> B SUBSET UNIONS {A n | n IN (:num)} ==> (exists m. x IN A m) [sufficient13] by (REWRITE_TAC [SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC []), hyp3, hyp4, hyp5, fact, fold, fact2, fact3;
              B SUBSET UNIONS {A n | n IN (:num)} ==> (exists m. x IN A m) [sufficient12] by MATCH_MP_TAC, sufficient13, hyp9;
            qed by MATCH_MP_TAC, sufficient12, hyp6;
            (exists m. x IN A m)
            ==> (exists n. x IN B /\ x IN A n /\ ~(exists j. j < n /\ x IN A j)) [second2]
            proof
              assume exists m. x IN A m [hyp10];
              x IN A (minimal n. x IN A n) /\
              (forall m. m < (minimal n. x IN A n) ==> ~(x IN A m))
              ==> x IN A (minimal n. x IN A n) /\
                  ~(exists j. j < (minimal n. x IN A n) /\ x IN A j) [sufficient16]
              proof
                assume x IN A (minimal n. x IN A n) /\
                (forall m. m < (minimal n. x IN A n) ==> ~(x IN A m)) [hyp11];
                x IN A (minimal n. x IN A n) [part3] by MESON_TAC, hyp11;
                forall m. m < (minimal n. x IN A n) ==> ~(x IN A m) [part4] by MESON_TAC, hyp11;
                now [sufficient18]
                  let r be num;
                  assume r < (minimal n. x IN A n) [hyp12];
                  assume x IN A r [hyp13];
                  thus false
                  proof
                    r < (minimal n. x IN A n) ==> ~(x IN A r) [fact8] by SPEC (parse_term "r:num"), part4;
                    (r < (minimal n. x IN A n) ==> ~(x IN A r)) ==> false [sufficient19] by ASM_MESON_TAC [NOT_LT], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, part3, hyp12, hyp13;
                  qed by MATCH_MP_TAC, sufficient19, fact8;
                end;
                ~(exists j. j < (minimal n. x IN A n) /\ x IN A j) [sufficient17] by DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") STRIP_ASSUME_TAC), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, part3, part4, sufficient18;
              qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, part3, part4, sufficient17;
              x IN A (minimal n. x IN A n) /\
              (forall m. m < (minimal n. x IN A n) ==> ~(x IN A m))
              ==> (exists n. x IN A n /\ ~(exists j. j < n /\ x IN A j)) [sufficient15] by DISCH_THEN
                (fun th ->
                   then_ (EXISTS_TAC (parse_term "(minimal) (\\n:num. (x:A) IN A n)"))
                     (MP_TAC th)), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, sufficient16;
              ((exists n. (\n. x IN A n) n) <=>
               (\n. x IN A n) (minimal n. x IN A n) /\
               (forall m. m < (minimal n. x IN A n) ==> ~(\n. x IN A n) m))
              ==> (exists n. x IN B /\ x IN A n /\ ~(exists j. j < n /\ x IN A j)) [sufficient14] by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, sufficient15;
            qed by MP_TAC (SPEC (parse_term "\\n:num. (x:A) IN A n") MINIMAL), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, hyp10, sufficient14;
          qed by SUBGOAL_THEN (parse_term "?m:num. (x:A) IN A m") MP_TAC, hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, hyp9, first2, second2;
        qed by EQ_TAC, forward, backward;
        UNIONS {B INTER (A n DIFF UNIONS {A j | j < n}) | n IN (:num)} = B [sufficient10] by REWRITE_TAC
          [EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER; IN_DIFF], sufficient11;
      qed by EXPAND_TAC "D", hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, sufficient10;
      forall n. D n SUBSET A n [fact5]
      proof
        let n be num;
      qed by (EXPAND_TAC "D" THEN SET_TAC []), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4;
      forall n. &0 <= mu (D n) [fact6]
      proof
        let n be num;
        (forall B. B IN prob_events p /\ B SUBSET A n ==> &0 <= mu B)
        ==> &0 <= mu (D n) [sufficient9] by (DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5;
      qed by FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT2) (SPEC (parse_term "n:num"))), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5, sufficient9;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((=) :real->real->bool) ((mu :(A->bool)->real) (EMPTY :A->bool)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         (((!) :((num->A->bool)->bool)->bool)
          (\(A :num->A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                   ((A :num->A->bool) (n :num)))
                  ((prob_events :(A)prob_space->(A->bool)->bool)
                   (p :(A)prob_space))))))
              (((!) :(num->bool)->bool)
               (\(i :num).
                (((!) :(num->bool)->bool)
                 (\(j :num).
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (i :num)) (j :num))))
                   (((DISJOINT :(A->bool)->(A->bool)->bool)
                     ((A :num->A->bool) (i :num)))
                    ((A :num->A->bool) (j :num))))))))))
            (((((real_sums) :(num->real)->real->(num->bool)->bool)
               (\(n :num).
                ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
              ((mu :(A->bool)->real)
               ((UNIONS :((A->bool)->bool)->A->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))))
       (((real_le :real->real->bool)
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
        ((mu :(A->bool)->real) (B :A->bool)))) [sufficient5]
      proof
        assume ((((/\) :bool->bool->bool)
          ((((=) :real->real->bool) ((mu :(A->bool)->real) (EMPTY :A->bool)))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         (((!) :((num->A->bool)->bool)->bool)
          (\(A :num->A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                   ((A :num->A->bool) (n :num)))
                  ((prob_events :(A)prob_space->(A->bool)->bool)
                   (p :(A)prob_space))))))
              (((!) :(num->bool)->bool)
               (\(i :num).
                (((!) :(num->bool)->bool)
                 (\(j :num).
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (i :num)) (j :num))))
                   (((DISJOINT :(A->bool)->(A->bool)->bool)
                     ((A :num->A->bool) (i :num)))
                    ((A :num->A->bool) (j :num))))))))))
            (((((real_sums) :(num->real)->real->(num->bool)->bool)
               (\(n :num).
                ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
              ((mu :(A->bool)->real)
               ((UNIONS :((A->bool)->bool)->A->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))))) [hyp7];
        mu {} = &0 [part] by MESON_TAC, hyp7;
        (((!) :((num->A->bool)->bool)->bool)
         (\(A :num->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((A :num->A->bool) (n :num)))
                 ((prob_events :(A)prob_space->(A->bool)->bool)
                  (p :(A)prob_space))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((A :num->A->bool) (i :num))) ((A :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num). ((mu :(A->bool)->real) ((A :num->A->bool) (n :num)))))
             ((mu :(A->bool)->real)
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((A :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))) [part2] by MESON_TAC, hyp7;
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                ((D :num->A->bool) (n :num)))
               ((prob_events :(A)prob_space->(A->bool)->bool)
                (p :(A)prob_space))))))
           (((!) :(num->bool)->bool)
            (\(i :num).
             (((!) :(num->bool)->bool)
              (\(j :num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (i :num)) (j :num))))
                (((DISJOINT :(A->bool)->(A->bool)->bool)
                  ((D :num->A->bool) (i :num))) ((D :num->A->bool) (j :num))))))))))
         (((((real_sums) :(num->real)->real->(num->bool)->bool)
            (\(n :num). ((mu :(A->bool)->real) ((D :num->A->bool) (n :num)))))
           ((mu :(A->bool)->real)
            ((UNIONS :((A->bool)->bool)->A->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                   ((((IN) :num->(num->bool)->bool) (n :num))
                    (UNIV :num->bool))) ((D :num->A->bool) (n :num))))))))))
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [fact7] by SPEC (parse_term "D:num->A->bool"), part2;
        ((((==>) :bool->bool->bool)
          (((((real_sums) :(num->real)->real->(num->bool)->bool)
             (\(n :num). ((mu :(A->bool)->real) ((D :num->A->bool) (n :num)))))
            ((mu :(A->bool)->real) (B :A->bool)))
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
         (((real_le :real->real->bool)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
          ((mu :(A->bool)->real) (B :A->bool)))) [sufficient7]
        proof
          assume (((((real_sums) :(num->real)->real->(num->bool)->bool)
             (\(n :num). ((mu :(A->bool)->real) ((D :num->A->bool) (n :num)))))
            ((mu :(A->bool)->real) (B :A->bool)))
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [hyp8];
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((((real_sums) :(num->real)->real->(num->bool)->bool)
                   (\(n :num).
                    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
                  ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                 ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
               ((((/\) :bool->bool->bool)
                 (((((real_sums) :(num->real)->real->(num->bool)->bool)
                    (\(n :num).
                     ((mu :(A->bool)->real) ((D :num->A->bool) (n :num)))))
                   ((mu :(A->bool)->real) (B :A->bool)))
                  ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (i :num))
                     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
                   (((real_le :real->real->bool)
                     ((\(n :num).
                       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                      (i :num)))
                    ((\(n :num).
                      ((mu :(A->bool)->real) ((D :num->A->bool) (n :num))))
                     (i :num)))))))))
             (((real_le :real->real->bool)
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
              ((mu :(A->bool)->real) (B :A->bool)))))
           (((real_le :real->real->bool)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            ((mu :(A->bool)->real) (B :A->bool)))) [sufficient8] by ASM_REWRITE_TAC [REAL_SERIES_0], hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5, fact6, part, hyp8;
        qed by MP_TAC
          (ISPECL
             [parse_term "\\n:num. &0:real";
             parse_term "\\n:num. mu((D:num->A->bool) n):real";
             parse_term "from 0";
             parse_term "&0:real";
             parse_term "mu(B:A->bool):real"] REAL_SERIES_LE), hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5, fact6, part, hyp8, sufficient8;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((D :num->A->bool) (n :num)))
                 ((prob_events :(A)prob_space->(A->bool)->bool)
                  (p :(A)prob_space))))))
             (((!) :(num->bool)->bool)
              (\(i :num).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (i :num)) (j :num))))
                  (((DISJOINT :(A->bool)->(A->bool)->bool)
                    ((D :num->A->bool) (i :num))) ((D :num->A->bool) (j :num))))))))))
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(n :num). ((mu :(A->bool)->real) ((D :num->A->bool) (n :num)))))
             ((mu :(A->bool)->real)
              ((UNIONS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      (UNIV :num->bool))) ((D :num->A->bool) (n :num))))))))))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
         (((real_le :real->real->bool)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
          ((mu :(A->bool)->real) (B :A->bool)))) [sufficient6] by ASM_REWRITE_TAC [], hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5, fact6, part, sufficient7;
      qed by MATCH_MP_TAC, sufficient6, fact7;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure])), hyp3, hyp4, hyp5, hyp6, fact, fold, fact2, fact3, fact4, fact5, fact6, sufficient5;
  end;
  forall (p :(A)prob_space) mu A.
      signed_measure (p :(A)prob_space) mu /\
      (forall n.
           A n IN prob_events (p :(A)prob_space) /\
           (forall B.
                B IN prob_events (p :(A)prob_space) /\ B SUBSET A n
                ==> &0 <= mu B))
      ==> UNIONS {A n | n IN (:num)} IN prob_events (p :(A)prob_space) /\
          (forall B.
               B IN prob_events (p :(A)prob_space) /\
               B SUBSET UNIONS {A n | n IN (:num)}
               ==> &0 <= mu B) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [positive_set], sufficient;
|miz}));;

let POSITIVE_SET_MONOTONE = Miz3_inline.prove
 (`!p:A prob_space mu A B.
     signed_measure p mu /\ positive_set p mu A /\
     B IN prob_events p /\ B SUBSET A
     ==> &0 <= mu B /\ mu B <= mu A`,
  ("@binding:Probability/measure.ml:1181:4:POSITIVE_SET_MONOTONE:0", {miz|!(p:(A)prob_space) mu A B. (signed_measure p mu /\
positive_set p mu A /\
B IN prob_events p /\
B SUBSET A
==> &0 <= mu B /\ mu B <= mu A)
proof
  now [first]
    let A B be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp];
    assume A IN prob_events p [hyp2];
    assume forall B. B IN prob_events p /\ B SUBSET A ==> &0 <= mu B [hyp3];
    assume B IN prob_events p [hyp4];
    assume B SUBSET A [hyp5];
    thus &0 <= mu B by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
  end;
  now [second]
    let p be (A)prob_space;
    let B A be A->bool;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp6];
    assume A IN prob_events p [hyp7];
    assume forall B. B IN prob_events p /\ B SUBSET A ==> &0 <= mu B [hyp8];
    assume B IN prob_events p [hyp9];
    assume B SUBSET A [hyp10];
    thus mu B <= mu A
    proof
      mu (A DIFF B) = mu A - mu B ==> mu B <= mu A [sufficient3]
      proof
        assume mu (A DIFF B) = mu A - mu B [hyp11];
        &0 <= mu (A DIFF B) [first2]
        proof
          A DIFF B IN prob_events p /\ A DIFF B SUBSET A [sufficient4] by (ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp6, hyp7, hyp9, hyp10, hyp11;
        qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient4;
        &0 <= mu (A DIFF B) ==> mu B <= mu A [second2] by ASM_REAL_ARITH_TAC, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11;
      qed by SUBGOAL_THEN `&0 <= mu(A DIFF B:A->bool)` MP_TAC, hyp6, hyp7, hyp8, hyp9, hyp10, hyp11, first2, second2;
      (signed_measure p mu /\
       A IN prob_events p /\
       B IN prob_events p /\
       B SUBSET A
       ==> mu (A DIFF B) = mu A - mu B)
      ==> mu B <= mu A [sufficient2] by ASM_REWRITE_TAC [], hyp6, hyp7, hyp8, hyp9, hyp10, sufficient3;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `mu:(A->bool)->real`;
         `A:A->bool`;
         `B:A->bool`] SIGNED_MEASURE_DIFF), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient2;
  end;
  forall (p :(A)prob_space) mu A B.
      signed_measure (p :(A)prob_space) mu /\
      (A IN prob_events (p :(A)prob_space) /\
       (forall B.
            B IN prob_events (p :(A)prob_space) /\ B SUBSET A
            ==> &0 <= mu B)) /\
      B IN prob_events (p :(A)prob_space) /\
      B SUBSET A
      ==> &0 <= mu B /\ mu B <= mu A [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [positive_set], sufficient;
|miz}));;

(* If S is not a positive set, there exists a measurable subset with measure
   bounded below by -inv(&(k+1)) for some k. *)
let NOT_POSITIVE_HAS_NEG_INV = Miz3_inline.prove
 (`!p:A prob_space mu S.
     S IN prob_events p /\ ~(positive_set p mu S)
     ==> ?k D:A->bool. D IN prob_events p /\ D SUBSET S /\
         (mu:(A->bool)->real) D <= --inv(&(k + 1))`,
  ("@binding:Probability/measure.ml:1198:4:NOT_POSITIVE_HAS_NEG_INV:0", {miz|!(p:(A)prob_space) mu S. (S IN prob_events p /\ ~positive_set p mu S
==> (exists k D.
         D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))))
proof
  forall p mu (S :A->bool).
      (S :A->bool) IN prob_events p /\
      ~((S :A->bool) IN prob_events p /\
        (forall B.
             B IN prob_events p /\ B SUBSET (S :A->bool) ==> &0 <= mu B))
      ==> (exists k D.
               D IN prob_events p /\
               D SUBSET (S :A->bool) /\
               mu D <= --inv (&(k + 1))) [sufficient]
  proof
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let S be A->bool;
    assume S IN prob_events p /\
    ~(S IN prob_events p /\
      (forall B. B IN prob_events p /\ B SUBSET S ==> &0 <= mu B)) [hyp];
    S IN prob_events p [part] by MESON_TAC, hyp;
    ~(S IN prob_events p /\
      (forall B. B IN prob_events p /\ B SUBSET S ==> &0 <= mu B)) [part2] by MESON_TAC, hyp;
    ~(S IN prob_events p) \/
    (exists B. (B IN prob_events p /\ B SUBSET S) /\ ~(&0 <= mu B)) [fact] by REWRITE_RULE [DE_MORGAN_THM; NOT_FORALL_THM; NOT_IMP], part2;
    now [sufficient5]
      let B be A->bool;
      assume B IN prob_events p [hyp2];
      assume B SUBSET S [hyp3];
      assume mu B < &0 [hyp4];
      thus exists k D.
          D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))
      proof
        &0 < --mu B [first] by ASM_REAL_ARITH_TAC, hyp4;
        &0 < --mu B
        ==> (exists k D.
                 D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))) [second]
        proof
          now [sufficient7]
            let n be num;
            assume ~(n = 0) [hyp5];
            assume &0 < inv (&n) [hyp6];
            assume inv (&n) < --mu B [hyp7];
            thus exists k D.
                D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))
            proof
              take n - 1;
              take B;
              &(n - 1 + 1) = &n [first2] by (ASM_SIMP_TAC
                [GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_SUB;
                ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN REAL_ARITH_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
              mu B <= --inv (&n) [second2] by ASM_REAL_ARITH_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
              mu B <= --inv (&(n - 1 + 1)) [sufficient8] by SUBGOAL_THEN `&(n - 1 + 1) = &n` SUBST1_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first2, second2;
            qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, sufficient8;
          end;
          (exists n. ~(n = 0) /\ &0 < inv (&n) /\ inv (&n) < --mu B)
          ==> (exists k D.
                   D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))) [sufficient6] by DISCH_THEN (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC), part, hyp2, hyp3, hyp4, sufficient7;
        qed by GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV], part, hyp2, hyp3, hyp4, sufficient6;
      qed by SUBGOAL_THEN `&0 < --((mu:(A->bool)->real) B)` MP_TAC, part, hyp2, hyp3, hyp4, first, second;
    end;
    (exists B. (B IN prob_events p /\ B SUBSET S) /\ mu B < &0)
    ==> (exists k D.
             D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))) [sufficient4] by STRIP_TAC, part, sufficient5;
    (exists B. (B IN prob_events p /\ B SUBSET S) /\ ~(&0 <= mu B))
    ==> (exists k D.
             D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))) [sufficient3] by REWRITE_TAC [REAL_NOT_LE], sufficient4;
    ~(S IN prob_events p) \/
    (exists B. (B IN prob_events p /\ B SUBSET S) /\ ~(&0 <= mu B))
    ==> (exists k D.
             D IN prob_events p /\ D SUBSET S /\ mu D <= --inv (&(k + 1))) [sufficient2] by ASM_REWRITE_TAC [], part, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by REWRITE_TAC [positive_set], sufficient;
|miz}));;

(* Key extraction lemma: from any set A with mu(A) > 0, we can extract a
   positive subset B with mu(B) > 0. Uses recursive construction with
   the "minimal k" trick to ensure the extracted subsets are bounded. *)
let EXTRACT_POSITIVE_SUBSET = Miz3_inline.prove
 (`!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p /\ &0 < mu A
     ==> ?B. B IN prob_events p /\ B SUBSET A /\
             positive_set p mu B /\ &0 < mu B`,
  ("@binding:Probability/measure.ml:1223:4:EXTRACT_POSITIVE_SUBSET:0", {miz|!(p :(A)prob_space) mu A.
    signed_measure (p :(A)prob_space) mu /\
    A IN prob_events (p :(A)prob_space) /\
    real_lt (real_of_num 0) (mu A)
    ==> (?B.
             B IN prob_events (p :(A)prob_space) /\
             B SUBSET A /\
             positive_set (p :(A)prob_space) mu B /\
             real_lt (real_of_num 0) (mu B)) [1]
proof
  !A (p :(A)prob_space) mu.
      signed_measure (p :(A)prob_space) mu /\
      A IN prob_events (p :(A)prob_space) /\
      real_lt (real_of_num 0) (mu A)
      ==> (?B.
               B IN prob_events (p :(A)prob_space) /\
               B SUBSET A /\
               positive_set (p :(A)prob_space) mu B /\
               real_lt (real_of_num 0) (mu B)) [2]
  proof
    let A be A->bool;
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    real_lt (real_of_num 0) (mu A)
    ==> A IN prob_events p
    ==> signed_measure p mu
    ==> (?B.
    B IN prob_events p /\
    B SUBSET A /\
    positive_set p mu B /\
    real_lt (real_of_num 0) (mu B)) [3]
    proof
      assume real_lt (real_of_num 0) (mu A) [4];
      assume A IN prob_events p [5];
      assume signed_measure p mu [6];
      positive_set p mu A
      ==> (?B.
               B IN prob_events p /\
               B SUBSET A /\
               positive_set p mu B /\
               real_lt (real_of_num 0) (mu B)) [7]
      proof
        assume positive_set p mu A [8];
        A IN prob_events p /\
        A SUBSET A /\
        positive_set p mu A /\
        real_lt (real_of_num 0) (mu A) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),6,5,4,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:A->bool")),6,5,4,8,9;
      ~positive_set p mu A
      ==> (?B.
               B IN prob_events p /\
               B SUBSET A /\
               positive_set p mu B /\
               real_lt (real_of_num 0) (mu B)) [10]
      proof
        assume ~positive_set p mu A [11];
        !R.
            (!n.
                 R (SUC n) =
                 (if ?k C.
                         C IN prob_events p /\
                         C SUBSET R n /\
                         real_le (mu C)
                         (real_neg (real_inv (real_of_num (k + 1))))
                  then R n DIFF
                       (@D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1)))))
                  else R n))
            ==> R 0 = A
            ==> (?B.
                     B IN prob_events p /\
                     B SUBSET A /\
                     positive_set p mu B /\
                     real_lt (real_of_num 0) (mu B)) [12]
        proof
          let R be num->A->bool;
          assume !n.
                     R (SUC n) =
                     (if ?k C.
                             C IN prob_events p /\
                             C SUBSET R n /\
                             real_le (mu C)
                             (real_neg
                             (real_inv (real_of_num (k + 1))))
                      then R n DIFF
                           (@D.
                                D IN prob_events p /\
                                D SUBSET R n /\
                                real_le (mu D)
                                (real_neg
                                (real_inv
                                (real_of_num ((minimal k.
                                                   ?E.
                                                       E IN
                                                       prob_events p /\
                                                       E SUBSET R n /\
                                                       real_le (mu E)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       k +
                                                       1))))) +
                                              1)))))
                      else R n) [13];
          assume R 0 = A [14];
          !hasneg.
              (\S.
                   ?k C.
                       C IN prob_events p /\
                       C SUBSET S /\
                       real_le (mu C)
                       (real_neg (real_inv (real_of_num (k + 1))))) =
              hasneg
              ==> (?B.
                       B IN prob_events p /\
                       B SUBSET A /\
                       positive_set p mu B /\
                       real_lt (real_of_num 0) (mu B)) [15]
          proof
            let hasneg be (A->bool)->bool;
            assume (\S.
                        ?k C.
                            C IN prob_events p /\
                            C SUBSET S /\
                            real_le (mu C)
                            (real_neg (real_inv (real_of_num (k + 1))))) =
                   hasneg [16];
            !n.
                hasneg (R n)
                ==> (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p /\
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    R n /\
                    real_le
                    (mu
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))))
                    (real_neg
                    (real_inv
                    (real_of_num ((minimal k.
                                       ?E.
                                           E IN prob_events p /\
                                           E SUBSET R n /\
                                           real_le (mu E)
                                           (real_neg
                                           (real_inv
                                           (real_of_num (k + 1))))) +
                                  1)))) [17]
            proof
              let n be num;
              (?k C.
                   C IN prob_events p /\
                   C SUBSET R n /\
                   real_le (mu C)
                   (real_neg (real_inv (real_of_num (k + 1)))))
              ==> (@D.
                       D IN prob_events p /\
                       D SUBSET R n /\
                       real_le (mu D)
                       (real_neg
                       (real_inv
                       (real_of_num ((minimal k.
                                          ?E.
                                              E IN prob_events p /\
                                              E SUBSET R n /\
                                              real_le (mu E)
                                              (real_neg
                                              (real_inv
                                              (real_of_num (k + 1))))) +
                                     1))))) IN
                  prob_events p /\
                  (@D.
                       D IN prob_events p /\
                       D SUBSET R n /\
                       real_le (mu D)
                       (real_neg
                       (real_inv
                       (real_of_num ((minimal k.
                                          ?E.
                                              E IN prob_events p /\
                                              E SUBSET R n /\
                                              real_le (mu E)
                                              (real_neg
                                              (real_inv
                                              (real_of_num (k + 1))))) +
                                     1))))) SUBSET
                  R n /\
                  real_le
                  (mu
                  (@D.
                       D IN prob_events p /\
                       D SUBSET R n /\
                       real_le (mu D)
                       (real_neg
                       (real_inv
                       (real_of_num ((minimal k.
                                          ?E.
                                              E IN prob_events p /\
                                              E SUBSET R n /\
                                              real_le (mu E)
                                              (real_neg
                                              (real_inv
                                              (real_of_num (k + 1))))) +
                                     1))))))
                  (real_neg
                  (real_inv
                  (real_of_num ((minimal k.
                                     ?E.
                                         E IN prob_events p /\
                                         E SUBSET R n /\
                                         real_le (mu E)
                                         (real_neg
                                         (real_inv
                                         (real_of_num (k + 1))))) +
                                1)))) [18]
              proof
                assume ?k C.
                           C IN prob_events p /\
                           C SUBSET R n /\
                           real_le (mu C)
                           (real_neg (real_inv (real_of_num (k + 1)))) [19];
                ?n' E.
                    E IN prob_events p /\
                    E SUBSET R n /\
                    real_le (mu E)
                    (real_neg (real_inv (real_of_num (n' + 1)))) [20]
                  by ACCEPT_TAC,19;
                !E.
                    (!m.
                         m <
                         (minimal k.
                              ?E.
                                  E IN prob_events p /\
                                  E SUBSET R n /\
                                  real_le (mu E)
                                  (real_neg
                                  (real_inv (real_of_num (k + 1)))))
                         ==> ~(?E.
                                   E IN prob_events p /\
                                   E SUBSET R n /\
                                   real_le (mu E)
                                   (real_neg
                                   (real_inv (real_of_num (m + 1))))))
                    ==> real_le (mu E)
                        (real_neg
                        (real_inv
                        (real_of_num ((minimal k.
                                           ?E.
                                               E IN prob_events p /\
                                               E SUBSET R n /\
                                               real_le (mu E)
                                               (real_neg
                                               (real_inv
                                               (real_of_num (k + 1))))) +
                                      1))))
                    ==> E SUBSET R n
                    ==> E IN prob_events p
                    ==> (@D.
                             D IN prob_events p /\
                             D SUBSET R n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1))))) IN
                        prob_events p /\
                        (@D.
                             D IN prob_events p /\
                             D SUBSET R n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1))))) SUBSET
                        R n /\
                        real_le
                        (mu
                        (@D.
                             D IN prob_events p /\
                             D SUBSET R n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1))))))
                        (real_neg
                        (real_inv
                        (real_of_num ((minimal k.
                                           ?E.
                                               E IN prob_events p /\
                                               E SUBSET R n /\
                                               real_le (mu E)
                                               (real_neg
                                               (real_inv
                                               (real_of_num (k + 1))))) +
                                      1)))) [21]
                proof
                  let E be A->bool;
                  assume !m.
                             m <
                             (minimal k.
                                  ?E.
                                      E IN prob_events p /\
                                      E SUBSET R n /\
                                      real_le (mu E)
                                      (real_neg
                                      (real_inv (real_of_num (k + 1)))))
                             ==> ~(?E.
                                       E IN prob_events p /\
                                       E SUBSET R n /\
                                       real_le (mu E)
                                       (real_neg
                                       (real_inv (real_of_num (m + 1))))) [22];
                  assume real_le (mu E)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1)))) [23];
                  assume E SUBSET R n [24];
                  assume E IN prob_events p [25];
                  E IN prob_events p /\
                  E SUBSET R n /\
                  real_le (mu E)
                  (real_neg
                  (real_inv
                  (real_of_num ((minimal k.
                                     ?E.
                                         E IN prob_events p /\
                                         E SUBSET R n /\
                                         real_le (mu E)
                                         (real_neg
                                         (real_inv
                                         (real_of_num (k + 1))))) +
                                1)))) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,19,25,24,23,22;
                  (E IN prob_events p /\
                   E SUBSET R n /\
                   real_le (mu E)
                   (real_neg
                   (real_inv
                   (real_of_num ((minimal k.
                                      ?E.
                                          E IN prob_events p /\
                                          E SUBSET R n /\
                                          real_le (mu E)
                                          (real_neg
                                          (real_inv
                                          (real_of_num (k + 1))))) +
                                 1))))
                   ==> (@D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1))))) IN
                       prob_events p /\
                       (@D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1))))) SUBSET
                       R n /\
                       real_le
                       (mu
                       (@D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1))))))
                       (real_neg
                       (real_inv
                       (real_of_num ((minimal k.
                                          ?E.
                                              E IN prob_events p /\
                                              E SUBSET R n /\
                                              real_le (mu E)
                                              (real_neg
                                              (real_inv
                                              (real_of_num (k + 1))))) +
                                     1)))))
                  ==> (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) IN
                      prob_events p /\
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) SUBSET
                      R n /\
                      real_le
                      (mu
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))))
                      (real_neg
                      (real_inv
                      (real_of_num ((minimal k.
                                         ?E.
                                             E IN prob_events p /\
                                             E SUBSET R n /\
                                             real_le (mu E)
                                             (real_neg
                                             (real_inv
                                             (real_of_num (k + 1))))) +
                                    1)))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,11,14,13,16,19,25,24,23,22,26;
                  ((\D.
                        D IN prob_events p /\
                        D SUBSET R n /\
                        real_le (mu D)
                        (real_neg
                        (real_inv
                        (real_of_num ((minimal k.
                                           ?E.
                                               E IN prob_events p /\
                                               E SUBSET R n /\
                                               real_le (mu E)
                                               (real_neg
                                               (real_inv
                                               (real_of_num (k + 1))))) +
                                      1)))))
                   E
                   ==> (\D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1)))))
                       (@D.
                            D IN prob_events p /\
                            D SUBSET R n /\
                            real_le (mu D)
                            (real_neg
                            (real_inv
                            (real_of_num ((minimal k.
                                               ?E.
                                                   E IN prob_events p /\
                                                   E SUBSET R n /\
                                                   real_le (mu E)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   k + 1))))) +
                                          1))))))
                  ==> (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) IN
                      prob_events p /\
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) SUBSET
                      R n /\
                      real_le
                      (mu
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))))
                      (real_neg
                      (real_inv
                      (real_of_num ((minimal k.
                                         ?E.
                                             E IN prob_events p /\
                                             E SUBSET R n /\
                                             real_le (mu E)
                                             (real_neg
                                             (real_inv
                                             (real_of_num (k + 1))))) +
                                    1)))) [28]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,11,14,13,16,19,25,24,23,22,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "\\D:A->bool. D IN prob_events (p:A prob_space) /\\\n       D SUBSET (R:num->A->bool) n /\\\n       (mu:(A->bool)->real) D <= --inv(&((minimal)\n         (\\k:num. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n               mu E <= --inv(&(k + 1))) + 1))";
     parse_term "E:A->bool"] SELECT_AX)),6,5,4,11,14,13,16,19,25,24,23,22,28;
                (?E.
                     E IN prob_events p /\
                     E SUBSET R n /\
                     real_le (mu E)
                     (real_neg
                     (real_inv
                     (real_of_num ((minimal k.
                                        ?E.
                                            E IN prob_events p /\
                                            E SUBSET R n /\
                                            real_le (mu E)
                                            (real_neg
                                            (real_inv
                                            (real_of_num (k + 1))))) +
                                   1))))) /\
                (!m.
                     m <
                     (minimal k.
                          ?E.
                              E IN prob_events p /\
                              E SUBSET R n /\
                              real_le (mu E)
                              (real_neg
                              (real_inv (real_of_num (k + 1)))))
                     ==> ~(?E.
                               E IN prob_events p /\
                               E SUBSET R n /\
                               real_le (mu E)
                               (real_neg
                               (real_inv (real_of_num (m + 1))))))
                ==> (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p /\
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    R n /\
                    real_le
                    (mu
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))))
                    (real_neg
                    (real_inv
                    (real_of_num ((minimal k.
                                       ?E.
                                           E IN prob_events p /\
                                           E SUBSET R n /\
                                           real_le (mu E)
                                           (real_neg
                                           (real_inv
                                           (real_of_num (k + 1))))) +
                                  1)))) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,19,21;
                ((?n' E.
                      E IN prob_events p /\
                      E SUBSET R n /\
                      real_le (mu E)
                      (real_neg (real_inv (real_of_num (n' + 1)))))
                 ==> (?E.
                          E IN prob_events p /\
                          E SUBSET R n /\
                          real_le (mu E)
                          (real_neg
                          (real_inv
                          (real_of_num ((minimal k.
                                             ?E.
                                                 E IN prob_events p /\
                                                 E SUBSET R n /\
                                                 real_le (mu E)
                                                 (real_neg
                                                 (real_inv
                                                 (real_of_num (
                                                 k + 1))))) +
                                        1))))) /\
                     (!m.
                          m <
                          (minimal k.
                               ?E.
                                   E IN prob_events p /\
                                   E SUBSET R n /\
                                   real_le (mu E)
                                   (real_neg
                                   (real_inv (real_of_num (k + 1)))))
                          ==> ~(?E.
                                    E IN prob_events p /\
                                    E SUBSET R n /\
                                    real_le (mu E)
                                    (real_neg
                                    (real_inv (real_of_num (m + 1)))))))
                ==> (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p /\
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    R n /\
                    real_le
                    (mu
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))))
                    (real_neg
                    (real_inv
                    (real_of_num ((minimal k.
                                       ?E.
                                           E IN prob_events p /\
                                           E SUBSET R n /\
                                           real_le (mu E)
                                           (real_neg
                                           (real_inv
                                           (real_of_num (k + 1))))) +
                                  1)))) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,11,14,13,16,19,20,29;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (REWRITE_RULE []
           (SPEC
              (parse_term
                 "\\k:num. ?E:A->bool. E IN prob_events (p:A prob_space) /\\\n       E SUBSET (R:num->A->bool) n /\\\n       (mu:(A->bool)->real) E <= --inv(&(k + 1))")
              MINIMAL))))),6,5,4,11,14,13,16,19,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hasneg"),6,5,4,11,14,13,16,18;
            (!n.
                 hasneg (R n)
                 ==> (@D.
                          D IN prob_events p /\
                          D SUBSET R n /\
                          real_le (mu D)
                          (real_neg
                          (real_inv
                          (real_of_num ((minimal k.
                                             ?E.
                                                 E IN prob_events p /\
                                                 E SUBSET R n /\
                                                 real_le (mu E)
                                                 (real_neg
                                                 (real_inv
                                                 (real_of_num (
                                                 k + 1))))) +
                                        1))))) IN
                     prob_events p /\
                     (@D.
                          D IN prob_events p /\
                          D SUBSET R n /\
                          real_le (mu D)
                          (real_neg
                          (real_inv
                          (real_of_num ((minimal k.
                                             ?E.
                                                 E IN prob_events p /\
                                                 E SUBSET R n /\
                                                 real_le (mu E)
                                                 (real_neg
                                                 (real_inv
                                                 (real_of_num (
                                                 k + 1))))) +
                                        1))))) SUBSET
                     R n /\
                     real_le
                     (mu
                     (@D.
                          D IN prob_events p /\
                          D SUBSET R n /\
                          real_le (mu D)
                          (real_neg
                          (real_inv
                          (real_of_num ((minimal k.
                                             ?E.
                                                 E IN prob_events p /\
                                                 E SUBSET R n /\
                                                 real_le (mu E)
                                                 (real_neg
                                                 (real_inv
                                                 (real_of_num (
                                                 k + 1))))) +
                                        1))))))
                     (real_neg
                     (real_inv
                     (real_of_num ((minimal k.
                                        ?E.
                                            E IN prob_events p /\
                                            E SUBSET R n /\
                                            real_le (mu E)
                                            (real_neg
                                            (real_inv
                                            (real_of_num (k + 1))))) +
                                   1)))))
            ==> (?B.
                     B IN prob_events p /\
                     B SUBSET A /\
                     positive_set p mu B /\
                     real_lt (real_of_num 0) (mu B)) [31]
            proof
              assume !n.
                         hasneg (R n)
                         ==> (@D.
                                  D IN prob_events p /\
                                  D SUBSET R n /\
                                  real_le (mu D)
                                  (real_neg
                                  (real_inv
                                  (real_of_num ((minimal k.
                                                     ?E.
                                                         E IN
                                                         prob_events p /\
                                                         E SUBSET R n /\
                                                         real_le (mu E)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         k +
                                                         1))))) +
                                                1))))) IN
                             prob_events p /\
                             (@D.
                                  D IN prob_events p /\
                                  D SUBSET R n /\
                                  real_le (mu D)
                                  (real_neg
                                  (real_inv
                                  (real_of_num ((minimal k.
                                                     ?E.
                                                         E IN
                                                         prob_events p /\
                                                         E SUBSET R n /\
                                                         real_le (mu E)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         k +
                                                         1))))) +
                                                1))))) SUBSET
                             R n /\
                             real_le
                             (mu
                             (@D.
                                  D IN prob_events p /\
                                  D SUBSET R n /\
                                  real_le (mu D)
                                  (real_neg
                                  (real_inv
                                  (real_of_num ((minimal k.
                                                     ?E.
                                                         E IN
                                                         prob_events p /\
                                                         E SUBSET R n /\
                                                         real_le (mu E)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         k +
                                                         1))))) +
                                                1))))))
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1)))) [32];
              R 0 IN prob_events p /\ R 0 SUBSET A [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),6,5,4,11,14,13,16,32;
              !n.
                  R n IN prob_events p /\ R n SUBSET A
                  ==> R (SUC n) IN prob_events p /\ R (SUC n) SUBSET A [34]
              proof
                let n be num;
                assume R n IN prob_events p /\ R n SUBSET A [35];
                (?k C.
                     C IN prob_events p /\
                     C SUBSET R n /\
                     real_le (mu C)
                     (real_neg (real_inv (real_of_num (k + 1)))))
                ==> R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p /\
                    R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    A [36]
                proof
                  assume ?k C.
                             C IN prob_events p /\
                             C SUBSET R n /\
                             real_le (mu C)
                             (real_neg
                             (real_inv (real_of_num (k + 1)))) [37];
                  hasneg (R n) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hasneg"),6,5,4,11,14,13,16,32,35,37,37;
                  hasneg (R n)
                  ==> R n DIFF
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) IN
                      prob_events p /\
                      R n DIFF
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) SUBSET
                      A [39]
                  proof
                    assume hasneg (R n) [40];
                    R n IN prob_events p /\
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p [41]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,11,14,13,16,32,35,37,40;
                    R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) IN
                    prob_events p [42]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_IN_EVENTS),6,5,4,11,14,13,16,32,35,37,40,41;
                    R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    R n [43]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,13,16,32,35,37,40;
                    R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    R n /\
                    R n SUBSET A [44]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,35,37,40,43;
                    ?t.
                        R n DIFF
                        (@D.
                             D IN prob_events p /\
                             D SUBSET R n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1))))) SUBSET
                        t /\
                        t SUBSET A [45]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(R:num->A->bool) n")),6,5,4,11,14,13,16,32,35,37,40,44;
                    R n DIFF
                    (@D.
                         D IN prob_events p /\
                         D SUBSET R n /\
                         real_le (mu D)
                         (real_neg
                         (real_inv
                         (real_of_num ((minimal k.
                                            ?E.
                                                E IN prob_events p /\
                                                E SUBSET R n /\
                                                real_le (mu E)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1))))) +
                                       1))))) SUBSET
                    A [46]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,11,14,13,16,32,35,37,40,45;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,13,16,32,35,37,40,42,46;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "hasneg((R:num->A->bool) n):bool") ASSUME_TAC),6,5,4,11,14,13,16,32,35,37,38,39;
                ~(?k C.
                      C IN prob_events p /\
                      C SUBSET R n /\
                      real_le (mu C)
                      (real_neg (real_inv (real_of_num (k + 1)))))
                ==> R n IN prob_events p /\ R n SUBSET A [47]
                proof
                  assume ~(?k C.
                               C IN prob_events p /\
                               C SUBSET R n /\
                               real_le (mu C)
                               (real_neg
                               (real_inv (real_of_num (k + 1))))) [48];
                qed by ACCEPT_TAC,35;
                (if ?k C.
                        C IN prob_events p /\
                        C SUBSET R n /\
                        real_le (mu C)
                        (real_neg (real_inv (real_of_num (k + 1))))
                 then R n DIFF
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1)))))
                 else R n) IN
                prob_events p /\
                (if ?k C.
                        C IN prob_events p /\
                        C SUBSET R n /\
                        real_le (mu C)
                        (real_neg (real_inv (real_of_num (k + 1))))
                 then R n DIFF
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1)))))
                 else R n) SUBSET
                A [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,11,14,13,16,32,35,36,47;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,35,49;
              !n. R n IN prob_events p /\ R n SUBSET A [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),6,5,4,11,14,13,16,32,33,34;
              (!n. R n IN prob_events p /\ R n SUBSET A)
              ==> (?B.
                       B IN prob_events p /\
                       B SUBSET A /\
                       positive_set p mu B /\
                       real_lt (real_of_num 0) (mu B)) [51]
              proof
                assume !n. R n IN prob_events p /\ R n SUBSET A [52];
                !n. R (SUC n) SUBSET R n [53]
                proof
                  let n be num;
                  (?k C.
                       C IN prob_events p /\
                       C SUBSET R n /\
                       real_le (mu C)
                       (real_neg (real_inv (real_of_num (k + 1)))))
                  ==> R n DIFF
                      (@D.
                           D IN prob_events p /\
                           D SUBSET R n /\
                           real_le (mu D)
                           (real_neg
                           (real_inv
                           (real_of_num ((minimal k.
                                              ?E.
                                                  E IN prob_events p /\
                                                  E SUBSET R n /\
                                                  real_le (mu E)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))) +
                                         1))))) SUBSET
                      R n [54]
                  proof
                    assume ?k C.
                               C IN prob_events p /\
                               C SUBSET R n /\
                               real_le (mu C)
                               (real_neg
                               (real_inv (real_of_num (k + 1)))) [55];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,13,16,32,52,55;
                  ~(?k C.
                        C IN prob_events p /\
                        C SUBSET R n /\
                        real_le (mu C)
                        (real_neg (real_inv (real_of_num (k + 1)))))
                  ==> R n SUBSET R n [56]
                  proof
                    assume ~(?k C.
                                 C IN prob_events p /\
                                 C SUBSET R n /\
                                 real_le (mu C)
                                 (real_neg
                                 (real_inv (real_of_num (k + 1))))) [57];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SUBSET_REFL]),6,5,4,11,14,13,16,32,52,57;
                  (if ?k C.
                          C IN prob_events p /\
                          C SUBSET R n /\
                          real_le (mu C)
                          (real_neg (real_inv (real_of_num (k + 1))))
                   then R n DIFF
                        (@D.
                             D IN prob_events p /\
                             D SUBSET R n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET R n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1)))))
                   else R n) SUBSET
                  R n [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,11,14,13,16,32,52,54,56;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,58;
                (!n. R (SUC n) SUBSET R n)
                ==> (?B.
                         B IN prob_events p /\
                         B SUBSET A /\
                         positive_set p mu B /\
                         real_lt (real_of_num 0) (mu B)) [59]
                proof
                  assume !n. R (SUC n) SUBSET R n [60];
                  !m n. m <= n ==> R n SUBSET R m [61]
                  proof
                    let m be num;
                    m = 0 ==> R 0 SUBSET R m [62]
                    proof
                      assume m = 0 [63];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),6,5,4,11,14,13,16,32,52,60,63;
                    m <= 0 ==> R 0 SUBSET R m [64]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE]),6,5,4,11,14,13,16,32,52,60,62;
                    !n.
                        (m <= n ==> R n SUBSET R m)
                        ==> m <= SUC n
                        ==> R (SUC n) SUBSET R m [65]
                    proof
                      let n be num;
                      assume m <= n ==> R n SUBSET R m [66];
                      m = SUC n ==> R (SUC n) SUBSET R m [67]
                      proof
                        assume m = SUC n [68];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),6,5,4,11,14,13,16,32,52,60,66,68;
                      m <= n ==> R (SUC n) SUBSET R m [69]
                      proof
                        assume m <= n [70];
                        R (SUC n) SUBSET R n /\ R n SUBSET R m [71]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),6,5,4,11,14,13,16,32,52,60,66,70;
                        ?t. R (SUC n) SUBSET t /\ t SUBSET R m [72]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(R:num->A->bool) n")),6,5,4,11,14,13,16,32,52,60,66,70,71;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,11,14,13,16,32,52,60,66,70,72;
                      m = SUC n \/ m <= n ==> R (SUC n) SUBSET R m [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,66,67,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE]),6,5,4,11,14,13,16,32,52,60,66,73;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),6,5,4,11,14,13,16,32,52,60,64,65;
                  (!m n. m <= n ==> R n SUBSET R m)
                  ==> (?B.
                           B IN prob_events p /\
                           B SUBSET A /\
                           positive_set p mu B /\
                           real_lt (real_of_num 0) (mu B)) [74]
                  proof
                    assume !m n. m <= n ==> R n SUBSET R m [75];
                    !C.
                        (\n. R n DIFF R (SUC n)) = C
                        ==> (?B.
                                 B IN prob_events p /\
                                 B SUBSET A /\
                                 positive_set p mu B /\
                                 real_lt (real_of_num 0) (mu B)) [76]
                    proof
                      let C be num->A->bool;
                      assume (\n. R n DIFF R (SUC n)) = C [77];
                      !n. C n IN prob_events p [78]
                      proof
                        let n be num;
                        R n IN prob_events p /\
                        R (SUC n) IN prob_events p [79]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,11,14,13,16,32,52,60,75,77;
                        R n DIFF R (SUC n) IN prob_events p [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_IN_EVENTS),6,5,4,11,14,13,16,32,52,60,75,77,79;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,80;
                      (!n. C n IN prob_events p)
                      ==> (?B.
                               B IN prob_events p /\
                               B SUBSET A /\
                               positive_set p mu B /\
                               real_lt (real_of_num 0) (mu B)) [81]
                      proof
                        assume !n. C n IN prob_events p [82];
                        !i j. ~(i = j) ==> DISJOINT (C i) (C j) [83]
                        proof
                          let i j be num;
                          ~(i = j) ==> DISJOINT (C i) (C j) [84]
                          proof
                            assume ~(i = j) [85];
                            !x.
                                ~((x IN R i /\ ~(x IN R (SUC i))) /\
                                  x IN R j /\
                                  ~(x IN R (SUC j))) [86]
                            proof
                              let x be A;
                              x IN R j
                              ==> x IN R i
                              ==> x IN R (SUC i) \/ x IN R (SUC j) [87]
                              proof
                                assume x IN R j [88];
                                assume x IN R i [89];
                                i < j
                                ==> x IN R (SUC i) \/ x IN R (SUC j) [90]
                                proof
                                  assume i < j [91];
                                  SUC i <= j [92]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,91;
                                  R j SUBSET R (SUC i)
                                  ==> x IN R (SUC i) [93]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,91;
                                  (SUC i <= j ==> R j SUBSET R (SUC i))
                                  ==> x IN R (SUC i) [94]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,91,92,93;
                                  x IN R (SUC i) [95]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "SUC i"; parse_term "j:num"]))),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,91,94;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,91,95;
                                j < i \/ i = j
                                ==> x IN R (SUC i) \/ x IN R (SUC j) [96]
                                proof
                                  assume j < i \/ i = j [97];
                                  j < i
                                  ==> x IN R (SUC i) \/ x IN R (SUC j) [98]
                                  proof
                                    assume j < i [99];
                                    SUC j <= i [100]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,99;
                                    R i SUBSET R (SUC j)
                                    ==> x IN R (SUC j) [101]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,99;
                                    (SUC j <= i
                                     ==> R i SUBSET R (SUC j))
                                    ==> x IN R (SUC j) [102]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,11,14,13,16,32,52,60,77,82,85,89,88,99,100,101;
                                    x IN R (SUC j) [103]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "SUC j"; parse_term "i:num"]))),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,99,102;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,99,103;
                                  i = j
                                  ==> x IN R (SUC i) \/ x IN R (SUC j) [104]
                                  proof
                                    assume i = j [105];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,105;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,97,98,104;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISJ_CASES_TAC (SPECL [parse_term "i:num"; parse_term "j:num"] LT_CASES)),6,5,4,11,14,13,16,32,52,60,75,77,82,85,89,88,90,96;
                              x IN R i /\ x IN R j
                              ==> x IN R (SUC i) \/ x IN R (SUC j) [106]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,85,87;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [TAUT (parse_term "~((a /\\ ~b) /\\ c /\\ ~d) <=> a /\\ c ==> b \\/ d")]),6,5,4,11,14,13,16,32,52,60,75,77,82,85,106;
                            DISJOINT (R i DIFF R (SUC i))
                            (R j DIFF R (SUC j)) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; IN_DIFF; NOT_IN_EMPTY]),6,5,4,11,14,13,16,32,52,60,75,77,82,85,86;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,82,85,107;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,84;
                        (!i j. ~(i = j) ==> DISJOINT (C i) (C j))
                        ==> (?B.
                                 B IN prob_events p /\
                                 B SUBSET A /\
                                 positive_set p mu B /\
                                 real_lt (real_of_num 0) (mu B)) [108]
                        proof
                          assume !i j.
                                     ~(i = j) ==> DISJOINT (C i) (C j) [109];
                          !n. C n SUBSET A [110]
                          proof
                            let n be num;
                            R n DIFF
                            (if ?k C.
                                    C IN prob_events p /\
                                    C SUBSET R n /\
                                    real_le (mu C)
                                    (real_neg
                                    (real_inv (real_of_num (k + 1))))
                             then R n DIFF
                                  (@D.
                                       D IN prob_events p /\
                                       D SUBSET R n /\
                                       real_le (mu D)
                                       (real_neg
                                       (real_inv
                                       (real_of_num ((minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1)))))
                             else R n) SUBSET
                            R n [111]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109;
                            R n DIFF R (SUC n) SUBSET R n /\
                            R n SUBSET A [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,111;
                            ?t.
                                R n DIFF R (SUC n) SUBSET t /\
                                t SUBSET A [113]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(R:num->A->bool) n")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,112;
                            R n DIFF R (SUC n) SUBSET A [114]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,11,14,13,16,32,52,60,75,77,82,109,113;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,114;
                          (!n. C n SUBSET A)
                          ==> (?B.
                                   B IN prob_events p /\
                                   B SUBSET A /\
                                   positive_set p mu B /\
                                   real_lt (real_of_num 0) (mu B)) [115]
                          proof
                            assume !n. C n SUBSET A [116];
                            (!(A:num->A->bool).
                                 (!(n:num).
                                      (A:num->A->bool) (n:num) IN
                                      (prob_events:(A)prob_space->(A->bool)->bool)
                                      (p:(A)prob_space)) /\
                                 (!(i:num) (j:num).
                                      ~((i:num) = (j:num))
                                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                          ((A:num->A->bool) (i:num))
                                          ((A:num->A->bool) (j:num)))
                                 ==> ((\(n:num).
                                           (mu:(A->bool)->real)
                                           ((A:num->A->bool) (n:num))) real_sums
                                      (mu:(A->bool)->real)
                                      ((UNIONS:((A->bool)->bool)->A->bool)
                                      {(A:num->A->bool) (n:num) | 
                                      (n:num) IN
                                      (:num)}))
                                     ((from:num->num->bool) 0))
                            ==> (mu:(A->bool)->real) {} =
                                ((real_of_num:num->real) 0)
                            ==> ((\(n:num).
                                      (mu:(A->bool)->real)
                                      ((C:num->A->bool) (n:num))) real_sums
                                 (mu:(A->bool)->real)
                                 ((UNIONS:((A->bool)->bool)->A->bool)
                                 {(C:num->A->bool) (n:num) | (n:num) IN
                                                             (:num)}))
                                ((from:num->num->bool) 0) [117]
                            proof
                              assume !(A:num->A->bool).
                                         (!(n:num).
                                              (A:num->A->bool) (n:num) IN
                                              (prob_events:(A)prob_space->(A->bool)->bool)
                                              (p:(A)prob_space)) /\
                                         (!(i:num) (j:num).
                                              ~((i:num) = (j:num))
                                              ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                                  ((A:num->A->bool)
                                                  (i:num))
                                                  ((A:num->A->bool)
                                                  (j:num)))
                                         ==> ((\(n:num).
                                                   (mu:(A->bool)->real)
                                                   ((A:num->A->bool)
                                                   (n:num))) real_sums
                                              (mu:(A->bool)->real)
                                              ((UNIONS:((A->bool)->bool)->A->bool)
                                              {(A:num->A->bool) (n:num) | 
                                              (n:num) IN
                                              (:num)}))
                                             ((from:num->num->bool) 0) [118];
                              assume mu {} = (real_of_num 0) [119];
                              ((!(n:num).
                                    (C:num->A->bool) (n:num) IN
                                    (prob_events:(A)prob_space->(A->bool)->bool)
                                    (p:(A)prob_space)) /\
                               (!(i:num) (j:num).
                                    ~((i:num) = (j:num))
                                    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                        ((C:num->A->bool) (i:num))
                                        ((C:num->A->bool) (j:num)))
                               ==> ((\(n:num).
                                         (mu:(A->bool)->real)
                                         ((C:num->A->bool) (n:num))) real_sums
                                    (mu:(A->bool)->real)
                                    ((UNIONS:((A->bool)->bool)->A->bool)
                                    {(C:num->A->bool) (n:num) | 
                                    (n:num) IN
                                    (:num)}))
                                   ((from:num->num->bool) 0))
                              ==> ((\(n:num).
                                        (mu:(A->bool)->real)
                                        ((C:num->A->bool) (n:num))) real_sums
                                   (mu:(A->bool)->real)
                                   ((UNIONS:((A->bool)->bool)->A->bool)
                                   {(C:num->A->bool) (n:num) | 
                                   (n:num) IN
                                   (:num)}))
                                  ((from:num->num->bool) 0) [120]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,119;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "C:num->A->bool")))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,119,118,120;
                            (mu:(A->bool)->real) {} =
                            ((real_of_num:num->real) 0) /\
                            (!(A:num->A->bool).
                                 (!(n:num).
                                      (A:num->A->bool) (n:num) IN
                                      (prob_events:(A)prob_space->(A->bool)->bool)
                                      (p:(A)prob_space)) /\
                                 (!(i:num) (j:num).
                                      ~((i:num) = (j:num))
                                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                          ((A:num->A->bool) (i:num))
                                          ((A:num->A->bool) (j:num)))
                                 ==> ((\(n:num).
                                           (mu:(A->bool)->real)
                                           ((A:num->A->bool) (n:num))) real_sums
                                      (mu:(A->bool)->real)
                                      ((UNIONS:((A->bool)->bool)->A->bool)
                                      {(A:num->A->bool) (n:num) | 
                                      (n:num) IN
                                      (:num)}))
                                     ((from:num->num->bool) 0))
                            ==> ((\(n:num).
                                      (mu:(A->bool)->real)
                                      ((C:num->A->bool) (n:num))) real_sums
                                 (mu:(A->bool)->real)
                                 ((UNIONS:((A->bool)->bool)->A->bool)
                                 {(C:num->A->bool) (n:num) | (n:num) IN
                                                             (:num)}))
                                ((from:num->num->bool) 0) [121]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,117;
                            ((\(n:num).
                                  (mu:(A->bool)->real)
                                  ((C:num->A->bool) (n:num))) real_sums
                             (mu:(A->bool)->real)
                             ((UNIONS:((A->bool)->bool)->A->bool)
                             {(C:num->A->bool) (n:num) | (n:num) IN
                                                         (:num)}))
                            ((from:num->num->bool) 0) [122]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure]))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,121;
                            ((\(n:num).
                                  (mu:(A->bool)->real)
                                  ((C:num->A->bool) (n:num))) real_sums
                             (mu:(A->bool)->real)
                             ((UNIONS:((A->bool)->bool)->A->bool)
                             {(C:num->A->bool) (n:num) | (n:num) IN
                                                         (:num)}))
                            ((from:num->num->bool) 0)
                            ==> (?(B:A->bool).
                                     (B:A->bool) IN
                                     (prob_events:(A)prob_space->(A->bool)->bool)
                                     (p:(A)prob_space) /\
                                     (B:A->bool) SUBSET (A:A->bool) /\
                                     (positive_set:(A)prob_space->((A->bool)->real)->(A->bool)->bool)
                                     (p:(A)prob_space)
                                     (mu:(A->bool)->real)
                                     (B:A->bool) /\
                                     (real_lt:real->real->bool)
                                     ((real_of_num:num->real) 0)
                                     ((mu:(A->bool)->real) (B:A->bool))) [123]
                            proof
                              assume ((\(n:num).
                                           (mu:(A->bool)->real)
                                           ((C:num->A->bool) (n:num))) real_sums
                                      (mu:(A->bool)->real)
                                      ((UNIONS:((A->bool)->bool)->A->bool)
                                      {(C:num->A->bool) (n:num) | 
                                      (n:num) IN
                                      (:num)}))
                                     ((from:num->num->bool) 0) [124];
                              !(UC:A->bool).
                                  (UNIONS:((A->bool)->bool)->A->bool)
                                  {(C:num->A->bool) (n:num) | (n:num) IN
                                                              (:num)} =
                                  (UC:A->bool)
                                  ==> ((\(n:num).
                                            (mu:(A->bool)->real)
                                            ((C:num->A->bool) (n:num))) real_sums
                                       (mu:(A->bool)->real)
                                       (UC:A->bool))
                                      ((from:num->num->bool) 0)
                                  ==> (?(B:A->bool).
                                           (B:A->bool) IN
                                           (prob_events:(A)prob_space->(A->bool)->bool)
                                           (p:(A)prob_space) /\
                                           (B:A->bool) SUBSET
                                           (A:A->bool) /\
                                           (positive_set:(A)prob_space->((A->bool)->real)->(A->bool)->bool)
                                           (p:(A)prob_space)
                                           (mu:(A->bool)->real)
                                           (B:A->bool) /\
                                           (real_lt:real->real->bool)
                                           ((real_of_num:num->real) 0)
                                           ((mu:(A->bool)->real)
                                           (B:A->bool))) [125]
                              proof
                                let UC be A->bool;
                                assume UNIONS {C n | n IN (:num)} = UC [126];
                                assume ((\(n:num).
                                             (mu:(A->bool)->real)
                                             ((C:num->A->bool) (n:num))) real_sums
                                        (mu:(A->bool)->real)
                                        (UC:A->bool))
                                       ((from:num->num->bool) 0) [127];
                                {C n | n IN (:num)} SUBSET
                                prob_events p [128]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_UNIV]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,82;
                                COUNTABLE (:num) [129]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [NUM_COUNTABLE]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126;
                                COUNTABLE (IMAGE C (:num)) [130]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_IMAGE),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,129;
                                COUNTABLE {C n | n IN (:num)} [131]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,130;
                                {C n | n IN (:num)} SUBSET
                                prob_events p /\
                                COUNTABLE {C n | n IN (:num)} [132]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,128,131;
                                UNIONS {C n | n IN (:num)} IN
                                prob_events p [133]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,132;
                                UC IN prob_events p [134]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "UC"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,133;
                                UC IN prob_events p
                                ==> (?B.
                                         B IN prob_events p /\
                                         B SUBSET A /\
                                         positive_set p mu B /\
                                         real_lt (real_of_num 0) (mu B)) [135]
                                proof
                                  assume UC IN prob_events p [136];
                                  UNIONS {C n | n IN (:num)} SUBSET A [137]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_SUBSET; FORALL_IN_GSPEC; IN_UNIV]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,116;
                                  UC SUBSET A [138]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "UC"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,137;
                                  UC SUBSET A
                                  ==> (?B.
                                           B IN prob_events p /\
                                           B SUBSET A /\
                                           positive_set p mu B /\
                                           real_lt (real_of_num 0)
                                           (mu B)) [139]
                                  proof
                                    assume UC SUBSET A [140];
                                    A IN prob_events p /\
                                    UC IN prob_events p [141]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140;
                                    A DIFF UC IN prob_events p [142]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_IN_EVENTS),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,141;
                                    A DIFF UC IN prob_events p
                                    ==> (?B.
                                             B IN prob_events p /\
                                             B SUBSET A /\
                                             positive_set p mu B /\
                                             real_lt (real_of_num 0)
                                             (mu B)) [143]
                                    proof
                                      assume A DIFF UC IN prob_events p [144];
                                      A DIFF UC SUBSET A [145]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144;
                                      A DIFF UC SUBSET R 0 [146]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,145;
                                      !n.
                                          A DIFF UC SUBSET R n
                                          ==> A DIFF UC SUBSET
                                              R (SUC n) [147]
                                      proof
                                        let n be num;
                                        assume A DIFF UC SUBSET R n [148];
                                        !x.
                                            x IN A DIFF UC
                                            ==> x IN R (SUC n) [149]
                                        proof
                                          let x be A;
                                          ~(x IN UC)
                                          ==> x IN A
                                          ==> x IN R (SUC n) [150]
                                          proof
                                            assume ~(x IN UC) [151];
                                            assume x IN A [152];
                                            x IN A DIFF UC [153]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_DIFF]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,152,151;
                                            (!x.
                                                 x IN A DIFF UC
                                                 ==> x IN R n)
                                            ==> x IN R n [154]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,152,151,153;
                                            x IN R n [155]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [SUBSET]))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,151,154;
                                            x IN R n ==> x IN R (SUC n) [156]
                                            proof
                                              assume x IN R n [157];
                                              x IN R (SUC n)
                                              ==> x IN R (SUC n) [158]
                                              proof
                                                assume x IN R (SUC n) [159];
                                              qed by ACCEPT_TAC,159;
                                              ~(x IN R (SUC n))
                                              ==> x IN R (SUC n) [160]
                                              proof
                                                assume ~(x IN
                                                         R (SUC n)) [161];
                                                R n DIFF R (SUC n) =
                                                R n DIFF R (SUC n) [162]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161;
                                                C n =
                                                R n DIFF R (SUC n) [163]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,162;
                                                x IN R n DIFF R (SUC n) [164]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_DIFF]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161;
                                                x IN C n [165]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,163,164;
                                                ?n. x IN C n [166]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,165;
                                                x IN
                                                UNIONS
                                                {C n | n IN (:num)} [167]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,166;
                                                x IN UC [168]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "UC"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,167;
                                                ~(x IN UC) ==> F [169]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,157,161,168;
                                                F [170]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~((x:A) IN UC:A->bool)")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,151,157,161,169;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,151,157,161,170;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN R(SUC n):A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,151,157,158,160;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x:A) IN R(n:num)") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,152,151,155,156;
                                          x IN A /\ ~(x IN UC)
                                          ==> x IN R (SUC n) [171]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,150;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,171;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,148,149;
                                      !n. A DIFF UC SUBSET R n [172]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,146,147;
                                      (!n. A DIFF UC SUBSET R n)
                                      ==> (?B.
                                               B IN prob_events p /\
                                               B SUBSET A /\
                                               positive_set p mu B /\
                                               real_lt (real_of_num 0)
                                               (mu B)) [173]
                                      proof
                                        assume !n. A DIFF UC SUBSET R n [174];
                                        !n.
                                            real_le (mu (C n))
                                            (real_of_num 0) [175]
                                        proof
                                          let n be num;
                                          R n DIFF R (SUC n) =
                                          R n DIFF R (SUC n) [176]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174;
                                          C n = R n DIFF R (SUC n) [177]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,176;
                                          (?k C.
                                               C IN prob_events p /\
                                               C SUBSET R n /\
                                               real_le (mu C)
                                               (real_neg
                                               (real_inv
                                               (real_of_num (k + 1)))))
                                          ==> R (SUC n) =
                                              R n DIFF
                                              (@D.
                                                   D IN prob_events p /\
                                                   D SUBSET R n /\
                                                   real_le (mu D)
                                                   (real_neg
                                                   (real_inv
                                                   (real_of_num (
                                                   (minimal k.
                                                        ?E.
                                                            E IN
                                                            prob_events
                                                            p /\
                                                            E SUBSET
                                                            R n /\
                                                            real_le
                                                            (mu E)
                                                            (real_neg
                                                            (real_inv
                                                            (real_of_num (
                                                            k +
                                                            1))))) +
                                                   1)))))
                                          ==> real_le
                                              (mu (R n DIFF R (SUC n)))
                                              (real_of_num 0) [178]
                                          proof
                                            assume ?k C.
                                                       C IN
                                                       prob_events p /\
                                                       C SUBSET R n /\
                                                       real_le (mu C)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       k +
                                                       1)))) [179];
                                            R (SUC n) =
                                            R n DIFF
                                            (@D.
                                                 D IN prob_events p /\
                                                 D SUBSET R n /\
                                                 real_le (mu D)
                                                 (real_neg
                                                 (real_inv
                                                 (real_of_num (
                                                 (minimal k.
                                                      ?E.
                                                          E IN
                                                          prob_events p /\
                                                          E SUBSET R n /\
                                                          real_le
                                                          (mu E)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          k +
                                                          1))))) +
                                                 1)))))
                                            ==> real_le
                                                (mu
                                                (R n DIFF R (SUC n)))
                                                (real_of_num 0) [180]
                                            proof
                                              assume R (SUC n) =
                                                     R n DIFF
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1))))) [181];
                                              hasneg (R n) [182]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hasneg"),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,179;
                                              hasneg (R n)
                                              ==> real_le
                                                  (mu
                                                  (R n DIFF
                                                   (R n DIFF
                                                    (@D.
                                                         D IN
                                                         prob_events p /\
                                                         D SUBSET R n /\
                                                         real_le (mu D)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                         1))))))))
                                                  (real_of_num 0) [183]
                                              proof
                                                assume hasneg (R n) [184];
                                                R n DIFF
                                                (R n DIFF
                                                 (@D.
                                                      D IN
                                                      prob_events p /\
                                                      D SUBSET R n /\
                                                      real_le (mu D)
                                                      (real_neg
                                                      (real_inv
                                                      (real_of_num (
                                                      (minimal k.
                                                           ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                      1)))))) =
                                                R n INTER
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))) [185]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184;
                                                real_le
                                                (mu
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))))
                                                (real_neg
                                                (real_inv
                                                (real_of_num ((minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                              1))))
                                                ==> (@D.
                                                         D IN
                                                         prob_events p /\
                                                         D SUBSET R n /\
                                                         real_le (mu D)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                         1))))) SUBSET
                                                    R n
                                                ==> (@D.
                                                         D IN
                                                         prob_events p /\
                                                         D SUBSET R n /\
                                                         real_le (mu D)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                         1))))) IN
                                                    prob_events p
                                                ==> real_le
                                                    (mu
                                                    (R n INTER
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1)))))))
                                                    (real_of_num 0) [186]
                                                proof
                                                  assume real_le
                                                         (mu
                                                         (@D.
                                                              D IN
                                                              prob_events
                                                              p /\
                                                              D SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu D)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              (minimal k.
                                                                ?E.
                                                                E IN
                                                                prob_events
                                                                p /\
                                                                E SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu E)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                k +
                                                                1))))) +
                                                              1))))))
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         (minimal k.
                                                              ?E.
                                                                E IN
                                                                prob_events
                                                                p /\
                                                                E SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu E)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                k +
                                                                1))))) +
                                                         1)))) [187];
                                                  assume (@D.
                                                              D IN
                                                              prob_events
                                                              p /\
                                                              D SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu D)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              (minimal k.
                                                                ?E.
                                                                E IN
                                                                prob_events
                                                                p /\
                                                                E SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu E)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                k +
                                                                1))))) +
                                                              1))))) SUBSET
                                                         R n [188];
                                                  assume (@D.
                                                              D IN
                                                              prob_events
                                                              p /\
                                                              D SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu D)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              (minimal k.
                                                                ?E.
                                                                E IN
                                                                prob_events
                                                                p /\
                                                                E SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu E)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                k +
                                                                1))))) +
                                                              1))))) IN
                                                         prob_events p [189];
                                                  R n INTER
                                                  (@D.
                                                       D IN
                                                       prob_events p /\
                                                       D SUBSET R n /\
                                                       real_le (mu D)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       (minimal k.
                                                            ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                       1))))) =
                                                  (@D.
                                                       D IN
                                                       prob_events p /\
                                                       D SUBSET R n /\
                                                       real_le (mu D)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       (minimal k.
                                                            ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                       1))))) [190]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,187;
                                                  0 <
                                                  (minimal k.
                                                       ?E.
                                                           E IN
                                                           prob_events
                                                           p /\
                                                           E SUBSET R n /\
                                                           real_le
                                                           (mu E)
                                                           (real_neg
                                                           (real_inv
                                                           (real_of_num (
                                                           k +
                                                           1))))) +
                                                  1 [191]
                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188;
                                                  real_lt
                                                  (real_of_num 0)
                                                  (real_of_num (
                                                  (minimal k.
                                                       ?E.
                                                           E IN
                                                           prob_events
                                                           p /\
                                                           E SUBSET R n /\
                                                           real_le
                                                           (mu E)
                                                           (real_neg
                                                           (real_inv
                                                           (real_of_num (
                                                           k +
                                                           1))))) +
                                                  1)) [192]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT]),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,191;
                                                  real_lt
                                                  (real_of_num 0)
                                                  (real_inv
                                                  (real_of_num (
                                                  (minimal k.
                                                       ?E.
                                                           E IN
                                                           prob_events
                                                           p /\
                                                           E SUBSET R n /\
                                                           real_le
                                                           (mu E)
                                                           (real_neg
                                                           (real_inv
                                                           (real_of_num (
                                                           k +
                                                           1))))) +
                                                  1))) [193]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,192;
                                                  real_le
                                                  (mu
                                                  (@D.
                                                       D IN
                                                       prob_events p /\
                                                       D SUBSET R n /\
                                                       real_le (mu D)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       (minimal k.
                                                            ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                       1))))))
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  (minimal k.
                                                       ?E.
                                                           E IN
                                                           prob_events
                                                           p /\
                                                           E SUBSET R n /\
                                                           real_le
                                                           (mu E)
                                                           (real_neg
                                                           (real_inv
                                                           (real_of_num (
                                                           k +
                                                           1))))) +
                                                  1))))
                                                  ==> real_le
                                                      (mu
                                                      (@D.
                                                           D IN
                                                           prob_events
                                                           p /\
                                                           D SUBSET R n /\
                                                           real_le
                                                           (mu D)
                                                           (real_neg
                                                           (real_inv
                                                           (real_of_num (
                                                           (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                           1))))))
                                                      (real_of_num 0) [194]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 < y ==> x <= --y ==> x <= &0"))),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,193;
                                                  real_le
                                                  (mu
                                                  (@D.
                                                       D IN
                                                       prob_events p /\
                                                       D SUBSET R n /\
                                                       real_le (mu D)
                                                       (real_neg
                                                       (real_inv
                                                       (real_of_num (
                                                       (minimal k.
                                                            ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                       1))))))
                                                  (real_of_num 0) [195]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MP_TAC),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,187,194;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(R:num->A->bool) n INTER (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n        (mu:(A->bool)->real) D <= --inv(&((minimal)\n          (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                mu E <= --inv(&(k + 1))) + 1))) =\n       (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n        mu D <= --inv(&((minimal)\n          (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                mu E <= --inv(&(k + 1))) + 1)))")
  SUBST1_TAC),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,189,188,187,190,195;
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))) IN
                                                prob_events p /\
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))) SUBSET
                                                R n /\
                                                real_le
                                                (mu
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))))
                                                (real_neg
                                                (real_inv
                                                (real_of_num ((minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                              1))))
                                                ==> real_le
                                                    (mu
                                                    (R n INTER
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1)))))))
                                                    (real_of_num 0) [196]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,186;
                                                (hasneg (R n)
                                                 ==> (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1))))) IN
                                                     prob_events p /\
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1))))) SUBSET
                                                     R n /\
                                                     real_le
                                                     (mu
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1))))))
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1)))))
                                                ==> real_le
                                                    (mu
                                                    (R n INTER
                                                     (@D.
                                                          D IN
                                                          prob_events p /\
                                                          D SUBSET R n /\
                                                          real_le
                                                          (mu D)
                                                          (real_neg
                                                          (real_inv
                                                          (real_of_num (
                                                          (minimal k.
                                                              ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                          1)))))))
                                                    (real_of_num 0) [197]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,196;
                                                real_le
                                                (mu
                                                (R n INTER
                                                 (@D.
                                                      D IN
                                                      prob_events p /\
                                                      D SUBSET R n /\
                                                      real_le (mu D)
                                                      (real_neg
                                                      (real_inv
                                                      (real_of_num (
                                                      (minimal k.
                                                           ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                      1)))))))
                                                (real_of_num 0) [198]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           (can
              (find_term
                 (fun t -> (is_var t) && ((fst (dest_var t)) = "hasneg")))
              (concl th))
             && (is_forall (concl th)))))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,197;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(R:num->A->bool) n DIFF (R n DIFF (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n        (mu:(A->bool)->real) D <= --inv(&((minimal)\n          (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                mu E <= --inv(&(k + 1))) + 1)))) =\n       R n INTER (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n        mu D <= --inv(&((minimal)\n          (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                mu E <= --inv(&(k + 1))) + 1)))")
  SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,184,185,198;
                                              real_le
                                              (mu
                                              (R n DIFF
                                               (R n DIFF
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1))))))))
                                              (real_of_num 0) [199]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "hasneg((R:num->A->bool) n):bool") ASSUME_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,182,183;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,181,199;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,179,180;
                                          ~(?k C.
                                                C IN prob_events p /\
                                                C SUBSET R n /\
                                                real_le (mu C)
                                                (real_neg
                                                (real_inv
                                                (real_of_num (k + 1)))))
                                          ==> R (SUC n) = R n
                                          ==> real_le
                                              (mu (R n DIFF R (SUC n)))
                                              (real_of_num 0) [200]
                                          proof
                                            assume ~(?k C.
                                                         C IN
                                                         prob_events p /\
                                                         C SUBSET R n /\
                                                         real_le (mu C)
                                                         (real_neg
                                                         (real_inv
                                                         (real_of_num (
                                                         k +
                                                         1))))) [201];
                                            R (SUC n) = R n
                                            ==> real_le
                                                (mu
                                                (R n DIFF R (SUC n)))
                                                (real_of_num 0) [202]
                                            proof
                                              assume R (SUC n) = R n [203];
                                              R n DIFF R n = {} [204]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201;
                                              (mu:(A->bool)->real) {} =
                                              ((real_of_num:num->real) 0) /\
                                              (!(A:num->A->bool).
                                                   (!(n:num).
                                                        (A:num->A->bool)
                                                        (n:num) IN
                                                        (prob_events:(A)prob_space->(A->bool)->bool)
                                                        (p:(A)prob_space)) /\
                                                   (!(i:num) (j:num).
                                                        ~((i:num) =
                                                          (j:num))
                                                        ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                                            ((A:num->A->bool)
                                                            (i:num))
                                                            ((A:num->A->bool)
                                                            (j:num)))
                                                   ==> ((\(n:num).
                                                             (mu:(A->bool)->real)
                                                             ((A:num->A->bool)
                                                             (n:num))) real_sums
                                                        (mu:(A->bool)->real)
                                                        ((UNIONS:((A->bool)->bool)->A->bool)
                                                        {(A:num->A->bool)
                                                         (n:num) | 
                                                        (n:num) IN
                                                        (:num)}))
                                                       ((from:num->num->bool)
                                                       0))
                                              ==> (real_le:real->real->bool)
                                                  ((real_of_num:num->real) 0)
                                                  ((real_of_num:num->real) 0) [205]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201;
                                              (mu:(A->bool)->real) {} =
                                              ((real_of_num:num->real) 0) /\
                                              (!(A:num->A->bool).
                                                   (!(n:num).
                                                        (A:num->A->bool)
                                                        (n:num) IN
                                                        (prob_events:(A)prob_space->(A->bool)->bool)
                                                        (p:(A)prob_space)) /\
                                                   (!(i:num) (j:num).
                                                        ~((i:num) =
                                                          (j:num))
                                                        ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                                                            ((A:num->A->bool)
                                                            (i:num))
                                                            ((A:num->A->bool)
                                                            (j:num)))
                                                   ==> ((\(n:num).
                                                             (mu:(A->bool)->real)
                                                             ((A:num->A->bool)
                                                             (n:num))) real_sums
                                                        (mu:(A->bool)->real)
                                                        ((UNIONS:((A->bool)->bool)->A->bool)
                                                        {(A:num->A->bool)
                                                         (n:num) | 
                                                        (n:num) IN
                                                        (:num)}))
                                                       ((from:num->num->bool)
                                                       0))
                                              ==> (real_le:real->real->bool)
                                                  ((mu:(A->bool)->real)
                                                  {})
                                                  ((real_of_num:num->real) 0) [206]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201,205;
                                              real_le (mu {})
                                              (real_of_num 0) [207]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure]))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201,206;
                                              real_le
                                              (mu (R n DIFF R n))
                                              (real_of_num 0) [208]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(R:num->A->bool) n DIFF R n = {}:A->bool")
  SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201,204,207;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201,203,208;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,201,202;
                                          R (SUC n) =
                                          (if ?k C.
                                                  C IN prob_events p /\
                                                  C SUBSET R n /\
                                                  real_le (mu C)
                                                  (real_neg
                                                  (real_inv
                                                  (real_of_num (
                                                  k + 1))))
                                           then R n DIFF
                                                (@D.
                                                     D IN prob_events p /\
                                                     D SUBSET R n /\
                                                     real_le (mu D)
                                                     (real_neg
                                                     (real_inv
                                                     (real_of_num (
                                                     (minimal k.
                                                          ?E.
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              k +
                                                              1))))) +
                                                     1)))))
                                           else R n)
                                          ==> real_le
                                              (mu (R n DIFF R (SUC n)))
                                              (real_of_num 0) [209]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,178,200;
                                          real_le
                                          (mu (R n DIFF R (SUC n)))
                                          (real_of_num 0) [210]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           (is_forall (concl th)) && (is_eq (snd (dest_forall (concl th)))))))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,209;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,177,210;
                                        (!n.
                                             real_le (mu (C n))
                                             (real_of_num 0))
                                        ==> (?B.
                                                 B IN prob_events p /\
                                                 B SUBSET A /\
                                                 positive_set p mu B /\
                                                 real_lt
                                                 (real_of_num 0)
                                                 (mu B)) [211]
                                        proof
                                          assume !n.
                                                     real_le (mu (C n))
                                                     (real_of_num 0) [212];
                                          (((\(n:num).
                                                 (mu:(A->bool)->real)
                                                 ((C:num->A->bool)
                                                 (n:num))) real_sums
                                            (mu:(A->bool)->real)
                                            (UC:A->bool))
                                           ((from:num->num->bool) 0) /\
                                           ((\(n:num).
                                                 ((real_of_num:num->real) 0)) real_sums
                                            ((real_of_num:num->real) 0))
                                           ((from:num->num->bool) 0) /\
                                           (!(i:num).
                                                (i:num) IN
                                                (from:num->num->bool) 0
                                                ==> (real_le:real->real->bool)
                                                    ((\(n:num).
                                                          (mu:(A->bool)->real)
                                                          ((C:num->A->bool)
                                                          (n:num)))
                                                    (i:num))
                                                    ((\(n:num).
                                                          ((real_of_num:num->real) 0))
                                                    (i:num)))
                                           ==> (real_le:real->real->bool)
                                               ((mu:(A->bool)->real)
                                               (UC:A->bool))
                                               ((real_of_num:num->real) 0))
                                          ==> (real_le:real->real->bool)
                                              ((mu:(A->bool)->real)
                                              (UC:A->bool))
                                              ((real_of_num:num->real) 0) [213]
                                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_SERIES_0])),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212;
                                          real_le (mu UC)
                                          (real_of_num 0) [214]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\n:num. (mu:(A->bool)->real)((C:num->A->bool) n)";
     parse_term "\\n:num. &0:real";
     parse_term "from 0";
     parse_term "(mu:(A->bool)->real)(UC:A->bool)";
     parse_term "&0:real"] REAL_SERIES_LE)),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,213;
                                          real_le (mu UC)
                                          (real_of_num 0)
                                          ==> (?B.
                                                   B IN prob_events p /\
                                                   B SUBSET A /\
                                                   positive_set p mu B /\
                                                   real_lt
                                                   (real_of_num 0)
                                                   (mu B)) [215]
                                          proof
                                            assume real_le (mu UC)
                                                   (real_of_num 0) [216];
                                            (signed_measure p mu /\
                                             A IN prob_events p /\
                                             UC IN prob_events p /\
                                             UC SUBSET A
                                             ==> mu (A DIFF UC) =
                                                 real_sub (mu A)
                                                 (mu UC))
                                            ==> mu (A DIFF UC) =
                                                real_sub (mu A) (mu UC) [217]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216;
                                            mu (A DIFF UC) =
                                            real_sub (mu A) (mu UC) [218]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "mu:(A->bool)->real";
     parse_term "A:A->bool";
     parse_term "UC:A->bool"] SIGNED_MEASURE_DIFF)),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,217;
                                            mu (A DIFF UC) =
                                            real_sub (mu A) (mu UC)
                                            ==> (?B.
                                                     B IN prob_events p /\
                                                     B SUBSET A /\
                                                     positive_set p mu
                                                     B /\
                                                     real_lt
                                                     (real_of_num 0)
                                                     (mu B)) [219]
                                            proof
                                              assume mu (A DIFF UC) =
                                                     real_sub (mu A)
                                                     (mu UC) [220];
                                              !E.
                                                  E IN prob_events p /\
                                                  E SUBSET A DIFF UC
                                                  ==> real_le
                                                      (real_of_num 0)
                                                      (mu E) [221]
                                              proof
                                                let E be A->bool;
                                                E SUBSET A DIFF UC
                                                ==> E IN prob_events p
                                                ==> real_le
                                                    (real_of_num 0)
                                                    (mu E) [222]
                                                proof
                                                  assume E SUBSET
                                                         A DIFF UC [223];
                                                  assume E IN
                                                         prob_events p [224];
                                                  real_lt (mu E)
                                                  (real_of_num 0)
                                                  ==> F [225]
                                                  proof
                                                    assume real_lt
                                                           (mu E)
                                                           (real_of_num 0) [226];
                                                    !n. E SUBSET R n [227]
                                                    proof
                                                      let n be num;
                                                      E SUBSET
                                                      A DIFF UC /\
                                                      A DIFF UC SUBSET
                                                      R n [228]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226;
                                                      ?t.
                                                          E SUBSET t /\
                                                          t SUBSET R n [229]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A DIFF UC:A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,228;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,229;
                                                    (!n. E SUBSET R n)
                                                    ==> F [230]
                                                    proof
                                                      assume !n.
                                                                 E SUBSET
                                                                 R n [231];
                                                      real_lt
                                                      (real_of_num 0)
                                                      (real_neg (mu E)) [232]
                                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231;
                                                      !m.
                                                          real_lt
                                                          (real_inv
                                                          (real_of_num m))
                                                          (real_neg
                                                          (mu E))
                                                          ==> real_lt
                                                              (real_of_num 0)
                                                              (real_inv
                                                              (real_of_num m))
                                                          ==> ~(m = 0)
                                                          ==> F [233]
                                                      proof
                                                        let m be num;
                                                        assume real_lt
                                                               (real_inv
                                                               (real_of_num m))
                                                               (real_neg
                                                               (mu E)) [234];
                                                        assume real_lt
                                                               (real_of_num 0)
                                                               (real_inv
                                                               (real_of_num m)) [235];
                                                        assume ~(m = 0) [236];
                                                        real_le (mu E)
                                                        (real_neg
                                                        (real_inv
                                                        (real_of_num m))) [237]
                                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234;
                                                        real_le (mu E)
                                                        (real_neg
                                                        (real_inv
                                                        (real_of_num m)))
                                                        ==> F [238]
                                                        proof
                                                          assume real_le
                                                                 (mu E)
                                                                 (real_neg
                                                                 (real_inv
                                                                 (real_of_num m))) [239];
                                                          !n.
                                                              hasneg
                                                              (R n) [240]
                                                          proof
                                                            let n be num;
                                                            real_add
                                                            (real_sub
                                                             (real_of_num m)
                                                            (real_of_num 1))
                                                            (real_of_num 1) =
                                                            (real_of_num m) [241]
                                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239;
                                                            (real_of_num (
                                                            m - 1 +
                                                            1)) =
                                                            (real_of_num m) [242]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUB;
  ARITH_RULE (parse_term "~(m = 0) ==> 1 <= m")]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,241;
                                                            real_le
                                                            (mu E)
                                                            (real_neg
                                                            (real_inv
                                                            (real_of_num (
                                                            m - 1 +
                                                            1)))) [243]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&(m - 1 + 1) = &m") SUBST1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,242,239;
                                                            E IN
                                                            prob_events
                                                            p /\
                                                            E SUBSET
                                                            R n /\
                                                            real_le
                                                            (mu E)
                                                            (real_neg
                                                            (real_inv
                                                            (real_of_num (
                                                            m - 1 +
                                                            1)))) [244]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,243;
                                                            ?C.
                                                                C IN
                                                                prob_events
                                                                p /\
                                                                C SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu C)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                m - 1 +
                                                                1)))) [245]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,244;
                                                            ?k C.
                                                                C IN
                                                                prob_events
                                                                p /\
                                                                C SUBSET
                                                                R n /\
                                                                real_le
                                                                (mu C)
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num (
                                                                k +
                                                                1)))) [246]
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m - 1")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,245;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hasneg"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,246;
                                                          (!n.
                                                               hasneg
                                                               (R n))
                                                          ==> F [247]
                                                          proof
                                                            assume !n.
                                                                     hasneg
                                                                     (R
                                                                     n) [248];
                                                            !n.
                                                                (minimal k.
                                                                  ?D.
                                                                  D IN
                                                                  prob_events
                                                                  p /\
                                                                  D SUBSET
                                                                  R n /\
                                                                  real_le
                                                                  (mu
                                                                  D)
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num (
                                                                  k +
                                                                  1))))) <=
                                                                m - 1 [249]
                                                            proof
                                                              let n be num;
                                                              real_add
                                                              (real_sub
                                                               (real_of_num m)
                                                              (real_of_num 1))
                                                              (real_of_num 1) =
                                                              (real_of_num m) [250]
                                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248;
                                                              (real_of_num (
                                                              m - 1 +
                                                              1)) =
                                                              (real_of_num m) [251]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUB;
  ARITH_RULE (parse_term "~(m = 0) ==> 1 <= m")]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,250;
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              m - 1 +
                                                              1)))) [252]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&(m - 1 + 1) = &m") SUBST1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,251,239;
                                                              E IN
                                                              prob_events
                                                              p /\
                                                              E SUBSET
                                                              R n /\
                                                              real_le
                                                              (mu E)
                                                              (real_neg
                                                              (real_inv
                                                              (real_of_num (
                                                              m - 1 +
                                                              1)))) [253]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,252;
                                                              ?D.
                                                                  D IN
                                                                  prob_events
                                                                  p /\
                                                                  D SUBSET
                                                                  R n /\
                                                                  real_le
                                                                  (mu
                                                                  D)
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num (
                                                                  m - 1 +
                                                                  1)))) [254]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "E:A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,253;
                                                              ?n' D.
                                                                  D IN
                                                                  prob_events
                                                                  p /\
                                                                  D SUBSET
                                                                  R n /\
                                                                  real_le
                                                                  (mu
                                                                  D)
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num (
                                                                  n' +
                                                                  1)))) [255]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m - 1")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,254;
                                                              !D.
                                                                  (!m.
                                                                   m <
                                                                   (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1)))))
                                                                   ==> ~
                                                                   (?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   m +
                                                                   1))))))
                                                                  ==> 
                                                                  real_le
                                                                  (mu
                                                                  D)
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num (
                                                                  (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) +
                                                                  1))))
                                                                  ==> 
                                                                  D SUBSET
                                                                  R n
                                                                  ==> 
                                                                  D IN
                                                                  prob_events
                                                                  p
                                                                  ==> 
                                                                  (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) <=
                                                                  m - 1 [256]
                                                              proof
                                                                let D be A->bool;
                                                                assume !m.
                                                                       m <
                                                                       (minimal k.
                                                                       ?D.
                                                                       D IN prob_events p /\
                                                                       D SUBSET R n /\
                                                                       real_le (mu D) (real_neg (real_inv (real_of_num (k + 1)))))
                                                                       ==> ~(?D.
                                                                       D IN prob_events p /\
                                                                       D SUBSET R n /\
                                                                       real_le (mu D) (real_neg (real_inv (real_of_num (m + 1))))) [257];
                                                                assume real_le (mu D)
                                                                       (real_neg
                                                                       (real_inv
                                                                       (real_of_num ((minimal k.
                                                                       ?D.
                                                                       D IN prob_events p /\
                                                                       D SUBSET R n /\
                                                                       real_le (mu D)
                                                                       (real_neg (real_inv (real_of_num (k + 1))))) +
                                                                       1)))) [258];
                                                                assume D SUBSET R n [259];
                                                                assume D IN prob_events p [260];
                                                                m - 1 <
                                                                (minimal k.
                                                                    ?D.
                                                                    D IN
                                                                    prob_events
                                                                    p /\
                                                                    D SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    D)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1)))))
                                                                ==> F [261]
                                                                proof
                                                                  assume m - 1 <
                                                                         (minimal k.
                                                                              ?D.
                                                                                  D IN prob_events p /\
                                                                                  D SUBSET R n /\
                                                                                  real_le (mu D) (real_neg (real_inv (real_of_num (k + 1))))) [262];
                                                                  (m -
                                                                   1 <
                                                                   (minimal k.
                                                                     ?D.
                                                                     D IN
                                                                     prob_events
                                                                     p /\
                                                                     D SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     D)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     k +
                                                                     1)))))
                                                                   ==> ~
                                                                   (?D.
                                                                     D IN
                                                                     prob_events
                                                                     p /\
                                                                     D SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     D)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     m -
                                                                     1 +
                                                                     1))))))
                                                                  ==> F [263]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,260,259,258,262,254;
                                                                qed
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m - 1")))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,260,259,258,257,262,263;
                                                                ~(m - 1 <
                                                                  (minimal k.
                                                                    ?D.
                                                                    D IN
                                                                    prob_events
                                                                    p /\
                                                                    D SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    D)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1)))))) [264]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,260,259,258,257,261;
                                                              qed
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LT]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,260,259,258,257,264;
                                                              (?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) +
                                                                   1))))) /\
                                                              (!m.
                                                                   m <
                                                                   (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1)))))
                                                                   ==> ~
                                                                   (?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   m +
                                                                   1))))))
                                                              ==> (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) <=
                                                                  m - 1 [265]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,256;
                                                              ((?n' D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   n' +
                                                                   1)))))
                                                               ==> (?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) +
                                                                   1))))) /\
                                                                   (!m.
                                                                   m <
                                                                   (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1)))))
                                                                   ==> ~
                                                                   (?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   m +
                                                                   1)))))))
                                                              ==> (minimal k.
                                                                   ?D.
                                                                   D IN
                                                                   prob_events
                                                                   p /\
                                                                   D SUBSET
                                                                   R n /\
                                                                   real_le
                                                                   (mu
                                                                   D)
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num (
                                                                   k +
                                                                   1))))) <=
                                                                  m - 1 [266]
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,255,265;
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (REWRITE_RULE []
           (SPEC
              (parse_term
                 "\\k:num. ?D:A->bool. D IN prob_events (p:A prob_space) /\\\n       D SUBSET (R:num->A->bool) n /\\\n       (mu:(A->bool)->real) D <= --inv(&(k + 1))")
              MINIMAL))))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,266;
                                                            (!n.
                                                                 (minimal k.
                                                                  ?D.
                                                                  D IN
                                                                  prob_events
                                                                  p /\
                                                                  D SUBSET
                                                                  R n /\
                                                                  real_le
                                                                  (mu
                                                                  D)
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num (
                                                                  k +
                                                                  1))))) <=
                                                                 m - 1)
                                                            ==> F [267]
                                                            proof
                                                              assume !n.
                                                                     (minimal k.
                                                                     ?D.
                                                                     D IN prob_events p /\
                                                                     D SUBSET R n /\
                                                                     real_le (mu D) (real_neg (real_inv (real_of_num (k + 1))))) <=
                                                                     m - 1 [268];
                                                              !n.
                                                                  real_le
                                                                  (mu
                                                                  (C n))
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num m))) [269]
                                                              proof
                                                                let n be num;
                                                                R n DIFF
                                                                R
                                                                (SUC n) =
                                                                R n DIFF
                                                                R
                                                                (SUC n) [270]
                                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268;
                                                                C n =
                                                                R n DIFF
                                                                R
                                                                (SUC n) [271]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "C"),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,270;
                                                                (?k C.
                                                                    C IN
                                                                    prob_events
                                                                    p /\
                                                                    C SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    C)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1)))))
                                                                ==> (?k C.
                                                                    C IN
                                                                    prob_events
                                                                    p /\
                                                                    C SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    C)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1))))) [272]
                                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268;
                                                                hasneg
                                                                (R n)
                                                                ==> (?k C.
                                                                    C IN
                                                                    prob_events
                                                                    p /\
                                                                    C SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    C)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1))))) [273]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "hasneg"),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,272;
                                                                ?k C.
                                                                    C IN
                                                                    prob_events
                                                                    p /\
                                                                    C SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    C)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1)))) [274]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           can
             (find_term
                (fun t -> (is_var t) && ((fst (dest_var t)) = "hasneg")))
             (concl th))))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,273;
                                                                R
                                                                (SUC n) =
                                                                R n DIFF
                                                                (@D.
                                                                    D IN
                                                                    prob_events
                                                                    p /\
                                                                    D SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    D)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                    ?E.
                                                                    E IN
                                                                    prob_events
                                                                    p /\
                                                                    E SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    E)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1))))) +
                                                                    1)))))
                                                                ==> real_le
                                                                    (mu
                                                                    (R
                                                                    n DIFF
                                                                    R
                                                                    (SUC
                                                                    n)))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num m))) [275]
                                                                proof
                                                                  assume R (SUC n) =
                                                                         R n DIFF
                                                                         (@D.
                                                                              D IN prob_events p /\
                                                                              D SUBSET R n /\
                                                                              real_le (mu D)
                                                                              (real_neg
                                                                              (real_inv
                                                                              (real_of_num ((minimal k.
                                                                                                 ?E.
                                                                                                     E IN prob_events p /\
                                                                                                     E SUBSET R n /\
                                                                                                     real_le (mu E)
                                                                                                     (real_neg (real_inv (real_of_num (k + 1))))) +
                                                                                            1))))) [276];
                                                                  hasneg
                                                                  (R n)
                                                                  ==> 
                                                                  real_le
                                                                  (mu
                                                                  (R n DIFF
                                                                   (R n DIFF
                                                                    (@D.
                                                                     D IN
                                                                     prob_events
                                                                     p /\
                                                                     D SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     D)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     (minimal k.
                                                                     ?E.
                                                                     E IN
                                                                     prob_events
                                                                     p /\
                                                                     E SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     E)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     k +
                                                                     1))))) +
                                                                     1))))))))
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num m))) [277]
                                                                  proof
                                                                    assume hasneg (R n) [278];
                                                                    R n DIFF
                                                                    (R
                                                                     n DIFF
                                                                     (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1)))))) =
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))) [279]
                                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278;
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))) IN
                                                                    prob_events
                                                                    p /\
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))) SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))))
                                                                    ==> 
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)))) [280]
                                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278;
                                                                    (hasneg
                                                                     (R
                                                                     n)
                                                                     ==> 
                                                                     (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))) IN
                                                                     prob_events
                                                                     p /\
                                                                     (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))) SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                     1)))))
                                                                    ==> 
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)))) [281]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,16,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,280;
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)))) [282]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           (can
              (find_term
                 (fun t -> (is_var t) && ((fst (dest_var t)) = "hasneg")))
              (concl th))
             && (is_forall (concl th)))))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,281;
                                                                    0 <
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1 [283]
                                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278;
                                                                    real_lt
                                                                    (real_of_num 0)
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)) [284]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT]),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,283;
                                                                    ~(m =
                                                                      0)
                                                                    ==> 
                                                                    (minimal k.
                                                                      ?D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) <=
                                                                    m -
                                                                    1
                                                                    ==> 
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1 <=
                                                                    m [285]
                                                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,235,234,239,278;
                                                                    (minimal k.
                                                                      ?D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) <=
                                                                    m -
                                                                    1
                                                                    ==> 
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1 <=
                                                                    m [286]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(m = 0)")),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,278,285;
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1 <=
                                                                    m [287]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           can
             (find_term
                (fun t -> (is_const t) && ((fst (dest_const t)) = "minimal")))
             (concl th))))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,286;
                                                                    real_le
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))
                                                                    (real_of_num m) [288]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,287;
                                                                    real_lt
                                                                    (real_of_num 0)
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)) /\
                                                                    real_le
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))
                                                                    (real_of_num m) [289]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,284,288;
                                                                    real_le
                                                                    (real_inv
                                                                    (real_of_num m))
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))) [290]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,289;
                                                                    real_le
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num m))) [291]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_NEG2]),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,290;
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1)))) /\
                                                                    real_le
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                    1))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num m))) [292]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,282,291;
                                                                    ?y.
                                                                      real_le
                                                                      (mu
                                                                      (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                      y /\
                                                                      real_le
                                                                      y
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num m))) [293]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "--inv(&((minimal)\n     (\\k. ?E:A->bool. E IN prob_events (p:A prob_space) /\\ E SUBSET\n       (R:num->A->bool) n /\\\n       (mu:(A->bool)->real) E <= --inv(&(k + 1))) + 1))")),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,292;
                                                                    real_le
                                                                    (mu
                                                                    (@D.
                                                                      D IN
                                                                      prob_events
                                                                      p /\
                                                                      D SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      D)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      (minimal k.
                                                                      ?E.
                                                                      E IN
                                                                      prob_events
                                                                      p /\
                                                                      E SUBSET
                                                                      R
                                                                      n /\
                                                                      real_le
                                                                      (mu
                                                                      E)
                                                                      (real_neg
                                                                      (real_inv
                                                                      (real_of_num (
                                                                      k +
                                                                      1))))) +
                                                                      1))))))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num m))) [294]
                                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,293;
                                                                  qed
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(R:num->A->bool) n DIFF (R n DIFF (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n       (mu:(A->bool)->real) D <= --inv(&((minimal)\n         (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n               mu E <= --inv(&(k + 1))) + 1)))) =\n      (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n       mu D <= --inv(&((minimal)\n         (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n               mu E <= --inv(&(k + 1))) + 1)))")
  SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,268,278,279,294;
                                                                  real_le
                                                                  (mu
                                                                  (R n DIFF
                                                                   (R n DIFF
                                                                    (@D.
                                                                     D IN
                                                                     prob_events
                                                                     p /\
                                                                     D SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     D)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     (minimal k.
                                                                     ?E.
                                                                     E IN
                                                                     prob_events
                                                                     p /\
                                                                     E SUBSET
                                                                     R
                                                                     n /\
                                                                     real_le
                                                                     (mu
                                                                     E)
                                                                     (real_neg
                                                                     (real_inv
                                                                     (real_of_num (
                                                                     k +
                                                                     1))))) +
                                                                     1))))))))
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num m))) [295]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           (can
              (find_term
                 (fun t -> (is_var t) && ((fst (dest_var t)) = "hasneg")))
              (concl th))
             && (is_forall (concl th)))))),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,277;
                                                                qed
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,276,295;
                                                                R
                                                                (SUC n) =
                                                                (if ?k C.
                                                                    C IN
                                                                    prob_events
                                                                    p /\
                                                                    C SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    C)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1))))
                                                                 then 
                                                                R n DIFF
                                                                (@D.
                                                                    D IN
                                                                    prob_events
                                                                    p /\
                                                                    D SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    D)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    (minimal k.
                                                                    ?E.
                                                                    E IN
                                                                    prob_events
                                                                    p /\
                                                                    E SUBSET
                                                                    R n /\
                                                                    real_le
                                                                    (mu
                                                                    E)
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num (
                                                                    k +
                                                                    1))))) +
                                                                    1)))))
                                                                 else 
                                                                R
                                                                n)
                                                                ==> real_le
                                                                    (mu
                                                                    (R
                                                                    n DIFF
                                                                    R
                                                                    (SUC
                                                                    n)))
                                                                    (real_neg
                                                                    (real_inv
                                                                    (real_of_num m))) [296]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\\\n      C SUBSET (R:num->A->bool) n /\\\n      (mu:(A->bool)->real) C <= --inv(&(k + 1))")
  (fun th -> REWRITE_TAC [th])),6,5,4,11,14,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,274,275;
                                                                real_le
                                                                (mu
                                                                (R n DIFF
                                                                 R
                                                                 (SUC
                                                                 n)))
                                                                (real_neg
                                                                (real_inv
                                                                (real_of_num m))) [297]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num")))
     (check
        (fun th ->
           (is_forall (concl th)) && (is_eq (snd (dest_forall (concl th)))))))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,296;
                                                              qed
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,271,297;
                                                              (!n.
                                                                   real_le
                                                                   (mu
                                                                   (C
                                                                   n))
                                                                   (real_neg
                                                                   (real_inv
                                                                   (real_of_num m))))
                                                              ==> F [298]
                                                              proof
                                                                assume !n. real_le (mu (C n)) (real_neg (real_inv (real_of_num m))) [299];
                                                                ?(l:real) 
                                                                    (n:num).
                                                                    ((\(n:num).
                                                                    (mu:(A->bool)->real)
                                                                    (
                                                                    (C:num->A->bool)
                                                                    (n:num))) real_sums
                                                                    (l:real))
                                                                    (
                                                                    (from:num->num->bool)
                                                                    (n:num)) [300]
                                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299;
                                                                ((\n.
                                                                    mu
                                                                    (C
                                                                    n)) --->
                                                                 (real_of_num 0))
                                                                sequentially [301]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_SERIES_TERMS_TOZERO),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,300;
                                                                !N.
                                                                    (N <=
                                                                    N
                                                                    ==> 
                                                                    real_lt
                                                                    (real_abs
                                                                    (
                                                                    real_sub
                                                                    (mu
                                                                    (C
                                                                    N))
                                                                    (real_of_num 0)))
                                                                    (real_inv
                                                                    (real_of_num m)))
                                                                    ==> F [302]
                                                                proof
                                                                  let N be num;
                                                                  real_le
                                                                  (mu
                                                                  (C N))
                                                                  (real_neg
                                                                  (real_inv
                                                                  (real_of_num m)))
                                                                  ==> ~
                                                                  real_lt
                                                                  (real_abs
                                                                  (real_sub
                                                                   (mu
                                                                   (C
                                                                   N))
                                                                  (real_of_num 0)))
                                                                  (real_inv
                                                                  (real_of_num m)) [303]
                                                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268;
                                                                  ~real_lt
                                                                   (real_abs
                                                                   (real_sub
                                                                    (mu
                                                                    (C
                                                                    N))
                                                                   (real_of_num 0)))
                                                                   (real_inv
                                                                   (real_of_num m)) [304]
                                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "N:num")))
     (check
        (fun th ->
           can
             (find_term (fun t -> (is_var t) && ((fst (dest_var t)) = "m")))
             (concl th))))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,303;
                                                                qed
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_REFL]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,304;
                                                                ~(?N.
                                                                    !n.
                                                                    N <=
                                                                    n
                                                                    ==> 
                                                                    real_lt
                                                                    (real_abs
                                                                    (
                                                                    real_sub
                                                                    (mu
                                                                    (C
                                                                    n))
                                                                    (real_of_num 0)))
                                                                    (real_inv
                                                                    (real_of_num m))) [305]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "N:num")
     ((o) MP_TAC (SPEC (parse_term "N:num"))))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,302;
                                                                (real_lt
                                                                 (real_of_num 0)
                                                                 (real_inv
                                                                 (real_of_num m))
                                                                 ==> 
                                                                 (?N.
                                                                    !n.
                                                                    N <=
                                                                    n
                                                                    ==> 
                                                                    real_lt
                                                                    (real_abs
                                                                    (
                                                                    real_sub
                                                                    (mu
                                                                    (C
                                                                    n))
                                                                    (real_of_num 0)))
                                                                    (real_inv
                                                                    (real_of_num m))))
                                                                ==> F [306]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,305;
                                                                ~(!e.
                                                                    real_lt
                                                                    (real_of_num 0)
                                                                    e
                                                                    ==> 
                                                                    (?N.
                                                                    !n.
                                                                    N <=
                                                                    n
                                                                    ==> 
                                                                    real_lt
                                                                    (real_abs
                                                                    (
                                                                    real_sub
                                                                    (mu
                                                                    (C
                                                                    n))
                                                                    (real_of_num 0)))
                                                                    e)) [307]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "inv(&m)")))),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,306;
                                                                ((\n.
                                                                    mu
                                                                    (C
                                                                    n)) --->
                                                                 (real_of_num 0))
                                                                sequentially
                                                                ==> F [308]
                                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REALLIM_SEQUENTIALLY]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,307;
                                                              qed
                                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((\\n:num. (mu:(A->bool)->real)((C:num->A->bool) n)) ---> &0)\n                sequentially")
  MP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,299,301,308;
                                                            qed
                                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n:num. (mu:(A->bool)->real)((C:num->A->bool) n) <= --inv(&m)")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,268,269,298;
                                                          qed
                                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. (minimal)(\\k. ?D:A->bool. D IN prob_events (p:A prob_space) /\\\n       D SUBSET (R:num->A->bool) n /\\\n       (mu:(A->bool)->real) D <= --inv(&(k + 1))) <= m - 1")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,248,249,267;
                                                        qed
                                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. hasneg((R:num->A->bool) n):bool")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,239,240,247;
                                                      qed
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real) E <= --inv(&m)") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,236,235,234,237,238;
                                                      (?n.
                                                           ~(n = 0) /\
                                                           real_lt
                                                           (real_of_num 0)
                                                           (real_inv
                                                           (real_of_num n)) /\
                                                           real_lt
                                                           (real_inv
                                                           (real_of_num n))
                                                           (real_neg
                                                           (mu E)))
                                                      ==> F [309]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,233;
                                                      real_lt
                                                      (real_of_num 0)
                                                      (real_neg (mu E))
                                                      ==> F [310]
                                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,309;
                                                    qed
                                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < --((mu:(A->bool)->real) E)") MP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,231,232,310;
                                                  qed
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (E:A->bool) SUBSET (R:num->A->bool) n")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,226,227,230;
                                                  ~real_lt (mu E)
                                                   (real_of_num 0) [311]
                                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,225;
                                                qed
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,224,223,311;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,222;
                                              !B.
                                                  B IN prob_events p /\
                                                  B SUBSET A DIFF UC
                                                  ==> real_le
                                                      (real_of_num 0)
                                                      (mu B) [312]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "E:A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,221;
                                              A DIFF UC IN
                                              prob_events p /\
                                              (!B.
                                                   B IN prob_events p /\
                                                   B SUBSET A DIFF UC
                                                   ==> real_le
                                                       (real_of_num 0)
                                                       (mu B)) [313]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,312;
                                              positive_set p mu
                                              (A DIFF UC) [314]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [positive_set]),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,313;
                                              real_lt (real_of_num 0)
                                              (real_sub (mu A) (mu UC)) [315]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220;
                                              positive_set p mu
                                              (A DIFF UC) /\
                                              real_lt (real_of_num 0)
                                              (real_sub (mu A) (mu UC)) [316]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,314,315;
                                              A DIFF UC SUBSET A /\
                                              positive_set p mu
                                              (A DIFF UC) /\
                                              real_lt (real_of_num 0)
                                              (real_sub (mu A) (mu UC)) [317]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,145,316;
                                              A DIFF UC IN
                                              prob_events p /\
                                              A DIFF UC SUBSET A /\
                                              positive_set p mu
                                              (A DIFF UC) /\
                                              real_lt (real_of_num 0)
                                              (mu (A DIFF UC)) [318]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,317;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A DIFF UC:A->bool")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,220,318;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(mu:(A->bool)->real)(A DIFF UC:A->bool) = mu(A:A->bool) - mu(UC:A->bool)")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,216,218,219;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real) UC <= &0") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,212,214,215;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n:num. (mu:(A->bool)->real)((C:num->A->bool) n) <= &0")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,174,175,211;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. A DIFF UC SUBSET (R:num->A->bool) n")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,144,172,173;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "A DIFF UC IN prob_events (p:A prob_space)")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,140,142,143;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "UC SUBSET A:A->bool") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,136,138,139;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(UC:A->bool) IN prob_events p") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,127,126,134,135;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "UC = UNIONS {(C:num->A->bool) n | n IN (:num)}")),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,124,125;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((\\n. (mu:(A->bool)->real)((C:num->A->bool) n))\n      real_sums mu(UNIONS {C n | n IN (:num)})) (from 0)")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,116,122,123;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (C:num->A->bool) n SUBSET A") ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,109,110,115;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!i j:num. ~(i = j) ==> DISJOINT ((C:num->A->bool) i) (C j)")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,82,83,108;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (C:num->A->bool) n IN prob_events p")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,75,77,78,81;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "C = \\n:num. (R:num->A->bool) n DIFF R(SUC n)")),6,5,4,11,14,13,16,32,52,60,75,76;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!m n:num. m <= n ==> (R:num->A->bool) n SUBSET R m")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,60,61,74;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. (R:num->A->bool)(SUC n) SUBSET R n")
  ASSUME_TAC),6,5,4,11,14,13,16,32,52,53,59;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n:num. (R:num->A->bool) n IN prob_events p /\\ R n SUBSET A")
  ASSUME_TAC),6,5,4,11,14,13,16,32,50,51;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. (hasneg:(A->bool)->bool)((R:num->A->bool) n)\n     ==> (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n           (mu:(A->bool)->real) D <= --inv(&((minimal)\n             (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                   mu E <= --inv(&(k + 1))) + 1)))\n         IN prob_events p /\\\n         (@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n           mu D <= --inv(&((minimal)\n             (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                   mu E <= --inv(&(k + 1))) + 1)))\n         SUBSET R n /\\\n         mu(@D:A->bool. D IN prob_events p /\\ D SUBSET R n /\\\n              mu D <= --inv(&((minimal)\n                (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                      mu E <= --inv(&(k + 1))) + 1)))\n         <= --inv(&((minimal)\n              (\\k. ?E:A->bool. E IN prob_events p /\\ E SUBSET R n /\\\n                    mu E <= --inv(&(k + 1))) + 1))")
  ASSUME_TAC),6,5,4,11,14,13,16,17,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "hasneg = \\S:A->bool.\n       ?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\\\n       C SUBSET S /\\ (mu:(A->bool)->real) C <= --inv(&(k + 1))")),6,5,4,11,14,13,15;
        (?fn.
             fn 0 = A /\
             (!n.
                  fn (SUC n) =
                  (if ?k C.
                          C IN prob_events p /\
                          C SUBSET fn n /\
                          real_le (mu C)
                          (real_neg (real_inv (real_of_num (k + 1))))
                   then fn n DIFF
                        (@D.
                             D IN prob_events p /\
                             D SUBSET fn n /\
                             real_le (mu D)
                             (real_neg
                             (real_inv
                             (real_of_num ((minimal k.
                                                ?E.
                                                    E IN prob_events p /\
                                                    E SUBSET fn n /\
                                                    real_le (mu E)
                                                    (real_neg
                                                    (real_inv
                                                    (real_of_num (
                                                    k + 1))))) +
                                           1)))))
                   else fn n)))
        ==> (?B.
                 B IN prob_events p /\
                 B SUBSET A /\
                 positive_set p mu B /\
                 real_lt (real_of_num 0) (mu B)) [319]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "R:num->A->bool") STRIP_ASSUME_TAC)),6,5,4,11,12;
        (?fn.
             fn 0 = A /\
             (!n.
                  fn (SUC n) =
                  (\S n.
                       if ?k C.
                              C IN prob_events p /\
                              C SUBSET S /\
                              real_le (mu C)
                              (real_neg
                              (real_inv (real_of_num (k + 1))))
                       then S DIFF
                            (@D.
                                 D IN prob_events p /\
                                 D SUBSET S /\
                                 real_le (mu D)
                                 (real_neg
                                 (real_inv
                                 (real_of_num ((minimal k.
                                                    ?E.
                                                        E IN
                                                        prob_events p /\
                                                        E SUBSET S /\
                                                        real_le (mu E)
                                                        (real_neg
                                                        (real_inv
                                                        (real_of_num (
                                                        k +
                                                        1))))) +
                                               1)))))
                       else S)
                  (fn n)
                  n))
        ==> (?B.
                 B IN prob_events p /\
                 B SUBSET A /\
                 positive_set p mu B /\
                 real_lt (real_of_num 0) (mu B)) [320]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),6,5,4,11,319;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "A:A->bool";
     parse_term
       "\\(S:A->bool) (n:num).\n       if (?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\\\n           C SUBSET S /\\ (mu:(A->bool)->real) C <= --inv(&(k + 1)))\n       then S DIFF (@D:A->bool. D IN prob_events p /\\ D SUBSET S /\\\n                    mu D <= --inv(&((minimal)\n                      (\\k:num. ?E:A->bool. E IN prob_events p /\\\n                               E SUBSET S /\\ mu E <= --inv(&(k + 1))) + 1)))\n       else S"]
     num_RECURSION)),6,5,4,11,320;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "positive_set (p:A prob_space) mu (A:A->bool)")),6,5,4,7,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Phase 3: Hahn decomposition theorem                                    *)
(* ---------------------------------------------------------------------- *)

(* The measure of any positive set is bounded above *)
let SUP_POSITIVE_MEASURE_BOUNDED = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu
     ==> ?B. !E:A->bool. positive_set p mu E ==> mu E <= B`,
  ("@binding:Probability/measure.ml:1627:4:SUP_POSITIVE_MEASURE_BOUNDED:0", {miz|!(p:(A)prob_space) mu. (signed_measure p mu
==> (exists B. forall E. positive_set p mu E ==> mu E <= B))
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  assume signed_measure p mu [hyp];
  ~(exists B. forall E. positive_set p mu E ==> mu E <= B) ==> false [sufficient]
  proof
    assume ~(exists B. forall E. positive_set p mu E ==> mu E <= B) [hyp2];
    forall B. exists E. positive_set p mu E /\ B < mu E [fact] by REWRITE_RULE [NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE], hyp2;
    forall n. exists E. positive_set p mu E /\ &n < mu E [fact2] by ASM_MESON_TAC [], hyp, fact;
    exists E. forall n. positive_set p mu (E n) /\ &n < mu (E n) [fact3] by REWRITE_RULE [SKOLEM_THM], fact2;
    (exists E. forall n. positive_set p mu (E n) /\ &n < mu (E n))
    ==> false [sufficient2]
    proof
      assume exists E. forall n. positive_set p mu (E n) /\ &n < mu (E n) [given];
      consider E such that forall n. positive_set p mu (E n) /\ &n < mu (E n) [given_fact] by MESON_TAC, given;
      set P = UNIONS {E n | n IN (:num)} [definition];
      UNIONS {E n | n IN (:num)} = P [fold] by SYM, definition;
      positive_set p mu P [fact4]
      proof
        signed_measure p mu /\ (forall n. positive_set p mu (E n)) [sufficient11] by ASM_MESON_TAC [], hyp, fact, given_fact, fold;
        positive_set p mu (UNIONS {E n | n IN (:num)}) [sufficient10] by MATCH_MP_TAC POSITIVE_SET_COUNTABLE_UNION, sufficient11;
      qed by EXPAND_TAC "P", hyp, fact, given_fact, fold, sufficient10;
      forall n. mu (E n) <= mu P [fact5]
      proof
        let n be num;
        signed_measure p mu /\
        positive_set p mu P /\
        E n IN prob_events p /\
        E n SUBSET P [first]
        proof
          E n IN prob_events p /\ E n SUBSET P [sufficient8]
          proof
            thus E n IN prob_events p by ASM_MESON_TAC [positive_set], hyp, fact, given_fact, fold, fact4;
            thus E n SUBSET P
            proof
              E n SUBSET UNIONS {E n | n IN (:num)} [sufficient9] by (REWRITE_TAC [SUBSET; UNIONS_GSPEC; IN_UNIV; IN_ELIM_THM] THEN MESON_TAC []), hyp, fact, given_fact, fold, fact4;
            qed by EXPAND_TAC "P", hyp, fact, given_fact, fold, fact4, sufficient9;
          end;
        qed by ASM_REWRITE_TAC [], hyp, fact, given_fact, fold, fact4, sufficient8;
        &0 <= mu (E n) /\ mu (E n) <= mu P ==> mu (E n) <= mu P [second] by REAL_ARITH_TAC, hyp, fact, given_fact, fold, fact4;
        (signed_measure p mu /\
         positive_set p mu P /\
         E n IN prob_events p /\
         E n SUBSET P
         ==> &0 <= mu (E n) /\ mu (E n) <= mu P)
        ==> mu (E n) <= mu P [sufficient7] by ANTS_TAC, hyp, fact, given_fact, fold, fact4, first, second;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `mu:(A->bool)->real`;
           `P:A->bool`;
           `(E:num->A->bool) n`] POSITIVE_SET_MONOTONE), hyp, fact, given_fact, fold, fact4, sufficient7;
      forall n. &n < mu P [fact6]
      proof
        let n be num;
        exists y. &n < y /\ y <= mu P [sufficient6]
        proof
          take mu (E n);
          thus &n < mu (E n) by ASM_MESON_TAC [], hyp, fact, given_fact, fold, fact4, fact5;
          thus mu (E n) <= mu P by ASM_MESON_TAC [], hyp, fact, given_fact, fold, fact4, fact5;
        end;
      qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient6;
      (exists n. mu P <= &n) ==> false [sufficient3]
      proof
        assume exists n. mu P <= &n [given2];
        consider N such that mu P <= &N [given_fact2] by MESON_TAC, given2;
        &N < mu P [fact7] by SPEC `N:num`, fact6;
        mu P <= &N ==> &N < mu P ==> false [sufficient5] by REAL_ARITH_TAC, hyp, fact, given_fact, fold, fact4, fact5;
        &N < mu P ==> false [sufficient4] by MATCH_MP_TAC, sufficient5, given_fact2;
      qed by MATCH_MP_TAC, sufficient4, fact7;
    qed by MP_TAC (SPEC `(mu:(A->bool)->real)(P:A->bool)` REAL_ARCH_SIMPLE), hyp, fact, given_fact, fold, fact4, fact5, fact6, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact3;
qed by MATCH_MP_TAC (TAUT `(~p ==> F) ==> p`), sufficient;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Hahn decomposition: prob_carrier = P UNION N, P positive, N negative   *)
(* ---------------------------------------------------------------------- *)

let HAHN_DECOMPOSITION = Miz3_inline.prove
 (`!p:A prob_space mu.
     signed_measure p mu
     ==> ?P N. positive_set p mu P /\ negative_set p mu N /\
               DISJOINT P N /\ P UNION N = prob_carrier p`,
  ("@binding:Probability/measure.ml:1678:4:HAHN_DECOMPOSITION:0", {miz|!(p :(A)prob_space) mu.
    signed_measure (p :(A)prob_space) mu
    ==> (?P N.
             positive_set (p :(A)prob_space) mu P /\
             negative_set (p :(A)prob_space) mu N /\
             DISJOINT P N /\
             P UNION N = prob_carrier (p :(A)prob_space)) [1]
proof
  !mu (p :(A)prob_space).
      signed_measure (p :(A)prob_space) mu
      ==> (?P N.
               positive_set (p :(A)prob_space) mu P /\
               negative_set (p :(A)prob_space) mu N /\
               DISJOINT P N /\
               P UNION N = prob_carrier (p :(A)prob_space)) [2]
  proof
    let mu be (A->bool)->real;
    let p be (A)prob_space;
    assume signed_measure p mu [3];
    !s.
    sup {mu E | E | positive_set p mu E} = s
    ==> (?P N.
       positive_set p mu P /\
       negative_set p mu N /\
       DISJOINT P N /\
       P UNION N = prob_carrier p) [4]
    proof
      let s be real;
      assume sup {mu E | E | positive_set p mu E} = s [5];
      positive_set p mu {} /\ (real_of_num 0) = mu {} [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POSITIVE_SET_EMPTY; SIGNED_MEASURE_EMPTY]),3,5;
      ?E. positive_set p mu E /\ (real_of_num 0) = mu E [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),3,5,6;
      ?x E. positive_set p mu E /\ x = mu E [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&0")),3,5,7;
      ~({mu E | E | positive_set p mu E} = {}) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]),3,5,8;
      ~({mu E | E | positive_set p mu E} = {})
      ==> (?P N.
               positive_set p mu P /\
               negative_set p mu N /\
               DISJOINT P N /\
               P UNION N = prob_carrier p) [10]
      proof
        assume ~({mu E | E | positive_set p mu E} = {}) [11];
        !B.
            (!E. positive_set p mu E ==> real_le (mu E) B)
            ==> (?B.
                     !x.
                         x IN {mu E | E | positive_set p mu E}
                         ==> real_le x B) [12]
        proof
          let B be real;
          assume !E. positive_set p mu E ==> real_le (mu E) B [13];
          !x. (?E. positive_set p mu E /\ x = mu E) ==> real_le x B [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,13;
          !x. x IN {mu E | E | positive_set p mu E} ==> real_le x B [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,5,11,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "B:real")),3,5,11,13,15;
        (?B. !E. positive_set p mu E ==> real_le (mu E) B)
        ==> (?B.
                 !x.
                     x IN {mu E | E | positive_set p mu E}
                     ==> real_le x B) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "B:real"))),3,5,11,12;
        (signed_measure p mu
         ==> (?B. !E. positive_set p mu E ==> real_le (mu E) B))
        ==> (?B.
                 !x.
                     x IN {mu E | E | positive_set p mu E}
                     ==> real_le x B) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,11,16;
        ?B. !x. x IN {mu E | E | positive_set p mu E} ==> real_le x B [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:A prob_space"; parse_term "mu:(A->bool)->real"]
     SUP_POSITIVE_MEASURE_BOUNDED)),3,5,11,17;
        (?B. !x. x IN {mu E | E | positive_set p mu E} ==> real_le x B)
        ==> (?P N.
                 positive_set p mu P /\
                 negative_set p mu N /\
                 DISJOINT P N /\
                 P UNION N = prob_carrier p) [19]
        proof
          assume ?B.
                     !x.
                         x IN {mu E | E | positive_set p mu E}
                         ==> real_le x B [20];
          !E. positive_set p mu E ==> real_le (mu E) s [21]
          proof
            let E be A->bool;
            positive_set p mu E ==> real_le (mu E) s [22]
            proof
              assume positive_set p mu E [23];
              ?b.
                  !x.
                      x IN {mu E | E | positive_set p mu E}
                      ==> real_le x b [24] by ACCEPT_TAC,20;
              ?E'. positive_set p mu E' /\ mu E = mu E' [25]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,23;
              mu E IN {mu E | E | positive_set p mu E} [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,5,11,20,23,25;
              (?b.
                   !x.
                       x IN {mu E | E | positive_set p mu E}
                       ==> real_le x b) /\
              mu E IN {mu E | E | positive_set p mu E} [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,11,20,23,24,26;
              real_le (mu E) (sup {mu E | E | positive_set p mu E}) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM] ELEMENT_LE_SUP)),3,5,11,20,23,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "s"),3,5,11,20,23,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),3,5,11,20,22;
          (!E. positive_set p mu E ==> real_le (mu E) s)
          ==> (?P N.
                   positive_set p mu P /\
                   negative_set p mu N /\
                   DISJOINT P N /\
                   P UNION N = prob_carrier p) [29]
          proof
            assume !E. positive_set p mu E ==> real_le (mu E) s [30];
            real_le (real_of_num 0) s [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [POSITIVE_SET_EMPTY; SIGNED_MEASURE_EMPTY; REAL_LE_TRANS; REAL_LE_REFL]),3,5,11,20,30;
            real_le (real_of_num 0) s
            ==> (?P N.
                     positive_set p mu P /\
                     negative_set p mu N /\
                     DISJOINT P N /\
                     P UNION N = prob_carrier p) [32]
            proof
              assume real_le (real_of_num 0) s [33];
              !n.
                  ?E.
                      positive_set p mu E /\
                      real_lt
                      (real_sub s (real_inv (real_of_num (n + 1))))
                      (mu E) [34]
              proof
                let n be num;
                0 < n + 1 [35]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),3,5,11,20,30,33;
                real_lt (real_of_num 0) (real_of_num (n + 1)) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT]),3,5,11,20,30,33,35;
                real_lt (real_of_num 0)
                (real_inv (real_of_num (n + 1))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV),3,5,11,20,30,33,36;
                real_lt (real_sub s (real_inv (real_of_num (n + 1)))) s [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "s - x < s <=> &0 < x")]),3,5,11,20,30,33,37;
                (?x.
                     (?E. positive_set p mu E /\ x = mu E) /\
                     real_lt
                     (real_sub s (real_inv (real_of_num (n + 1))))
                     x)
                ==> (?E.
                         positive_set p mu E /\
                         real_lt
                         (real_sub s (real_inv (real_of_num (n + 1))))
                         (mu E)) [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,30,33;
                (?x.
                     x IN {mu E | E | positive_set p mu E} /\
                     real_lt
                     (real_sub s (real_inv (real_of_num (n + 1))))
                     x)
                ==> (?E.
                         positive_set p mu E /\
                         real_lt
                         (real_sub s (real_inv (real_of_num (n + 1))))
                         (mu E)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,5,11,20,30,33,39;
                (real_lt (real_sub s (real_inv (real_of_num (n + 1))))
                 s
                 ==> (?x.
                          x IN {mu E | E | positive_set p mu E} /\
                          real_lt
                          (real_sub s (real_inv (real_of_num (n + 1))))
                          x))
                ==> (?E.
                         positive_set p mu E /\
                         real_lt
                         (real_sub s (real_inv (real_of_num (n + 1))))
                         (mu E)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,5,11,20,30,33,38,40;
                (~({mu E | E | positive_set p mu E} = {}) /\
                 (?b.
                      !x.
                          x IN {mu E | E | positive_set p mu E}
                          ==> real_le x b) /\
                 real_lt (real_sub s (real_inv (real_of_num (n + 1))))
                 (sup {mu E | E | positive_set p mu E})
                 ==> (?x.
                          x IN {mu E | E | positive_set p mu E} /\
                          real_lt
                          (real_sub s (real_inv (real_of_num (n + 1))))
                          x))
                ==> (?E.
                         positive_set p mu E /\
                         real_lt
                         (real_sub s (real_inv (real_of_num (n + 1))))
                         (mu E)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,11,20,30,33,41;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "{mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}";
     parse_term "s - inv(&(n + 1))"] SUP_APPROACH)),3,5,11,20,30,33,42;
              !E.
                  (!n.
                       positive_set p mu (E n) /\
                       real_lt
                       (real_sub s (real_inv (real_of_num (n + 1))))
                       (mu (E n)))
                  ==> (?P N.
                           positive_set p mu P /\
                           negative_set p mu N /\
                           DISJOINT P N /\
                           P UNION N = prob_carrier p) [43]
              proof
                let E be num->A->bool;
                (!n.
                     positive_set p mu (E n) /\
                     real_lt
                     (real_sub s (real_inv (real_of_num (n + 1))))
                     (mu (E n)))
                ==> (?P N.
                         positive_set p mu P /\
                         negative_set p mu N /\
                         DISJOINT P N /\
                         P UNION N = prob_carrier p) [44]
                proof
                  assume !n.
                             positive_set p mu (E n) /\
                             real_lt
                             (real_sub s
                             (real_inv (real_of_num (n + 1))))
                             (mu (E n)) [45];
                  !Pn.
                      (\n. UNIONS (IMAGE E (0..n))) = Pn
                      ==> (?P N.
                               positive_set p mu P /\
                               negative_set p mu N /\
                               DISJOINT P N /\
                               P UNION N = prob_carrier p) [46]
                  proof
                    let Pn be num->A->bool;
                    assume (\n. UNIONS (IMAGE E (0..n))) = Pn [47];
                    positive_set p mu (E 0) [48]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,30,33,45,47;
                    positive_set p mu (UNIONS {E 0}) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_1]),3,5,11,20,30,33,45,47,48;
                    positive_set p mu (UNIONS (IMAGE E (0..0))) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMSEG_SING; IMAGE_CLAUSES]),3,5,11,20,30,33,45,47,49;
                    positive_set p mu (Pn 0) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Pn"),3,5,11,20,30,33,45,47,50;
                    !n.
                        positive_set p mu (Pn n)
                        ==> positive_set p mu (Pn (SUC n)) [52]
                    proof
                      let n be num;
                      assume positive_set p mu (Pn n) [53];
                      UNIONS (IMAGE E (0..n)) = UNIONS (IMAGE E (0..n)) [54]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,5,11,20,30,33,45,47,53;
                      UNIONS (IMAGE E (0..n)) = Pn n [55]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Pn"),3,5,11,20,30,33,45,47,53,54;
                      signed_measure p mu /\
                      positive_set p mu (E (SUC n)) /\
                      positive_set p mu (Pn n) [56]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,30,33,45,47,53;
                      signed_measure p mu /\
                      positive_set p mu (E (SUC n)) /\
                      positive_set p mu (UNIONS (IMAGE E (0..n))) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "UNIONS(IMAGE (E:num->A->bool) (0..n)) = (Pn:num->A->bool) n")
  SUBST1_TAC),3,5,11,20,30,33,45,47,53,55,56;
                      positive_set p mu
                      (E (SUC n) UNION UNIONS (IMAGE E (0..n))) [58]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POSITIVE_SET_UNION),3,5,11,20,30,33,45,47,53,57;
                      positive_set p mu
                      (UNIONS (IMAGE E (SUC n INSERT (0..n)))) [59]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; UNIONS_INSERT]),3,5,11,20,30,33,45,47,53,58;
                      positive_set p mu (UNIONS (IMAGE E (0..SUC n))) [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NUMSEG_CLAUSES; LE_0]),3,5,11,20,30,33,45,47,53,59;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Pn"),3,5,11,20,30,33,45,47,53,60;
                    !n. positive_set p mu (Pn n) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),3,5,11,20,30,33,45,47,51,52;
                    (!n. positive_set p mu (Pn n))
                    ==> (?P N.
                             positive_set p mu P /\
                             negative_set p mu N /\
                             DISJOINT P N /\
                             P UNION N = prob_carrier p) [62]
                    proof
                      assume !n. positive_set p mu (Pn n) [63];
                      !x.
                          (x IN {a | ?n. a IN UNIONS (IMAGE E (0..n))}) =
                          (x IN {a | ?n. a IN E n}) [64]
                      proof
                        let x be A;
                        (?n t.
                             (?x. t = E x /\ 0 <= x /\ x <= n) /\
                             x IN t) =
                        (?n. x IN E n) [65]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LE_REFL; LE_0]),3,5,11,20,30,33,45,47,63;
                        (?n. x IN UNIONS (IMAGE E (0..n))) =
                        (?n. x IN E n) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNIONS; IN_IMAGE; IN_NUMSEG]),3,5,11,20,30,33,45,47,63,65;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),3,5,11,20,30,33,45,47,63,66;
                      {a | ?n. a IN UNIONS (IMAGE E (0..n))} =
                      {a | ?n. a IN E n} [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),3,5,11,20,30,33,45,47,63,64;
                      UNIONS {UNIONS (IMAGE E (0..n)) | n IN (:num)} =
                      UNIONS {E n | n IN (:num)} [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_UNIV]),3,5,11,20,30,33,45,47,63,67;
                      UNIONS {Pn n | n IN (:num)} =
                      UNIONS {E n | n IN (:num)} [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "Pn"),3,5,11,20,30,33,45,47,63,68;
                      UNIONS {Pn n | n IN (:num)} =
                      UNIONS {E n | n IN (:num)}
                      ==> (?P N.
                               positive_set p mu P /\
                               negative_set p mu N /\
                               DISJOINT P N /\
                               P UNION N = prob_carrier p) [70]
                      proof
                        assume UNIONS {Pn n | n IN (:num)} =
                               UNIONS {E n | n IN (:num)} [71];
                        !P.
                            UNIONS {E n | n IN (:num)} = P
                            ==> UNIONS {Pn n | n IN (:num)} = P
                            ==> (?P N.
                                     positive_set p mu P /\
                                     negative_set p mu N /\
                                     DISJOINT P N /\
                                     P UNION N = prob_carrier p) [72]
                        proof
                          let P be A->bool;
                          assume UNIONS {E n | n IN (:num)} = P [73];
                          assume UNIONS {Pn n | n IN (:num)} = P [74];
                          UNIONS {E n | n IN (:num)} =
                          UNIONS {Pn n | n IN (:num)} [75]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,30,33,45,47,63,74,73;
                          signed_measure p mu /\
                          (!n. positive_set p mu (Pn n)) [76]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,5,11,20,30,33,45,47,63,74,73;
                          positive_set p mu
                          (UNIONS {Pn n | n IN (:num)}) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POSITIVE_SET_COUNTABLE_UNION),3,5,11,20,30,33,45,47,63,74,73,76;
                          positive_set p mu
                          (UNIONS {E n | n IN (:num)}) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(E:num->A->bool) n | n IN (:num)} =\n     UNIONS {(Pn:num->A->bool) n | n IN (:num)}")
  SUBST1_TAC),3,5,11,20,30,33,45,47,63,74,73,75,77;
                          positive_set p mu P [79]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "P"),3,5,11,20,30,33,45,47,63,74,73,78;
                          positive_set p mu P
                          ==> (?P N.
                                   positive_set p mu P /\
                                   negative_set p mu N /\
                                   DISJOINT P N /\
                                   P UNION N = prob_carrier p) [80]
                          proof
                            assume positive_set p mu P [81];
                            real_le (mu P) s [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,5,11,20,30,33,45,47,63,74,73,81,81;
                            real_lt (mu P) s ==> F [83]
                            proof
                              assume real_lt (mu P) s [84];
                              !n. real_le (mu (E n)) (mu P) [85]
                              proof
                                let n be num;
                                E n IN prob_events p [86]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [positive_set]),3,5,11,20,30,33,45,47,63,74,73,81,84;
                                !x. x IN E n ==> (?n. x IN E n) [87]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,84;
                                E n SUBSET UNIONS {E n | n IN (:num)} [88]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; UNIONS_GSPEC; IN_UNIV; IN_ELIM_THM]),3,5,11,20,30,33,45,47,63,74,73,81,84,87;
                                E n SUBSET P [89]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "P"),3,5,11,20,30,33,45,47,63,74,73,81,84,88;
                                E n IN prob_events p /\ E n SUBSET P [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,86,89;
                                signed_measure p mu /\
                                positive_set p mu P /\
                                E n IN prob_events p /\
                                E n SUBSET P [91]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,84,90;
                                real_le (real_of_num 0) (mu (E n)) /\
                                real_le (mu (E n)) (mu P)
                                ==> real_le (mu (E n)) (mu P) [92]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84;
                                (signed_measure p mu /\
                                 positive_set p mu P /\
                                 E n IN prob_events p /\
                                 E n SUBSET P
                                 ==> real_le (real_of_num 0) (mu (E n)) /\
                                     real_le (mu (E n)) (mu P))
                                ==> real_le (mu (E n)) (mu P) [93]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,91,92;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "mu:(A->bool)->real";
     parse_term "P:A->bool";
     parse_term "(E:num->A->bool) n"] POSITIVE_SET_MONOTONE)),3,5,11,20,30,33,45,47,63,74,73,81,84,93;
                              (!n. real_le (mu (E n)) (mu P)) ==> F [94]
                              proof
                                assume !n. real_le (mu (E n)) (mu P) [95];
                                real_lt (mu P) s
                                ==> real_lt (real_of_num 0)
                                    (real_sub s (mu P)) [96]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,95;
                                real_lt (real_of_num 0)
                                (real_sub s (mu P)) [97]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(mu:(A->bool)->real)(P:A->bool) < s")),3,5,11,20,30,33,45,47,63,74,73,81,84,95,96;
                                !N.
                                    real_lt (real_inv (real_of_num N))
                                    (real_sub s (mu P))
                                    ==> real_lt (real_of_num 0)
                                        (real_inv (real_of_num N))
                                    ==> ~(N = 0)
                                    ==> F [98]
                                proof
                                  let N be num;
                                  assume real_lt
                                         (real_inv (real_of_num N))
                                         (real_sub s (mu P)) [99];
                                  assume real_lt (real_of_num 0)
                                         (real_inv (real_of_num N)) [100];
                                  assume ~(N = 0) [101];
                                  ~(N = 0) ==> 0 < N /\ N <= N + 1 [102]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,95,100,99;
                                  0 < N /\ N <= N + 1 [103]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(N = 0)")),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,102;
                                  real_lt (real_of_num 0)
                                  (real_of_num N) /\
                                  real_le (real_of_num N)
                                  (real_of_num (N + 1)) [104]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE]),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,103;
                                  real_le
                                  (real_inv (real_of_num (N + 1)))
                                  (real_inv (real_of_num N)) [105]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,104;
                                  real_le
                                  (real_inv (real_of_num (N + 1)))
                                  (real_inv (real_of_num N))
                                  ==> F [106]
                                  proof
                                    assume real_le
                                           (real_inv
                                           (real_of_num (N + 1)))
                                           (real_inv (real_of_num N)) [107];
                                    real_lt
                                    (real_sub s
                                    (real_inv (real_of_num (N + 1))))
                                    (mu (E N)) [108]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,107;
                                    real_lt
                                    (real_sub s
                                    (real_inv (real_of_num (N + 1))))
                                    (mu (E N))
                                    ==> F [109]
                                    proof
                                      assume real_lt
                                             (real_sub s
                                             (real_inv
                                             (real_of_num (N + 1))))
                                             (mu (E N)) [110];
                                      real_lt
                                      (real_inv (real_of_num N))
                                      (real_sub s (mu P))
                                      ==> real_le
                                          (real_inv
                                          (real_of_num (N + 1)))
                                          (real_inv (real_of_num N))
                                      ==> real_lt
                                          (real_sub s
                                          (real_inv
                                          (real_of_num (N + 1))))
                                          (mu (E N))
                                      ==> real_le (mu (E N)) (mu P)
                                      ==> F [111]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,101,100;
                                      real_le
                                      (real_inv (real_of_num (N + 1)))
                                      (real_inv (real_of_num N))
                                      ==> real_lt
                                          (real_sub s
                                          (real_inv
                                          (real_of_num (N + 1))))
                                          (mu (E N))
                                      ==> real_le (mu (E N)) (mu P)
                                      ==> F [112]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "inv(&N) < s - (mu:(A->bool)->real)(P:A->bool)")),3,5,11,20,30,33,45,47,63,74,73,81,84,101,100,99,111;
                                      real_lt
                                      (real_sub s
                                      (real_inv (real_of_num (N + 1))))
                                      (mu (E N))
                                      ==> real_le (mu (E N)) (mu P)
                                      ==> F [113]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "inv(&(N + 1)) <= inv(&N)")),3,5,11,20,30,33,45,47,63,74,73,81,84,101,100,99,107,112;
                                      real_le (mu (E N)) (mu P) ==> F [114]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "s - inv(&(N + 1)) < (mu:(A->bool)->real)((E:num->A->bool) N)")),3,5,11,20,30,33,45,47,63,74,73,81,84,101,100,99,107,110,113;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "N:num")))),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,107,110,114;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "s - inv(&(N + 1)) < (mu:(A->bool)->real)((E:num->A->bool) N)")
  ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,107,108,109;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inv(&(N + 1)) <= inv(&N)") ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,95,101,100,99,105,106;
                                (?n.
                                     ~(n = 0) /\
                                     real_lt (real_of_num 0)
                                     (real_inv (real_of_num n)) /\
                                     real_lt (real_inv (real_of_num n))
                                     (real_sub s (mu P)))
                                ==> F [115]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") STRIP_ASSUME_TAC)),3,5,11,20,30,33,45,47,63,74,73,81,84,95,98;
                                (real_lt (real_of_num 0)
                                 (real_sub s (mu P))
                                 ==> (?n.
                                          ~(n = 0) /\
                                          real_lt (real_of_num 0)
                                          (real_inv (real_of_num n)) /\
                                          real_lt
                                          (real_inv (real_of_num n))
                                          (real_sub s (mu P))))
                                ==> F [116]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,95,97,115;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (SPEC (parse_term "s - (mu:(A->bool)->real)(P:A->bool)")
           REAL_ARCH_INV)))),3,5,11,20,30,33,45,47,63,74,73,81,84,95,116;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. (mu:(A->bool)->real)((E:num->A->bool) n) <= mu(P:A->bool)")
  ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,84,85,94;
                            ~real_lt (mu P) s [117]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,83;
                            real_le s (mu P) [118]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_NOT_LT]),3,5,11,20,30,33,45,47,63,74,73,81,117;
                            real_le (mu P) s /\ real_le s (mu P) [119]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,11,20,30,33,45,47,63,74,73,81,82,118;
                            mu P = s [120]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b /\\ b <= a ==> a = b"))),3,5,11,20,30,33,45,47,63,74,73,81,119;
                            mu P = s
                            ==> (?P N.
                                     positive_set p mu P /\
                                     negative_set p mu N /\
                                     DISJOINT P N /\
                                     P UNION N = prob_carrier p) [121]
                            proof
                              assume mu P = s [122];
                              P IN prob_events p [123]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [positive_set]),3,5,11,20,30,33,45,47,63,74,73,81,122;
                              P IN prob_events p
                              ==> negative_set p mu
                                  (prob_carrier p DIFF P) /\
                                  DISJOINT P (prob_carrier p DIFF P) /\
                                  P UNION prob_carrier p DIFF P =
                                  prob_carrier p [124]
                              proof
                                assume P IN prob_events p [125];
                                prob_carrier p DIFF P IN prob_events p [126]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS]),3,5,11,20,30,33,45,47,63,74,73,81,122,125;
                                !B.
                                    B IN prob_events p /\
                                    B SUBSET prob_carrier p DIFF P
                                    ==> real_le (mu B) (real_of_num 0) [127]
                                proof
                                  let B be A->bool;
                                  B SUBSET prob_carrier p DIFF P
                                  ==> B IN prob_events p
                                  ==> real_le (mu B) (real_of_num 0) [128]
                                  proof
                                    assume B SUBSET
                                           prob_carrier p DIFF P [129];
                                    assume B IN prob_events p [130];
                                    real_lt (real_of_num 0) (mu B)
                                    ==> F [131]
                                    proof
                                      assume real_lt (real_of_num 0)
                                             (mu B) [132];
                                      !Q.
                                          real_lt (real_of_num 0)
                                          (mu Q)
                                          ==> positive_set p mu Q
                                          ==> Q SUBSET B
                                          ==> Q IN prob_events p
                                          ==> F [133]
                                      proof
                                        let Q be A->bool;
                                        assume real_lt (real_of_num 0)
                                               (mu Q) [134];
                                        assume positive_set p mu Q [135];
                                        assume Q SUBSET B [136];
                                        assume Q IN prob_events p [137];
                                        signed_measure p mu /\
                                        positive_set p mu P /\
                                        positive_set p mu Q [138]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134;
                                        positive_set p mu (P UNION Q) [139]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POSITIVE_SET_UNION),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,138;
                                        positive_set p mu (P UNION Q)
                                        ==> F [140]
                                        proof
                                          assume positive_set p mu
                                                 (P UNION Q) [141];
                                          !x. ~(x IN P /\ x IN Q) [142]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141;
                                          DISJOINT P Q [143]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,142;
                                          DISJOINT P Q ==> F [144]
                                          proof
                                            assume DISJOINT P Q [145];
                                            ?p.
                                                signed_measure p mu /\
                                                P IN prob_events p /\
                                                Q IN prob_events p /\
                                                DISJOINT P Q [146]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [positive_set]),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145;
                                            mu (P UNION Q) =
                                            real_add (mu P) (mu Q) [147]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIGNED_MEASURE_FINITELY_ADDITIVE),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,146;
                                            mu (P UNION Q) =
                                            real_add (mu P) (mu Q)
                                            ==> F [148]
                                            proof
                                              assume mu (P UNION Q) =
                                                     real_add (mu P)
                                                     (mu Q) [149];
                                              real_le (mu (P UNION Q))
                                              s [150]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (check
        (fun th ->
           can
             (find_term (fun t -> (is_var t) && ((fst (dest_var t)) = "s")))
             (concl th))))),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,149,141;
                                              real_lt (real_of_num 0)
                                              (mu Q)
                                              ==> mu P = s
                                              ==> mu (P UNION Q) =
                                                  real_add (mu P)
                                                  (mu Q)
                                              ==> real_le
                                                  (mu (P UNION Q))
                                                  s
                                              ==> F [151]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,125,130,129,132,137,136,135,141,145;
                                              mu P = s
                                              ==> mu (P UNION Q) =
                                                  real_add (mu P)
                                                  (mu Q)
                                              ==> real_le
                                                  (mu (P UNION Q))
                                                  s
                                              ==> F [152]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < (mu:(A->bool)->real)(Q:A->bool)")),3,5,11,20,30,33,45,47,63,74,73,81,125,130,129,132,137,136,135,134,141,145,151;
                                              mu (P UNION Q) =
                                              real_add (mu P) (mu Q)
                                              ==> real_le
                                                  (mu (P UNION Q))
                                                  s
                                              ==> F [153]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(mu:(A->bool)->real)(P:A->bool) = s")),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,152;
                                              real_le (mu (P UNION Q))
                                              s
                                              ==> F [154]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "(mu:(A->bool)->real)(P UNION Q:A->bool) = mu P + mu Q")),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,149,153;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real)(P UNION Q) <= s") MP_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,149,150,154;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real)(P UNION Q) = mu P + mu Q")
  ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,145,147,148;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "DISJOINT P (Q:A->bool)") ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,141,143,144;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "positive_set (p:A prob_space) mu (P UNION Q)")
  ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,137,136,135,134,139,140;
                                      ~(?B'.
                                            B' IN prob_events p /\
                                            B' SUBSET B /\
                                            positive_set p mu B' /\
                                            real_lt (real_of_num 0)
                                            (mu B')) [155]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "Q:A->bool") STRIP_ASSUME_TAC)),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,133;
                                      (signed_measure p mu /\
                                       B IN prob_events p /\
                                       real_lt (real_of_num 0) (mu B)
                                       ==> (?B'.
                                                B' IN prob_events p /\
                                                B' SUBSET B /\
                                                positive_set p mu B' /\
                                                real_lt (real_of_num 0)
                                                (mu B')))
                                      ==> F [156]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,155;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "mu:(A->bool)->real";
     parse_term "B:A->bool"] EXTRACT_POSITIVE_SUBSET)),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,132,156;
                                    ~real_lt (real_of_num 0) (mu B) [157]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,131;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x <= &0 <=> ~(&0 < x)")]),3,5,11,20,30,33,45,47,63,74,73,81,122,125,130,129,157;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,128;
                                prob_carrier p DIFF P IN prob_events p /\
                                (!B.
                                     B IN prob_events p /\
                                     B SUBSET prob_carrier p DIFF P
                                     ==> real_le (mu B) (real_of_num 0)) [158]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,126,127;
                                negative_set p mu
                                (prob_carrier p DIFF P) [159]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [negative_set]),3,5,11,20,30,33,45,47,63,74,73,81,122,125,158;
                                P INTER (prob_carrier p DIFF P) = {} [160]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,125;
                                DISJOINT P (prob_carrier p DIFF P) [161]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT]),3,5,11,20,30,33,45,47,63,74,73,81,122,125,160;
                                P SUBSET prob_carrier p [162]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_EVENT_SUBSET]),3,5,11,20,30,33,45,47,63,74,73,81,122,125;
                                P SUBSET prob_carrier p
                                ==> P UNION prob_carrier p DIFF P =
                                    prob_carrier p [163]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,125;
                                P UNION prob_carrier p DIFF P =
                                prob_carrier p [164]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(P:A->bool) SUBSET prob_carrier p") MP_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,162,163;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,125,159,161,164;
                              negative_set p mu (prob_carrier p DIFF P) /\
                              DISJOINT P (prob_carrier p DIFF P) /\
                              P UNION prob_carrier p DIFF P =
                              prob_carrier p [165]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P:A->bool IN prob_events p") ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,122,123,124;
                              positive_set p mu P /\
                              negative_set p mu (prob_carrier p DIFF P) /\
                              DISJOINT P (prob_carrier p DIFF P) /\
                              P UNION prob_carrier p DIFF P =
                              prob_carrier p [166]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,11,20,30,33,45,47,63,74,73,81,122,165;
                              ?N.
                                  positive_set p mu P /\
                                  negative_set p mu N /\
                                  DISJOINT P N /\
                                  P UNION N = prob_carrier p [167]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "prob_carrier (p:A prob_space) DIFF P")),3,5,11,20,30,33,45,47,63,74,73,81,122,166;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "P:A->bool")),3,5,11,20,30,33,45,47,63,74,73,81,122,167;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real) P = s") ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,81,120,121;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "positive_set (p:A prob_space) mu P") ASSUME_TAC),3,5,11,20,30,33,45,47,63,74,73,79,80;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "P = UNIONS {(E:num->A->bool) n | n IN (:num)}")),3,5,11,20,30,33,45,47,63,71,72;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(Pn:num->A->bool) n | n IN (:num)} =\n     UNIONS {(E:num->A->bool) n | n IN (:num)}")
  ASSUME_TAC),3,5,11,20,30,33,45,47,63,69,70;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. positive_set (p:A prob_space) mu ((Pn:num->A->bool) n)")
  ASSUME_TAC),3,5,11,20,30,33,45,47,61,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "Pn = \\n:num. UNIONS(IMAGE (E:num->A->bool) (0..n))")),3,5,11,20,30,33,45,46;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,5,11,20,30,33,44;
              (!n.
                   ?E.
                       positive_set p mu E /\
                       real_lt
                       (real_sub s (real_inv (real_of_num (n + 1))))
                       (mu E))
              ==> (?P N.
                       positive_set p mu P /\
                       negative_set p mu N /\
                       DISJOINT P N /\
                       P UNION N = prob_carrier p) [168]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM]),3,5,11,20,30,33,43;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. ?E:A->bool. positive_set (p:A prob_space) mu E /\\\n      s - inv(&(n + 1)) < mu E")
  MP_TAC),3,5,11,20,30,33,34,168;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 <= s") ASSUME_TAC),3,5,11,20,30,31,32;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!E:A->bool. positive_set (p:A prob_space) mu E ==> mu E <= s")
  ASSUME_TAC),3,5,11,20,21,29;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?B. !x:real. x IN {mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}\n    ==> x <= B")
  ASSUME_TAC),3,5,11,18,19;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "~({mu(E:A->bool) | E | positive_set (p:A prob_space) mu E} = {})")
  ASSUME_TAC),3,5,9,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC
  (parse_term
     "s = sup {mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz})
  );;

(* ---------------------------------------------------------------------- *)
(*  Phase 4: Jordan decomposition and absolute continuity                  *)
(* ---------------------------------------------------------------------- *)

(* Hahn positive set: a canonical choice of P from Hahn decomposition *)
let hahn_pos_set = new_definition
  `hahn_pos_set (p:A prob_space) (mu:(A->bool)->real) =
   @P. positive_set p mu P /\
       negative_set p mu (prob_carrier p DIFF P) /\
       P SUBSET prob_carrier p`;;

let HAHN_POS_SET_WORKS = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu
     ==> positive_set p mu (hahn_pos_set p mu) /\
         negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
         hahn_pos_set p mu SUBSET prob_carrier p`,
  ("@binding:Probability/measure.ml:1877:4:HAHN_POS_SET_WORKS:0", {miz|!(p:(A)prob_space) mu. (signed_measure p mu
==> positive_set p mu (hahn_pos_set p mu) /\
    negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
    hahn_pos_set p mu SUBSET prob_carrier p)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  assume signed_measure p mu [hyp];
  now [sufficient5]
    let N P be A->bool;
    assume positive_set p mu P [hyp2];
    assume negative_set p mu N [hyp3];
    assume DISJOINT P N [hyp4];
    assume P UNION N = prob_carrier p [hyp5];
    thus exists P.
        positive_set p mu P /\
        negative_set p mu (prob_carrier p DIFF P) /\
        P SUBSET prob_carrier p
    proof
      negative_set p mu (prob_carrier p DIFF P) /\ P SUBSET prob_carrier p [sufficient7]
      proof
        thus negative_set p mu (prob_carrier p DIFF P)
        proof
          prob_carrier p DIFF P = N [first] by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5;
        qed by SUBGOAL_THEN `prob_carrier (p:A prob_space) DIFF P = N:A->bool`
          SUBST1_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first, hyp3;
        thus P SUBSET prob_carrier p by ASM_MESON_TAC [positive_set; PROB_EVENT_SUBSET], hyp, hyp2, hyp3, hyp4, hyp5;
      end;
      positive_set p mu P /\
      negative_set p mu (prob_carrier p DIFF P) /\
      P SUBSET prob_carrier p [sufficient6] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient7;
    qed by EXISTS_TAC `P:A->bool`, hyp, hyp2, hyp3, hyp4, hyp5, sufficient6;
  end;
  (exists P N.
       positive_set p mu P /\
       negative_set p mu N /\
       DISJOINT P N /\
       P UNION N = prob_carrier p)
  ==> (exists P.
           positive_set p mu P /\
           negative_set p mu (prob_carrier p DIFF P) /\
           P SUBSET prob_carrier p) [sufficient4] by DISCH_THEN
    (X_CHOOSE_THEN `P:A->bool`
       (X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC)), hyp, sufficient5;
  (signed_measure p mu
   ==> (exists P N.
            positive_set p mu P /\
            negative_set p mu N /\
            DISJOINT P N /\
            P UNION N = prob_carrier p))
  ==> (exists P.
           positive_set p mu P /\
           negative_set p mu (prob_carrier p DIFF P) /\
           P SUBSET prob_carrier p) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  exists P.
      positive_set p mu P /\
      negative_set p mu (prob_carrier p DIFF P) /\
      P SUBSET prob_carrier p [sufficient2] by MP_TAC
    (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
       HAHN_DECOMPOSITION), hyp, sufficient3;
  positive_set p mu
  (@P.
       positive_set p mu P /\
       negative_set p mu (prob_carrier p DIFF P) /\
       P SUBSET prob_carrier p) /\
  negative_set p mu
  (prob_carrier p DIFF
   (@P.
        positive_set p mu P /\
        negative_set p mu (prob_carrier p DIFF P) /\
        P SUBSET prob_carrier p)) /\
  (@P.
       positive_set p mu P /\
       negative_set p mu (prob_carrier p DIFF P) /\
       P SUBSET prob_carrier p) SUBSET
  prob_carrier p [sufficient] by CONV_TAC SELECT_CONV, hyp, sufficient2;
qed by REWRITE_TAC [hahn_pos_set], sufficient;
|miz}));;

(* Jordan decomposition: positive and negative variation *)
let jordan_pos = new_definition
  `jordan_pos (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) =
   mu(A INTER hahn_pos_set p mu)`;;

let jordan_neg = new_definition
  `jordan_neg (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) =
   --(mu(A INTER (prob_carrier p DIFF hahn_pos_set p mu)))`;;

let JORDAN_POS_NONNEG = Miz3_inline.prove
 (`!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p
     ==> &0 <= jordan_pos p mu A`,
  ("@binding:Probability/measure.ml:1905:4:JORDAN_POS_NONNEG:0", {miz|!(p:(A)prob_space) mu A. (signed_measure p mu /\ A IN prob_events p ==> &0 <= jordan_pos p mu A)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  let A be A->bool;
  assume signed_measure p mu /\ A IN prob_events p [hyp];
  signed_measure p mu [part] by MESON_TAC, hyp;
  A IN prob_events p [part2] by MESON_TAC, hyp;
  (hahn_pos_set p mu IN prob_events p /\
   (forall B.
        B IN prob_events p /\ B SUBSET hahn_pos_set p mu ==> &0 <= mu B)) /\
  negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
  hahn_pos_set p mu SUBSET prob_carrier p
  ==> &0 <= mu (A INTER hahn_pos_set p mu) [sufficient4]
  proof
    assume (hahn_pos_set p mu IN prob_events p /\
     (forall B.
          B IN prob_events p /\ B SUBSET hahn_pos_set p mu ==> &0 <= mu B)) /\
    negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
    hahn_pos_set p mu SUBSET prob_carrier p [hyp2];
    hahn_pos_set p mu IN prob_events p [part3] by MESON_TAC, hyp2;
    forall B.
        B IN prob_events p /\ B SUBSET hahn_pos_set p mu ==> &0 <= mu B [part4] by MESON_TAC, hyp2;
    negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) [part5] by MESON_TAC, hyp2;
    hahn_pos_set p mu SUBSET prob_carrier p [part6] by MESON_TAC, hyp2;
    A INTER hahn_pos_set p mu IN prob_events p /\
    A INTER hahn_pos_set p mu SUBSET hahn_pos_set p mu [sufficient5] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SET_TAC []), part, part2, part3, part5, part6;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, sufficient5;
  positive_set p mu (hahn_pos_set p mu) /\
  negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
  hahn_pos_set p mu SUBSET prob_carrier p
  ==> &0 <= mu (A INTER hahn_pos_set p mu) [sufficient3] by REWRITE_TAC [positive_set], sufficient4;
  (signed_measure p mu
   ==> positive_set p mu (hahn_pos_set p mu) /\
       negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
       hahn_pos_set p mu SUBSET prob_carrier p)
  ==> &0 <= mu (A INTER hahn_pos_set p mu) [sufficient2] by ASM_REWRITE_TAC [], part, part2, sufficient3;
  &0 <= mu (A INTER hahn_pos_set p mu) [sufficient] by MP_TAC
    (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
       HAHN_POS_SET_WORKS), part, part2, sufficient2;
qed by REWRITE_TAC [jordan_pos], sufficient;
|miz}));;

let JORDAN_NEG_NONNEG = Miz3_inline.prove
 (`!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p
     ==> &0 <= jordan_neg p mu A`,
  ("@binding:Probability/measure.ml:1917:4:JORDAN_NEG_NONNEG:0", {miz|!(p:(A)prob_space) mu A. (signed_measure p mu /\ A IN prob_events p ==> &0 <= jordan_neg p mu A)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  let A be A->bool;
  assume signed_measure p mu /\ A IN prob_events p [hyp];
  signed_measure p mu [part] by MESON_TAC, hyp;
  A IN prob_events p [part2] by MESON_TAC, hyp;
  positive_set p mu (hahn_pos_set p mu) /\
  (prob_carrier p DIFF hahn_pos_set p mu IN prob_events p /\
   (forall B.
        B IN prob_events p /\
        B SUBSET prob_carrier p DIFF hahn_pos_set p mu
        ==> mu B <= &0)) /\
  hahn_pos_set p mu SUBSET prob_carrier p
  ==> mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= &0 [sufficient5]
  proof
    assume positive_set p mu (hahn_pos_set p mu) /\
    (prob_carrier p DIFF hahn_pos_set p mu IN prob_events p /\
     (forall B.
          B IN prob_events p /\
          B SUBSET prob_carrier p DIFF hahn_pos_set p mu
          ==> mu B <= &0)) /\
    hahn_pos_set p mu SUBSET prob_carrier p [hyp2];
    positive_set p mu (hahn_pos_set p mu) [part3] by MESON_TAC, hyp2;
    prob_carrier p DIFF hahn_pos_set p mu IN prob_events p [part4] by MESON_TAC, hyp2;
    forall B.
        B IN prob_events p /\
        B SUBSET prob_carrier p DIFF hahn_pos_set p mu
        ==> mu B <= &0 [part5] by MESON_TAC, hyp2;
    hahn_pos_set p mu SUBSET prob_carrier p [part6] by MESON_TAC, hyp2;
    A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
    A INTER (prob_carrier p DIFF hahn_pos_set p mu) SUBSET
    prob_carrier p DIFF hahn_pos_set p mu [sufficient6] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_COMPL_IN_EVENTS] THEN SET_TAC []), part, part2, part3, part4, part6;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, sufficient6;
  positive_set p mu (hahn_pos_set p mu) /\
  negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
  hahn_pos_set p mu SUBSET prob_carrier p
  ==> mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= &0 [sufficient4] by REWRITE_TAC [negative_set], sufficient5;
  (signed_measure p mu
   ==> positive_set p mu (hahn_pos_set p mu) /\
       negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
       hahn_pos_set p mu SUBSET prob_carrier p)
  ==> mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= &0 [sufficient3] by ASM_REWRITE_TAC [], part, part2, sufficient4;
  mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= &0 [sufficient2] by MP_TAC
    (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
       HAHN_POS_SET_WORKS), part, part2, sufficient3;
  &0 <= --mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [sufficient] by REWRITE_TAC [REAL_ARITH `&0 <= --x <=> x <= &0`], sufficient2;
qed by REWRITE_TAC [jordan_neg], sufficient;
|miz}));;

let JORDAN_DECOMPOSITION = Miz3_inline.prove
 (`!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p
     ==> mu A = jordan_pos p mu A - jordan_neg p mu A`,
  ("@binding:Probability/measure.ml:1931:4:JORDAN_DECOMPOSITION:0", {miz|!(p:(A)prob_space) mu A. (signed_measure p mu /\ A IN prob_events p
==> mu A = jordan_pos p mu A - jordan_neg p mu A)
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  let A be A->bool;
  assume signed_measure p mu /\ A IN prob_events p [hyp];
  positive_set p mu (hahn_pos_set p mu) /\
  negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
  hahn_pos_set p mu SUBSET prob_carrier p
  ==> mu A =
      mu (A INTER hahn_pos_set p mu) +
      mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [sufficient3]
  proof
    set P = hahn_pos_set p mu [definition];
    hahn_pos_set p mu = P [fold] by SYM, definition;
    positive_set p mu P /\
    negative_set p mu (prob_carrier p DIFF P) /\
    P SUBSET prob_carrier p
    ==> mu A = mu (A INTER P) + mu (A INTER (prob_carrier p DIFF P)) [result]
    proof
      assume positive_set p mu P /\
      negative_set p mu (prob_carrier p DIFF P) /\
      P SUBSET prob_carrier p [hyp2];
      P IN prob_events p [fact] by ASM_MESON_TAC [positive_set], hyp, fold, hyp2;
      prob_carrier p DIFF P IN prob_events p [fact2] by ASM_MESON_TAC [negative_set], hyp, fold, hyp2, fact;
      A = A INTER P UNION A INTER (prob_carrier p DIFF P) [first]
      proof
        A SUBSET prob_carrier p [first2] by ASM_MESON_TAC [PROB_EVENT_SUBSET], hyp, fold, hyp2, fact, fact2;
        A SUBSET prob_carrier p
        ==> A = A INTER P UNION A INTER (prob_carrier p DIFF P) [second] by SET_TAC [], hyp, fold, hyp2, fact, fact2;
      qed by SUBGOAL_THEN `(A:A->bool) SUBSET prob_carrier p` MP_TAC, hyp, fold, hyp2, fact, fact2, first2, second;
      mu (A INTER P UNION A INTER (prob_carrier p DIFF P)) =
      mu (A INTER P) + mu (A INTER (prob_carrier p DIFF P)) [second2]
      proof
        A INTER P IN prob_events p [branch]
        proof
          A IN prob_events p /\ P IN prob_events p [sufficient6] by ASM_REWRITE_TAC [], hyp, fold, hyp2, fact, fact2;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient6;
        A INTER (prob_carrier p DIFF P) IN prob_events p [branch2]
        proof
          A IN prob_events p /\ prob_carrier p DIFF P IN prob_events p [sufficient7] by ASM_REWRITE_TAC [], hyp, fold, hyp2, fact, fact2;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient7;
        DISJOINT (A INTER P) (A INTER (prob_carrier p DIFF P)) [branch3] by (REWRITE_TAC [DISJOINT] THEN SET_TAC []), hyp, fold, hyp2, fact, fact2;
        A INTER P IN prob_events p /\
        A INTER (prob_carrier p DIFF P) IN prob_events p /\
        DISJOINT (A INTER P) (A INTER (prob_carrier p DIFF P)) [sufficient5] by REPEAT CONJ_TAC, hyp, fold, hyp2, fact, fact2, branch, branch2, branch3;
        signed_measure p mu /\
        A INTER P IN prob_events p /\
        A INTER (prob_carrier p DIFF P) IN prob_events p /\
        DISJOINT (A INTER P) (A INTER (prob_carrier p DIFF P)) [sufficient4] by ASM_REWRITE_TAC [], hyp, fold, hyp2, fact, fact2, sufficient5;
      qed by MATCH_MP_TAC
        (ISPECL [`p:A prob_space`] SIGNED_MEASURE_FINITELY_ADDITIVE), sufficient4;
    qed by SUBGOAL_THEN
      `(A:A->bool) = (A INTER P) UNION (A INTER (prob_carrier p DIFF P))`
      (fun th -> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))), hyp, fold, hyp2, fact, fact2, first, second2;
  qed by SUBS, definition, result;
  (signed_measure p mu
   ==> positive_set p mu (hahn_pos_set p mu) /\
       negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
       hahn_pos_set p mu SUBSET prob_carrier p)
  ==> mu A =
      mu (A INTER hahn_pos_set p mu) +
      mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  mu A =
  mu (A INTER hahn_pos_set p mu) +
  mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [sufficient] by MP_TAC
    (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
       HAHN_POS_SET_WORKS), hyp, sufficient2;
qed by REWRITE_TAC [jordan_pos; jordan_neg; REAL_SUB_RNEG], sufficient;
|miz}));;

(* Absolute continuity *)
let absolutely_continuous = new_definition
  `absolutely_continuous (p:A prob_space) (mu:(A->bool)->real) <=>
   signed_measure p mu /\
   (!A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0)`;;

let ABSOLUTELY_CONTINUOUS_SUBSET = Miz3_inline.prove
 (`!p:A prob_space mu A.
     absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
     ==> !B. B IN prob_events p /\ B SUBSET A ==> mu B = &0`,
  ("@binding:Probability/measure.ml:1964:4:ABSOLUTELY_CONTINUOUS_SUBSET:0", {miz|!(p:(A)prob_space) mu A. (absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
==> (forall B. B IN prob_events p /\ B SUBSET A ==> mu B = &0))
proof
  forall (p :(A)prob_space) mu A.
      (signed_measure (p :(A)prob_space) mu /\
       (forall A.
            A IN prob_events (p :(A)prob_space) /\
            prob (p :(A)prob_space) A = &0
            ==> mu A = &0)) /\
      A IN prob_events (p :(A)prob_space) /\
      prob (p :(A)prob_space) A = &0
      ==> (forall B.
               B IN prob_events (p :(A)prob_space) /\ B SUBSET A
               ==> mu B = &0) [sufficient]
  proof
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let A be A->bool;
    assume (signed_measure p mu /\
     (forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0)) /\
    A IN prob_events p /\
    prob p A = &0 [hyp];
    signed_measure p mu [part] by MESON_TAC, hyp;
    forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [part2] by MESON_TAC, hyp;
    A IN prob_events p [part3] by MESON_TAC, hyp;
    prob p A = &0 [part4] by MESON_TAC, hyp;
    let B be A->bool;
    assume B IN prob_events p /\ B SUBSET A [hyp2];
    B IN prob_events p [part5] by MESON_TAC, hyp2;
    B SUBSET A [part6] by MESON_TAC, hyp2;
    &0 <= prob p B [first] by ASM_MESON_TAC [PROB_POSITIVE], part, part3, part4, part5, part6;
    &0 <= prob p B ==> prob p B = &0 [second]
    proof
      prob p B <= prob p A [first2]
      proof
        B IN prob_events p /\ A IN prob_events p /\ B SUBSET A [sufficient4] by ASM_REWRITE_TAC [], part3, part5, part6;
      qed by MATCH_MP_TAC PROB_MONO, sufficient4;
      prob p B <= prob p A ==> &0 <= prob p B ==> prob p B = &0 [second2]
      proof
        prob p A = &0
        ==> prob p B <= prob p A
        ==> &0 <= prob p B
        ==> prob p B = &0 [sufficient5] by REAL_ARITH_TAC, part, part3, part5, part6;
      qed by MATCH_MP_TAC, sufficient5, part4;
    qed by SUBGOAL_THEN `prob (p:A prob_space) B <= prob p A` MP_TAC, part, part3, part4, part5, part6, first2, second2;
    prob p B = &0 [sufficient3] by SUBGOAL_THEN `&0 <= prob (p:A prob_space) B` MP_TAC, part, part3, part4, part5, part6, first, second;
    B IN prob_events p /\ prob p B = &0 [sufficient2] by ASM_REWRITE_TAC [], part, part3, part4, part5, part6, sufficient3;
  qed by FIRST_X_ASSUM MATCH_MP_TAC, part, part2, part3, part4, part5, part6, sufficient2;
qed by REWRITE_TAC [absolutely_continuous], sufficient;
|miz}));;

let ABSOLUTELY_CONTINUOUS_JORDAN = Miz3_inline.prove
 (`!p:A prob_space mu A.
     absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
     ==> jordan_pos p mu A = &0 /\ jordan_neg p mu A = &0`,
  ("@binding:Probability/measure.ml:1976:4:ABSOLUTELY_CONTINUOUS_JORDAN:0", {miz|!(p:(A)prob_space) mu A. (absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
==> jordan_pos p mu A = &0 /\ jordan_neg p mu A = &0)
proof
  now [first]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let A be A->bool;
    assume signed_measure p mu [hyp];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp2];
    assume A IN prob_events p [hyp3];
    assume prob p A = &0 [hyp4];
    thus jordan_pos p mu A = &0
    proof
      positive_set p mu (hahn_pos_set p mu) /\
      negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
      hahn_pos_set p mu SUBSET prob_carrier p
      ==> A INTER hahn_pos_set p mu IN prob_events p /\
          prob p (A INTER hahn_pos_set p mu) = &0 [sufficient5]
      proof
        assume positive_set p mu (hahn_pos_set p mu) /\
        negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
        hahn_pos_set p mu SUBSET prob_carrier p [hyp5];
        A INTER hahn_pos_set p mu IN prob_events p [fact]
        proof
          A IN prob_events p /\ hahn_pos_set p mu IN prob_events p [sufficient8] by ASM_MESON_TAC [positive_set], hyp, hyp3, hyp4, hyp5;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient8;
        thus A INTER hahn_pos_set p mu IN prob_events p by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, hyp5, fact;
        thus prob p (A INTER hahn_pos_set p mu) = &0
        proof
          &0 <= prob p (A INTER hahn_pos_set p mu) [first2] by ASM_MESON_TAC [PROB_POSITIVE], hyp, hyp3, hyp4, hyp5, fact;
          &0 <= prob p (A INTER hahn_pos_set p mu)
          ==> prob p (A INTER hahn_pos_set p mu) = &0 [second]
          proof
            prob p (A INTER hahn_pos_set p mu) <= prob p A [first3]
            proof
              A INTER hahn_pos_set p mu IN prob_events p /\
              A IN prob_events p /\
              A INTER hahn_pos_set p mu SUBSET A [sufficient6] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp, hyp3, hyp4, hyp5, fact;
            qed by MATCH_MP_TAC PROB_MONO, sufficient6;
            prob p (A INTER hahn_pos_set p mu) <= prob p A
            ==> &0 <= prob p (A INTER hahn_pos_set p mu)
            ==> prob p (A INTER hahn_pos_set p mu) = &0 [second2]
            proof
              prob p A = &0
              ==> prob p (A INTER hahn_pos_set p mu) <= prob p A
              ==> &0 <= prob p (A INTER hahn_pos_set p mu)
              ==> prob p (A INTER hahn_pos_set p mu) = &0 [sufficient7] by REAL_ARITH_TAC, hyp, hyp3, hyp5, fact;
            qed by MATCH_MP_TAC, sufficient7, hyp4;
          qed by SUBGOAL_THEN
            `prob (p:A prob_space) (A INTER hahn_pos_set p mu) <= prob p A`
            MP_TAC, hyp, hyp3, hyp4, hyp5, fact, first3, second2;
        qed by SUBGOAL_THEN
          `&0 <= prob (p:A prob_space) (A INTER hahn_pos_set p mu)`
          MP_TAC, hyp, hyp3, hyp4, hyp5, fact, first2, second;
      end;
      (signed_measure p mu
       ==> positive_set p mu (hahn_pos_set p mu) /\
           negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
           hahn_pos_set p mu SUBSET prob_carrier p)
      ==> A INTER hahn_pos_set p mu IN prob_events p /\
          prob p (A INTER hahn_pos_set p mu) = &0 [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, sufficient5;
      A INTER hahn_pos_set p mu IN prob_events p /\
      prob p (A INTER hahn_pos_set p mu) = &0 [sufficient3] by MP_TAC
        (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
           HAHN_POS_SET_WORKS), hyp, hyp3, hyp4, sufficient4;
      mu (A INTER hahn_pos_set p mu) = &0 [sufficient2] by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, hyp3, hyp4, sufficient3;
    qed by REWRITE_TAC [jordan_pos], sufficient2;
  end;
  now [second3]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let A be A->bool;
    assume signed_measure p mu [hyp6];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp7];
    assume A IN prob_events p [hyp8];
    assume prob p A = &0 [hyp9];
    thus jordan_neg p mu A = &0
    proof
      positive_set p mu (hahn_pos_set p mu) /\
      negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
      hahn_pos_set p mu SUBSET prob_carrier p
      ==> A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
          prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient13]
      proof
        assume positive_set p mu (hahn_pos_set p mu) /\
        negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
        hahn_pos_set p mu SUBSET prob_carrier p [hyp10];
        A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p [fact2]
        proof
          A IN prob_events p /\
          prob_carrier p DIFF hahn_pos_set p mu IN prob_events p [sufficient16] by ASM_MESON_TAC [negative_set], hyp6, hyp8, hyp9, hyp10;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient16;
        thus A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p by ASM_REWRITE_TAC [], hyp6, hyp8, hyp9, hyp10, fact2;
        thus prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0
        proof
          &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [first4] by ASM_MESON_TAC [PROB_POSITIVE], hyp6, hyp8, hyp9, hyp10, fact2;
          &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
          ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [second4]
          proof
            prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A [first5]
            proof
              A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
              A IN prob_events p /\
              A INTER (prob_carrier p DIFF hahn_pos_set p mu) SUBSET A [sufficient14] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp6, hyp8, hyp9, hyp10, fact2;
            qed by MATCH_MP_TAC PROB_MONO, sufficient14;
            prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A
            ==> &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
            ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [second5]
            proof
              prob p A = &0
              ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <=
                  prob p A
              ==> &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
              ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient15] by REAL_ARITH_TAC, hyp6, hyp8, hyp10, fact2;
            qed by MATCH_MP_TAC, sufficient15, hyp9;
          qed by SUBGOAL_THEN
            `prob (p:A prob_space)
                 (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A`
            MP_TAC, hyp6, hyp8, hyp9, hyp10, fact2, first5, second5;
        qed by SUBGOAL_THEN
          `&0 <= prob (p:A prob_space)
               (A INTER (prob_carrier p DIFF hahn_pos_set p mu))`
          MP_TAC, hyp6, hyp8, hyp9, hyp10, fact2, first4, second4;
      end;
      (signed_measure p mu
       ==> positive_set p mu (hahn_pos_set p mu) /\
           negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
           hahn_pos_set p mu SUBSET prob_carrier p)
      ==> A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
          prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient12] by ASM_REWRITE_TAC [], hyp6, hyp8, hyp9, sufficient13;
      A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
      prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient11] by MP_TAC
        (ISPECL [`p:A prob_space`; `mu:(A->bool)->real`]
           HAHN_POS_SET_WORKS), hyp6, hyp8, hyp9, sufficient12;
      mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient10] by FIRST_X_ASSUM MATCH_MP_TAC, hyp6, hyp7, hyp8, hyp9, sufficient11;
      --mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient9] by REWRITE_TAC [REAL_ARITH `--x = &0 <=> x = &0`], sufficient10;
    qed by REWRITE_TAC [jordan_neg], sufficient9;
  end;
  forall (p :(A)prob_space) mu A.
      (signed_measure (p :(A)prob_space) mu /\
       (forall A.
            A IN prob_events (p :(A)prob_space) /\
            prob (p :(A)prob_space) A = &0
            ==> mu A = &0)) /\
      A IN prob_events (p :(A)prob_space) /\
      prob (p :(A)prob_space) A = &0
      ==> jordan_pos (p :(A)prob_space) mu A = &0 /\
          jordan_neg (p :(A)prob_space) mu A = &0 [sufficient] by REPEAT STRIP_TAC, first, second3;
qed by REWRITE_TAC [absolutely_continuous], sufficient;
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Phase 5: Jordan variations as signed measures + absolute continuity    *)
(* ---------------------------------------------------------------------- *)

let JORDAN_POS_SIGNED_MEASURE = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu
     ==> signed_measure p (jordan_pos p mu)`,
  ("@binding:Probability/measure.ml:2028:4:JORDAN_POS_SIGNED_MEASURE:0", {miz|!(p :(A)prob_space) mu.
    signed_measure (p :(A)prob_space) mu
    ==> signed_measure (p :(A)prob_space)
        (jordan_pos (p :(A)prob_space) mu) [1]
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  signed_measure p mu ==> signed_measure p (jordan_pos p mu) [2]
  proof
    assume signed_measure p mu [3];
    {} INTER hahn_pos_set p mu = {} [4]
      by MIZ3_HOL_CONTEXT [""] (SET_TAC []),3;
    mu {} = (real_of_num 0) [5]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [signed_measure]),3;
    mu ({} INTER hahn_pos_set p mu) = (real_of_num 0) [6] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "{} INTER hahn_pos_set (p:A prob_space) mu = {}:A->bool")
  SUBST1_TAC),3,4,5;
    !(A:num->A->bool).
    (!(n:num).
    (A:num->A->bool) (n:num) IN
    (prob_events:(A)prob_space->(A->bool)->bool) (p:(A)prob_space)) /\
    (!(i:num) (j:num).
    ~((i:num) = (j:num))
    ==> (DISJOINT:(A->bool)->(A->bool)->bool) ((A:num->A->bool) (i:num))
       ((A:num->A->bool) (j:num)))
    ==> ((\(n:num).
        (mu:(A->bool)->real)
        ((A:num->A->bool) (n:num) INTER
         (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
         (p:(A)prob_space)
         (mu:(A->bool)->real))) real_sums
    (mu:(A->bool)->real)
    ((UNIONS:((A->bool)->bool)->A->bool)
    {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
    (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
    (p:(A)prob_space)
    (mu:(A->bool)->real)))
    ((from:num->num->bool) 0) [7]
    proof
      let A be num->A->bool;
      (!(i:num) (j:num).
           ~((i:num) = (j:num))
           ==> (DISJOINT:(A->bool)->(A->bool)->bool)
               ((A:num->A->bool) (i:num))
               ((A:num->A->bool) (j:num)))
      ==> (!(n:num).
               (A:num->A->bool) (n:num) IN
               (prob_events:(A)prob_space->(A->bool)->bool)
               (p:(A)prob_space))
      ==> ((\(n:num).
                (mu:(A->bool)->real)
                ((A:num->A->bool) (n:num) INTER
                 (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
                 (p:(A)prob_space)
                 (mu:(A->bool)->real))) real_sums
           (mu:(A->bool)->real)
           ((UNIONS:((A->bool)->bool)->A->bool)
            {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
            (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
            (p:(A)prob_space)
            (mu:(A->bool)->real)))
          ((from:num->num->bool) 0) [8]
      proof
        assume !i j. ~(i = j) ==> DISJOINT (A i) (A j) [9];
        assume !n. A n IN prob_events p [10];
        !(H:A->bool).
            (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
            (p:(A)prob_space)
            (mu:(A->bool)->real) =
            (H:A->bool)
            ==> ((\(n:num).
                      (mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                 (mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                  {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
                  (H:A->bool)))
                ((from:num->num->bool) 0) [11]
        proof
          let H be A->bool;
          assume hahn_pos_set p mu = H [12];
          hahn_pos_set p mu IN prob_events p [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HAHN_POS_SET_WORKS; positive_set]),3,10,9,12;
          H IN prob_events p [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "H"),3,10,9,12,13;
          (H:A->bool) IN
          (prob_events:(A)prob_space->(A->bool)->bool)
          (p:(A)prob_space)
          ==> ((\(n:num).
                    (mu:(A->bool)->real)
                    ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
               (mu:(A->bool)->real)
               ((UNIONS:((A->bool)->bool)->A->bool)
                {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
                (H:A->bool)))
              ((from:num->num->bool) 0) [15]
          proof
            assume H IN prob_events p [16];
            {a | ?n. a IN A n} INTER H = {a | ?n. a IN A n /\ a IN H} [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),3,10,9,12,16;
            UNIONS {A n | n IN (:num)} INTER H =
            UNIONS {A n INTER H | n IN (:num)} [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM; IN_INTER; IN_UNIV]),3,10,9,12,16,17;
            (mu:(A->bool)->real) {} = ((real_of_num:num->real) 0)
            ==> ((!(n:num).
                      (\(n:num).
                           (A:num->A->bool) (n:num) INTER (H:A->bool))
                      (n:num) IN
                      (prob_events:(A)prob_space->(A->bool)->bool)
                      (p:(A)prob_space)) /\
                 (!(i:num) (j:num).
                      ~((i:num) = (j:num))
                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                          ((\(n:num).
                                (A:num->A->bool) (n:num) INTER
                                (H:A->bool))
                          (i:num))
                          ((\(n:num).
                                (A:num->A->bool) (n:num) INTER
                                (H:A->bool))
                          (j:num)))
                 ==> ((\(n:num).
                           (mu:(A->bool)->real)
                           ((\(n:num).
                                 (A:num->A->bool) (n:num) INTER
                                 (H:A->bool))
                           (n:num))) real_sums
                      (mu:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      {(\(n:num).
                            (A:num->A->bool) (n:num) INTER (H:A->bool))
                       (n:num) | (n:num) IN (:num)}))
                     ((from:num->num->bool) 0))
            ==> ((\(n:num).
                      (mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                 (mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 {(A:num->A->bool) (n:num) INTER (H:A->bool) | 
                 (n:num) IN
                 (:num)}))
                ((from:num->num->bool) 0) [19]
            proof
              assume mu {} = (real_of_num 0) [20];
              !n. A n INTER H IN prob_events p [21]
              proof
                let n be num;
                A n IN prob_events p /\ H IN prob_events p [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,10,9,12,16,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),3,10,9,12,16,20,22;
              !i j. ~(i = j) ==> DISJOINT (A i INTER H) (A j INTER H) [23]
              proof
                let i j be num;
                ~(i = j) ==> DISJOINT (A i INTER H) (A j INTER H) [24]
                proof
                  assume ~(i = j) [25];
                  A i INTER A j = {}
                  ==> (A i INTER H) INTER A j INTER H = {} [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),3,10,12,16,20,25;
                  (~(i = j) ==> DISJOINT (A i) (A j))
                  ==> DISJOINT (A i INTER H) (A j INTER H) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DISJOINT]),3,10,12,16,20,25,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "i:num"; parse_term "j:num"]))),3,10,9,12,16,20,25,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,10,9,12,16,20,24;
              (!n. A n INTER H IN prob_events p) /\
              (!i j. ~(i = j) ==> DISJOINT (A i INTER H) (A j INTER H)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,9,12,16,20,21,23;
              ((\(n:num).
                    (mu:(A->bool)->real)
                    ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
               (mu:(A->bool)->real)
               ((UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) INTER (H:A->bool) | (n:num) IN
                                                             (:num)}))
              ((from:num->num->bool) 0)
              ==> ((\(n:num).
                        (mu:(A->bool)->real)
                        ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                   (mu:(A->bool)->real)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   {(A:num->A->bool) (n:num) INTER (H:A->bool) | 
                   (n:num) IN
                   (:num)}))
                  ((from:num->num->bool) 0) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,10,9,12,16,20;
              ((!(n:num).
                    (A:num->A->bool) (n:num) INTER (H:A->bool) IN
                    (prob_events:(A)prob_space->(A->bool)->bool)
                    (p:(A)prob_space)) /\
               (!(i:num) (j:num).
                    ~((i:num) = (j:num))
                    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                        ((A:num->A->bool) (i:num) INTER (H:A->bool))
                        ((A:num->A->bool) (j:num) INTER (H:A->bool)))
               ==> ((\(n:num).
                         (mu:(A->bool)->real)
                         ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                    (mu:(A->bool)->real)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    {(A:num->A->bool) (n:num) INTER (H:A->bool) | 
                    (n:num) IN
                    (:num)}))
                   ((from:num->num->bool) 0))
              ==> ((\(n:num).
                        (mu:(A->bool)->real)
                        ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                   (mu:(A->bool)->real)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   {(A:num->A->bool) (n:num) INTER (H:A->bool) | 
                   (n:num) IN
                   (:num)}))
                  ((from:num->num->bool) 0) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,10,9,12,16,20,28,29;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,10,9,12,16,20,30;
            (mu:(A->bool)->real) {} = ((real_of_num:num->real) 0) /\
            (!(A:num->A->bool).
                 (!(n:num).
                      (A:num->A->bool) (n:num) IN
                      (prob_events:(A)prob_space->(A->bool)->bool)
                      (p:(A)prob_space)) /\
                 (!(i:num) (j:num).
                      ~((i:num) = (j:num))
                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                          ((A:num->A->bool) (i:num))
                          ((A:num->A->bool) (j:num)))
                 ==> ((\(n:num).
                           (mu:(A->bool)->real)
                           ((A:num->A->bool) (n:num))) real_sums
                      (mu:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      {(A:num->A->bool) (n:num) | (n:num) IN (:num)}))
                     ((from:num->num->bool) 0))
            ==> ((\(n:num).
                      (mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
                 (mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 {(A:num->A->bool) (n:num) INTER (H:A->bool) | 
                 (n:num) IN
                 (:num)}))
                ((from:num->num->bool) 0) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) MP_TAC (SPEC (parse_term "\\n:num. (A:num->A->bool) n INTER H"))))),3,10,9,12,16,19;
            ((\(n:num).
                  (mu:(A->bool)->real)
                  ((A:num->A->bool) (n:num) INTER (H:A->bool))) real_sums
             (mu:(A->bool)->real)
             ((UNIONS:((A->bool)->bool)->A->bool)
             {(A:num->A->bool) (n:num) INTER (H:A->bool) | (n:num) IN
                                                           (:num)}))
            ((from:num->num->bool) 0) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure]))),3,10,9,12,16,31;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(A:num->A->bool) n | n IN (:num)} INTER H =\n    UNIONS {A n INTER H | n IN (:num)}:A->bool")
  SUBST1_TAC),3,10,9,12,16,18,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "H:A->bool IN prob_events p") ASSUME_TAC),3,10,9,12,14,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "H = hahn_pos_set (p:A prob_space) mu")),3,10,9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,8;
    (mu:(A->bool)->real)
    ({} INTER
    (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool) (p:(A)prob_space)
    (mu:(A->bool)->real)) =
    ((real_of_num:num->real) 0) /\
    (!(A:num->A->bool).
    (!(n:num).
    (A:num->A->bool) (n:num) IN
    (prob_events:(A)prob_space->(A->bool)->bool) (p:(A)prob_space)) /\
    (!(i:num) (j:num).
    ~((i:num) = (j:num))
    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
        ((A:num->A->bool) (i:num))
        ((A:num->A->bool) (j:num)))
    ==> ((\(n:num).
         (mu:(A->bool)->real)
         ((A:num->A->bool) (n:num) INTER
          (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
          (p:(A)prob_space)
          (mu:(A->bool)->real))) real_sums
    (mu:(A->bool)->real)
    ((UNIONS:((A->bool)->bool)->A->bool)
     {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
     (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
     (p:(A)prob_space)
     (mu:(A->bool)->real)))
    ((from:num->num->bool) 0)) [33]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [signed_measure; jordan_pos]),3,33;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let JORDAN_NEG_SIGNED_MEASURE = Miz3_inline.prove
 (`!p:A prob_space mu. signed_measure p mu
     ==> signed_measure p (jordan_neg p mu)`,
  ("@binding:Probability/measure.ml:2060:4:JORDAN_NEG_SIGNED_MEASURE:0", {miz|!(p :(A)prob_space) mu.
    signed_measure (p :(A)prob_space) mu
    ==> signed_measure (p :(A)prob_space)
        (jordan_neg (p :(A)prob_space) mu) [1]
proof
  let p be (A)prob_space;
  let mu be (A->bool)->real;
  signed_measure p mu ==> signed_measure p (jordan_neg p mu) [2]
  proof
    assume signed_measure p mu [3];
    mu {} = (real_of_num 0) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [signed_measure]),3;
    real_neg (real_of_num 0) = (real_of_num 0) [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_NEG_0]),3;
    real_neg (mu {}) = (real_of_num 0) [6]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "(mu:(A->bool)->real) {} = &0") SUBST1_TAC),3,4,5;
    real_neg (mu ({} INTER (prob_carrier p DIFF hahn_pos_set p mu))) =
    (real_of_num 0) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INTER_EMPTY; REAL_NEG_0]),3,6;
    !(A:num->A->bool).
    (!(n:num).
    (A:num->A->bool) (n:num) IN
    (prob_events:(A)prob_space->(A->bool)->bool) (p:(A)prob_space)) /\
    (!(i:num) (j:num).
    ~((i:num) = (j:num))
    ==> (DISJOINT:(A->bool)->(A->bool)->bool) ((A:num->A->bool) (i:num))
       ((A:num->A->bool) (j:num)))
    ==> ((\(n:num).
        (real_neg:real->real)
        ((mu:(A->bool)->real)
        ((A:num->A->bool) (n:num) INTER
         ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
          (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
          (p:(A)prob_space)
          (mu:(A->bool)->real))))) real_sums
    (real_neg:real->real)
    ((mu:(A->bool)->real)
    ((UNIONS:((A->bool)->bool)->A->bool)
    {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
    ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
     (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
     (p:(A)prob_space)
     (mu:(A->bool)->real)))))
    ((from:num->num->bool) 0) [8]
    proof
      let A be num->A->bool;
      (!(i:num) (j:num).
           ~((i:num) = (j:num))
           ==> (DISJOINT:(A->bool)->(A->bool)->bool)
               ((A:num->A->bool) (i:num))
               ((A:num->A->bool) (j:num)))
      ==> (!(n:num).
               (A:num->A->bool) (n:num) IN
               (prob_events:(A)prob_space->(A->bool)->bool)
               (p:(A)prob_space))
      ==> ((\(n:num).
                (real_neg:real->real)
                ((mu:(A->bool)->real)
                ((A:num->A->bool) (n:num) INTER
                 ((prob_carrier:(A)prob_space->A->bool)
                  (p:(A)prob_space) DIFF
                  (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
                  (p:(A)prob_space)
                  (mu:(A->bool)->real))))) real_sums
           (real_neg:real->real)
           ((mu:(A->bool)->real)
           ((UNIONS:((A->bool)->bool)->A->bool)
            {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
            ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
             (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
             (p:(A)prob_space)
             (mu:(A->bool)->real)))))
          ((from:num->num->bool) 0) [9]
      proof
        assume !i j. ~(i = j) ==> DISJOINT (A i) (A j) [10];
        assume !n. A n IN prob_events p [11];
        !(N:A->bool).
            (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
            (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
            (p:(A)prob_space)
            (mu:(A->bool)->real) =
            (N:A->bool)
            ==> ((\(n:num).
                      (real_neg:real->real)
                      ((mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (N:A->bool)))) real_sums
                 (real_neg:real->real)
                 ((mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                  {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
                  (N:A->bool))))
                ((from:num->num->bool) 0) [12]
        proof
          let N be A->bool;
          assume prob_carrier p DIFF hahn_pos_set p mu = N [13];
          prob_carrier p DIFF hahn_pos_set p mu IN prob_events p [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HAHN_POS_SET_WORKS; negative_set]),3,11,10,13;
          N IN prob_events p [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "N"),3,11,10,13,14;
          (N:A->bool) IN
          (prob_events:(A)prob_space->(A->bool)->bool)
          (p:(A)prob_space)
          ==> ((\(n:num).
                    (real_neg:real->real)
                    ((mu:(A->bool)->real)
                    ((A:num->A->bool) (n:num) INTER (N:A->bool)))) real_sums
               (real_neg:real->real)
               ((mu:(A->bool)->real)
               ((UNIONS:((A->bool)->bool)->A->bool)
                {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
                (N:A->bool))))
              ((from:num->num->bool) 0) [16]
          proof
            assume N IN prob_events p [17];
            {a | ?n. a IN A n} INTER N = {a | ?n. a IN A n /\ a IN N} [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (SET_TAC []),3,11,10,13,17;
            UNIONS {A n | n IN (:num)} INTER N =
            UNIONS {A n INTER N | n IN (:num)} [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC; IN_ELIM_THM; IN_INTER; IN_UNIV]),3,11,10,13,17,18;
            (mu:(A->bool)->real) {} = ((real_of_num:num->real) 0)
            ==> ((!(n:num).
                      (\(n:num).
                           (A:num->A->bool) (n:num) INTER (N:A->bool))
                      (n:num) IN
                      (prob_events:(A)prob_space->(A->bool)->bool)
                      (p:(A)prob_space)) /\
                 (!(i:num) (j:num).
                      ~((i:num) = (j:num))
                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                          ((\(n:num).
                                (A:num->A->bool) (n:num) INTER
                                (N:A->bool))
                          (i:num))
                          ((\(n:num).
                                (A:num->A->bool) (n:num) INTER
                                (N:A->bool))
                          (j:num)))
                 ==> ((\(n:num).
                           (mu:(A->bool)->real)
                           ((\(n:num).
                                 (A:num->A->bool) (n:num) INTER
                                 (N:A->bool))
                           (n:num))) real_sums
                      (mu:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      {(\(n:num).
                            (A:num->A->bool) (n:num) INTER (N:A->bool))
                       (n:num) | (n:num) IN (:num)}))
                     ((from:num->num->bool) 0))
            ==> ((\(n:num).
                      (mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
                 (mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 {(A:num->A->bool) (n:num) INTER (N:A->bool) | 
                 (n:num) IN
                 (:num)}))
                ((from:num->num->bool) 0) [20]
            proof
              assume mu {} = (real_of_num 0) [21];
              !n. A n INTER N IN prob_events p [22]
              proof
                let n be num;
                A n IN prob_events p /\ N IN prob_events p [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,11,10,13,17,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),3,11,10,13,17,21,23;
              !i j. ~(i = j) ==> DISJOINT (A i INTER N) (A j INTER N) [24]
              proof
                let i j be num;
                ~(i = j) ==> DISJOINT (A i INTER N) (A j INTER N) [25]
                proof
                  assume ~(i = j) [26];
                  A i INTER A j = {}
                  ==> (A i INTER N) INTER A j INTER N = {} [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),3,11,13,17,21,26;
                  (~(i = j) ==> DISJOINT (A i) (A j))
                  ==> DISJOINT (A i INTER N) (A j INTER N) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DISJOINT]),3,11,13,17,21,26,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "i:num"; parse_term "j:num"]))),3,11,10,13,17,21,26,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,11,10,13,17,21,25;
              (!n. A n INTER N IN prob_events p) /\
              (!i j. ~(i = j) ==> DISJOINT (A i INTER N) (A j INTER N)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,11,10,13,17,21,22,24;
              ((\(n:num).
                    (mu:(A->bool)->real)
                    ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
               (mu:(A->bool)->real)
               ((UNIONS:((A->bool)->bool)->A->bool)
               {(A:num->A->bool) (n:num) INTER (N:A->bool) | (n:num) IN
                                                             (:num)}))
              ((from:num->num->bool) 0)
              ==> ((\(n:num).
                        (mu:(A->bool)->real)
                        ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
                   (mu:(A->bool)->real)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   {(A:num->A->bool) (n:num) INTER (N:A->bool) | 
                   (n:num) IN
                   (:num)}))
                  ((from:num->num->bool) 0) [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),3,11,10,13,17,21;
              ((!(n:num).
                    (A:num->A->bool) (n:num) INTER (N:A->bool) IN
                    (prob_events:(A)prob_space->(A->bool)->bool)
                    (p:(A)prob_space)) /\
               (!(i:num) (j:num).
                    ~((i:num) = (j:num))
                    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                        ((A:num->A->bool) (i:num) INTER (N:A->bool))
                        ((A:num->A->bool) (j:num) INTER (N:A->bool)))
               ==> ((\(n:num).
                         (mu:(A->bool)->real)
                         ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
                    (mu:(A->bool)->real)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    {(A:num->A->bool) (n:num) INTER (N:A->bool) | 
                    (n:num) IN
                    (:num)}))
                   ((from:num->num->bool) 0))
              ==> ((\(n:num).
                        (mu:(A->bool)->real)
                        ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
                   (mu:(A->bool)->real)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   {(A:num->A->bool) (n:num) INTER (N:A->bool) | 
                   (n:num) IN
                   (:num)}))
                  ((from:num->num->bool) 0) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,11,10,13,17,21,29,30;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,11,10,13,17,21,31;
            (mu:(A->bool)->real) {} = ((real_of_num:num->real) 0) /\
            (!(A:num->A->bool).
                 (!(n:num).
                      (A:num->A->bool) (n:num) IN
                      (prob_events:(A)prob_space->(A->bool)->bool)
                      (p:(A)prob_space)) /\
                 (!(i:num) (j:num).
                      ~((i:num) = (j:num))
                      ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                          ((A:num->A->bool) (i:num))
                          ((A:num->A->bool) (j:num)))
                 ==> ((\(n:num).
                           (mu:(A->bool)->real)
                           ((A:num->A->bool) (n:num))) real_sums
                      (mu:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      {(A:num->A->bool) (n:num) | (n:num) IN (:num)}))
                     ((from:num->num->bool) 0))
            ==> ((\(n:num).
                      (mu:(A->bool)->real)
                      ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
                 (mu:(A->bool)->real)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 {(A:num->A->bool) (n:num) INTER (N:A->bool) | 
                 (n:num) IN
                 (:num)}))
                ((from:num->num->bool) 0) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC
     ((o) MP_TAC (SPEC (parse_term "\\n:num. (A:num->A->bool) n INTER N"))))),3,11,10,13,17,20;
            ((\(n:num).
                  (mu:(A->bool)->real)
                  ((A:num->A->bool) (n:num) INTER (N:A->bool))) real_sums
             (mu:(A->bool)->real)
             ((UNIONS:((A->bool)->bool)->A->bool)
             {(A:num->A->bool) (n:num) INTER (N:A->bool) | (n:num) IN
                                                           (:num)}))
            ((from:num->num->bool) 0) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [signed_measure]))),3,11,10,13,17,32;
            ((\(n:num).
                  (sum:(num->bool)->(num->real)->real)
                  ((from:num->num->bool) 0 INTER (0..(n:num)))
                  (\(n:num).
                       (mu:(A->bool)->real)
                       ((A:num->A->bool) (n:num) INTER (N:A->bool)))) --->
             (mu:(A->bool)->real)
             ((UNIONS:((A->bool)->bool)->A->bool)
             {(A:num->A->bool) (n:num) INTER (N:A->bool) | (n:num) IN
                                                           (:num)}))
            (sequentially:(num)net) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_sums]),3,11,10,13,17,33;
            ((\(n:num).
                  (real_neg:real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   ((from:num->num->bool) 0 INTER (0..(n:num)))
                  (\(n:num).
                       (mu:(A->bool)->real)
                       ((A:num->A->bool) (n:num) INTER (N:A->bool))))) --->
             (real_neg:real->real)
             ((mu:(A->bool)->real)
             ((UNIONS:((A->bool)->bool)->A->bool)
             {(A:num->A->bool) (n:num) INTER (N:A->bool) | (n:num) IN
                                                           (:num)})))
            (sequentially:(num)net) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REALLIM_NEG),3,11,10,13,17,34;
            ((\(n:num).
                  (real_neg:real->real)
                  ((mu:(A->bool)->real)
                  ((A:num->A->bool) (n:num) INTER (N:A->bool)))) real_sums
             (real_neg:real->real)
             ((mu:(A->bool)->real)
             ((UNIONS:((A->bool)->bool)->A->bool)
             {(A:num->A->bool) (n:num) INTER (N:A->bool) | (n:num) IN
                                                           (:num)})))
            ((from:num->num->bool) 0) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sums; SUM_NEG]),3,11,10,13,17,35;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(A:num->A->bool) n | n IN (:num)} INTER N =\n    UNIONS {A n INTER N | n IN (:num)}:A->bool")
  SUBST1_TAC),3,11,10,13,17,19,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "N:A->bool IN prob_events p") ASSUME_TAC),3,11,10,13,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term "N = prob_carrier (p:A prob_space) DIFF hahn_pos_set p mu")),3,11,10,12;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,9;
    (real_neg:real->real)
    ((mu:(A->bool)->real)
    ({} INTER
    ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
    (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool) (p:(A)prob_space)
    (mu:(A->bool)->real)))) =
    ((real_of_num:num->real) 0) /\
    (!(A:num->A->bool).
    (!(n:num).
    (A:num->A->bool) (n:num) IN
    (prob_events:(A)prob_space->(A->bool)->bool) (p:(A)prob_space)) /\
    (!(i:num) (j:num).
    ~((i:num) = (j:num))
    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
        ((A:num->A->bool) (i:num))
        ((A:num->A->bool) (j:num)))
    ==> ((\(n:num).
         (real_neg:real->real)
         ((mu:(A->bool)->real)
         ((A:num->A->bool) (n:num) INTER
          ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
           (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
           (p:(A)prob_space)
           (mu:(A->bool)->real))))) real_sums
    (real_neg:real->real)
    ((mu:(A->bool)->real)
    ((UNIONS:((A->bool)->bool)->A->bool)
     {(A:num->A->bool) (n:num) | (n:num) IN (:num)} INTER
     ((prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) DIFF
      (hahn_pos_set:(A)prob_space->((A->bool)->real)->A->bool)
      (p:(A)prob_space)
      (mu:(A->bool)->real)))))
    ((from:num->num->bool) 0)) [37]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [signed_measure; jordan_neg]),3,37;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let JORDAN_POS_ABSOLUTELY_CONTINUOUS = Miz3_inline.prove
 (`!p:A prob_space mu.
     absolutely_continuous p mu
     ==> absolutely_continuous p (jordan_pos p mu)`,
  ("@binding:Probability/measure.ml:2095:4:JORDAN_POS_ABSOLUTELY_CONTINUOUS:0", {miz|!(p:(A)prob_space) mu. (absolutely_continuous p mu
==> absolutely_continuous p (jordan_pos p mu))
proof
  now [first]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp2];
    thus signed_measure p (jordan_pos p mu) by ASM_MESON_TAC [JORDAN_POS_SIGNED_MEASURE], hyp, hyp2;
  end;
  now [second]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let A be A->bool;
    assume signed_measure p mu [hyp3];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp4];
    assume A IN prob_events p [hyp5];
    assume prob p A = &0 [hyp6];
    thus jordan_pos p mu A = &0
    proof
      A INTER hahn_pos_set p mu IN prob_events p /\
      prob p (A INTER hahn_pos_set p mu) = &0 [sufficient3]
      proof
        A INTER hahn_pos_set p mu IN prob_events p [fact]
        proof
          A IN prob_events p /\ hahn_pos_set p mu IN prob_events p [sufficient6] by ASM_MESON_TAC [HAHN_POS_SET_WORKS; positive_set], hyp3, hyp5, hyp6;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient6;
        thus A INTER hahn_pos_set p mu IN prob_events p by ASM_REWRITE_TAC [], fact;
        thus prob p (A INTER hahn_pos_set p mu) = &0
        proof
          &0 <= prob p (A INTER hahn_pos_set p mu) [first2] by ASM_MESON_TAC [PROB_POSITIVE], hyp3, hyp5, hyp6, fact;
          &0 <= prob p (A INTER hahn_pos_set p mu)
          ==> prob p (A INTER hahn_pos_set p mu) = &0 [second2]
          proof
            prob p (A INTER hahn_pos_set p mu) <= prob p A [first3]
            proof
              A INTER hahn_pos_set p mu IN prob_events p /\
              A IN prob_events p /\
              A INTER hahn_pos_set p mu SUBSET A [sufficient4] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp3, hyp5, hyp6, fact;
            qed by MATCH_MP_TAC PROB_MONO, sufficient4;
            prob p (A INTER hahn_pos_set p mu) <= prob p A
            ==> &0 <= prob p (A INTER hahn_pos_set p mu)
            ==> prob p (A INTER hahn_pos_set p mu) = &0 [second3]
            proof
              prob p A = &0
              ==> prob p (A INTER hahn_pos_set p mu) <= prob p A
              ==> &0 <= prob p (A INTER hahn_pos_set p mu)
              ==> prob p (A INTER hahn_pos_set p mu) = &0 [sufficient5] by REAL_ARITH_TAC, hyp3, hyp5, fact;
            qed by MATCH_MP_TAC, sufficient5, hyp6;
          qed by SUBGOAL_THEN
            `prob (p:A prob_space) (A INTER hahn_pos_set p mu)
               <= prob p A`
            MP_TAC, hyp3, hyp5, hyp6, fact, first3, second3;
        qed by SUBGOAL_THEN
          `&0 <= prob (p:A prob_space)
             (A INTER hahn_pos_set p mu)`
          MP_TAC, hyp3, hyp5, hyp6, fact, first2, second2;
      end;
      mu (A INTER hahn_pos_set p mu) = &0 [sufficient2] by FIRST_X_ASSUM MATCH_MP_TAC, hyp3, hyp4, hyp5, hyp6, sufficient3;
    qed by REWRITE_TAC [jordan_pos], sufficient2;
  end;
  forall (p :(A)prob_space) mu.
      signed_measure (p :(A)prob_space) mu /\
      (forall A.
           A IN prob_events (p :(A)prob_space) /\
           prob (p :(A)prob_space) A = &0
           ==> mu A = &0)
      ==> signed_measure (p :(A)prob_space)
          (jordan_pos (p :(A)prob_space) mu) /\
          (forall A.
               A IN prob_events (p :(A)prob_space) /\
               prob (p :(A)prob_space) A = &0
               ==> jordan_pos (p :(A)prob_space) mu A = &0) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [absolutely_continuous], sufficient;
|miz}));;

let JORDAN_NEG_ABSOLUTELY_CONTINUOUS = Miz3_inline.prove
 (`!p:A prob_space mu.
     absolutely_continuous p mu
     ==> absolutely_continuous p (jordan_neg p mu)`,
  ("@binding:Probability/measure.ml:2118:4:JORDAN_NEG_ABSOLUTELY_CONTINUOUS:0", {miz|!(p:(A)prob_space) mu. (absolutely_continuous p mu
==> absolutely_continuous p (jordan_neg p mu))
proof
  now [first]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    assume signed_measure p mu [hyp];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp2];
    thus signed_measure p (jordan_neg p mu) by ASM_MESON_TAC [JORDAN_NEG_SIGNED_MEASURE], hyp, hyp2;
  end;
  now [second]
    let p be (A)prob_space;
    let mu be (A->bool)->real;
    let A be A->bool;
    assume signed_measure p mu [hyp3];
    assume forall A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0 [hyp4];
    assume A IN prob_events p [hyp5];
    assume prob p A = &0 [hyp6];
    thus jordan_neg p mu A = &0
    proof
      A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
      prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient3]
      proof
        A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p [fact]
        proof
          A IN prob_events p /\
          prob_carrier p DIFF hahn_pos_set p mu IN prob_events p [sufficient6] by ASM_MESON_TAC [HAHN_POS_SET_WORKS; negative_set], hyp3, hyp5, hyp6;
        qed by MATCH_MP_TAC PROB_INTER_IN_EVENTS, sufficient6;
        thus A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p by ASM_REWRITE_TAC [], fact;
        thus prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0
        proof
          &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) [first2] by ASM_MESON_TAC [PROB_POSITIVE], hyp3, hyp5, hyp6, fact;
          &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
          ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [second2]
          proof
            prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A [first3]
            proof
              A INTER (prob_carrier p DIFF hahn_pos_set p mu) IN prob_events p /\
              A IN prob_events p /\
              A INTER (prob_carrier p DIFF hahn_pos_set p mu) SUBSET A [sufficient4] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp3, hyp5, hyp6, fact;
            qed by MATCH_MP_TAC PROB_MONO, sufficient4;
            prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A
            ==> &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
            ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [second3]
            proof
              prob p A = &0
              ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <=
                  prob p A
              ==> &0 <= prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu))
              ==> prob p (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient5] by REAL_ARITH_TAC, hyp3, hyp5, fact;
            qed by MATCH_MP_TAC, sufficient5, hyp6;
          qed by SUBGOAL_THEN
            `prob (p:A prob_space)
               (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A`
            MP_TAC, hyp3, hyp5, hyp6, fact, first3, second3;
        qed by SUBGOAL_THEN
          `&0 <= prob (p:A prob_space)
             (A INTER (prob_carrier p DIFF hahn_pos_set p mu))`
          MP_TAC, hyp3, hyp5, hyp6, fact, first2, second2;
      end;
      mu (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) = &0 [sufficient2] by FIRST_X_ASSUM MATCH_MP_TAC, hyp3, hyp4, hyp5, hyp6, sufficient3;
    qed by REWRITE_TAC [jordan_neg; REAL_ARITH `--x = &0 <=> x = &0`], sufficient2;
  end;
  forall (p :(A)prob_space) mu.
      signed_measure (p :(A)prob_space) mu /\
      (forall A.
           A IN prob_events (p :(A)prob_space) /\
           prob (p :(A)prob_space) A = &0
           ==> mu A = &0)
      ==> signed_measure (p :(A)prob_space)
          (jordan_neg (p :(A)prob_space) mu) /\
          (forall A.
               A IN prob_events (p :(A)prob_space) /\
               prob (p :(A)prob_space) A = &0
               ==> jordan_neg (p :(A)prob_space) mu A = &0) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [absolutely_continuous], sufficient;
|miz}));;

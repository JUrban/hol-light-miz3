(* ========================================================================= *)
(* Some special/counterintuive/weird topological spaces for counterexamples. *)
(* ========================================================================= *)

needs "Multivariate/metric.ml";;

(* ------------------------------------------------------------------------- *)
(* The indiscrete (trivial) topology.                                        *)
(* ------------------------------------------------------------------------- *)

let indiscrete_topology = new_definition
 `indiscrete_topology (u:A->bool) = topology {{},u}`;;

let OPEN_IN_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        open_in (indiscrete_topology u) s <=> s = {} \/ s = u`,
  ("@binding:Multivariate/specialtopologies.ml:14:4:OPEN_IN_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  istopology {{}, u} [first]
  proof
    {} IN {{}, u} /\
    (forall s.
         s IN {{}, u} ==> (forall t. t IN {{}, u} ==> s INTER t IN {{}, u})) /\
    (forall k. k SUBSET {{}, u} ==> UNIONS k IN {{}, u}) [sufficient3] by REWRITE_TAC [FORALL_IN_INSERT; NOT_IN_EMPTY; FORALL_SUBSET_INSERT; UNIONS_INSERT; SUBSET_EMPTY; FORALL_UNWIND_THM2; UNIONS_0; UNION_EMPTY; INTER_EMPTY; INTER_IDEMPOT; IN_INSERT];
  qed by REWRITE_TAC [istopology; IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient3;
  open_in (topology {{}, u}) = {{}, u}
  ==> (open_in (topology {{}, u}) s <=> s = {} \/ s = u) [second]
  proof
    {{}, u} s <=> s = {} \/ s = u [sufficient4] by (GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]);
  qed by DISCH_THEN SUBST1_TAC, sufficient4;
  (istopology {{}, u} ==> open_in (topology {{}, u}) = {{}, u})
  ==> (open_in (topology {{}, u}) s <=> s = {} \/ s = u) [sufficient2] by ANTS_TAC, first, second;
  open_in (topology {{}, u}) s <=> s = {} \/ s = u [sufficient] by W
    ((o)
       ((o)
          ((o)
             ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE)
                (PART_MATCH ((o) lhand rand) (CONJUNCT2 topology_tybij))) rator)
          lhand) snd), sufficient2;
qed by REWRITE_TAC [indiscrete_topology], sufficient;
|miz}));;

let TOPSPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. topspace(indiscrete_topology u) = u`,
  ("@binding:Multivariate/specialtopologies.ml:29:4:TOPSPACE_INDISCRETE_TOPOLOGY:0", {miz|!(u:A->bool). (topspace (indiscrete_topology u) = u) by (REWRITE_TAC [topspace; OPEN_IN_INDISCRETE_TOPOLOGY] THEN SET_TAC []);
|miz}));;

let CLOSED_IN_INDISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u s:A->bool.
        closed_in (indiscrete_topology u) s <=> s = {} \/ s = u`,
  ("@binding:Multivariate/specialtopologies.ml:33:4:CLOSED_IN_INDISCRETE_TOPOLOGY:0", {miz|!(u:A->bool) s. (closed_in (indiscrete_topology u) s <=> s = {} \/ s = u) by (REWRITE_TAC
  [closed_in; OPEN_IN_INDISCRETE_TOPOLOGY; TOPSPACE_INDISCRETE_TOPOLOGY] THEN SET_TAC []);
|miz}));;

let SUBTOPOLOGY_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        subtopology (indiscrete_topology u) s =
        indiscrete_topology (u INTER s)`,
  ("@binding:Multivariate/specialtopologies.ml:40:4:SUBTOPOLOGY_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  forall s'.
      open_in (subtopology (indiscrete_topology u) s) s' <=>
      open_in (indiscrete_topology (u INTER s)) s' [sufficient]
  proof
    let s' be A->bool;
    s' IN {s INTER t | t IN {{}, u}} <=> s' IN {{}, u INTER s} [sufficient4] by REWRITE_TAC [SIMPLE_IMAGE; IMAGE_CLAUSES; INTER_EMPTY; INTER_COMM];
    s' IN {s INTER t | t = {} \/ t = u} <=> s' = {} \/ s' = u INTER s [sufficient3] by ONCE_REWRITE_TAC [SET_RULE `x = a \/ x = b <=> x IN {a,b}`], sufficient4;
    s' IN {s INTER t | open_in (indiscrete_topology u) t} <=>
    open_in (indiscrete_topology (u INTER s)) s' [sufficient2] by REWRITE_TAC [OPEN_IN_INDISCRETE_TOPOLOGY], sufficient3;
  qed by REWRITE_TAC [OPEN_IN_SUBTOPOLOGY_ALT], sufficient2;
qed by REWRITE_TAC [TOPOLOGY_EQ], sufficient;
|miz}));;

let COMPACT_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. compact_space (indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:51:4:COMPACT_SPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  forall U.
      (forall u'. u' IN U ==> u' = {} \/ u' = u) /\
      UNIONS U = topspace (indiscrete_topology u)
      ==> (exists V.
               FINITE V /\
               V SUBSET U /\
               UNIONS V = topspace (indiscrete_topology u)) [sufficient]
  proof
    let U be (A->bool)->bool;
    assume (forall u'. u' IN U ==> u' = {} \/ u' = u) /\
    UNIONS U = topspace (indiscrete_topology u) [hyp];
    take U;
    exists t. FINITE t /\ U SUBSET t [sufficient3]
    proof
      take {{}, u};
      U SUBSET {{}, u} [sufficient4] by (GEN_REWRITE_TAC I [SUBSET] THEN ASM_REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY]), hyp;
    qed by REWRITE_TAC [FINITE_INSERT; FINITE_EMPTY], sufficient4;
    FINITE U [sufficient2] by MATCH_MP_TAC FINITE_SUBSET, sufficient3;
  qed by ASM_REWRITE_TAC [SUBSET_REFL], hyp, sufficient2;
qed by REWRITE_TAC [COMPACT_SPACE; OPEN_IN_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let COMPACT_IN_INDISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u s:A->bool.
        compact_in (indiscrete_topology u) s <=> s SUBSET u`,
  ("@binding:Multivariate/specialtopologies.ml:60:4:COMPACT_IN_INDISCRETE_TOPOLOGY:0", {miz|!(u:A->bool) s. (compact_in (indiscrete_topology u) s <=> s SUBSET u) by REWRITE_TAC [COMPACT_IN_SUBSPACE; TOPSPACE_INDISCRETE_TOPOLOGY; SUBTOPOLOGY_INDISCRETE_TOPOLOGY; COMPACT_SPACE_INDISCRETE_TOPOLOGY];
|miz}));;

let LOCALLY_COMPACT_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. locally_compact_space (indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:67:4:LOCALLY_COMPACT_SPACE_INDISCRETE_TOPOLOGY:0", {miz|by SIMP_TAC
  [COMPACT_IMP_LOCALLY_COMPACT_SPACE; COMPACT_SPACE_INDISCRETE_TOPOLOGY];
|miz}));;

let COMPLETELY_REGULAR_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. completely_regular_space(indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:72:4:COMPLETELY_REGULAR_SPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  forall u (x :A).
      (x :A) IN u
      ==> (exists f.
               continuous_map
               (indiscrete_topology u,
                subtopology euclideanreal (real_interval [&0,&1]))
               f /\
               f (x :A) = &0 /\
               (forall (x :A). (x :A) IN {} ==> f (x :A) = &1)) [sufficient3]
  proof
    let u be A->bool;
    let x be A;
    assume x IN u [hyp];
    take (\(x :A). ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))));
  qed by REWRITE_TAC [CONTINUOUS_MAP_CONST; NOT_IN_EMPTY; TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY; ENDS_IN_UNIT_REAL_INTERVAL];
  forall u (s :A->bool) x.
      (s :A->bool) = {} /\ x IN u
      ==> (exists f.
               continuous_map
               (indiscrete_topology u,
                subtopology euclideanreal (real_interval [&0,&1]))
               f /\
               f x = &0 /\
               (forall x. x IN (s :A->bool) ==> f x = &1)) [sufficient2] by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2], sufficient3;
  forall u (s :A->bool) x.
      ((s :A->bool) = {} \/ (s :A->bool) = u) /\ x IN u DIFF (s :A->bool)
      ==> (exists f.
               continuous_map
               (indiscrete_topology u,
                subtopology euclideanreal (real_interval [&0,&1]))
               f /\
               f x = &0 /\
               (forall x. x IN (s :A->bool) ==> f x = &1)) [sufficient] by REWRITE_TAC
    [SET_RULE
       `(s = {} \/ s = u) /\ x IN u DIFF s <=> s = {} /\ x IN u`], sufficient2;
qed by REWRITE_TAC
  [completely_regular_space;
  CLOSED_IN_INDISCRETE_TOPOLOGY;
  TOPSPACE_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let REGULAR_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. regular_space(indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:85:4:REGULAR_SPACE_INDISCRETE_TOPOLOGY:0", {miz|by SIMP_TAC
  [COMPLETELY_REGULAR_IMP_REGULAR_SPACE;
  COMPLETELY_REGULAR_SPACE_INDISCRETE_TOPOLOGY];
|miz}));;

let T1_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. t1_space(indiscrete_topology u) <=> ?a. u SUBSET {a}`,
  ("@binding:Multivariate/specialtopologies.ml:90:4:T1_SPACE_INDISCRETE_TOPOLOGY:0", {miz|!(u:A->bool). (t1_space (indiscrete_topology u) <=> (exists a. u SUBSET {a})) by (REWRITE_TAC
  [T1_SPACE_CLOSED_IN_SING;
  TOPSPACE_INDISCRETE_TOPOLOGY;
  CLOSED_IN_INDISCRETE_TOPOLOGY] THEN SET_TAC []);
|miz}));;

let T0_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. t0_space(indiscrete_topology u) <=> ?a. u SUBSET {a}`,
  ("@binding:Multivariate/specialtopologies.ml:96:4:T0_SPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  (forall x y.
       x IN u /\ y IN u /\ ~(x = y)
       ==> (exists u'.
                u' = {} /\ ~(x IN u' <=> y IN u') \/
                u' = u /\ ~(x IN u' <=> y IN u'))) <=>
  (exists a. u SUBSET {a}) [sufficient2] by (SIMP_TAC [EXISTS_OR_THM; UNWIND_THM2; NOT_IN_EMPTY] THEN SET_TAC []);
  (forall x y.
       x IN topspace (indiscrete_topology u) /\
       y IN topspace (indiscrete_topology u) /\
       ~(x = y)
       ==> (exists u'. (u' = {} \/ u' = u) /\ ~(x IN u' <=> y IN u'))) <=>
  (exists a. u SUBSET {a}) [sufficient] by REWRITE_TAC [TOPSPACE_INDISCRETE_TOPOLOGY; RIGHT_OR_DISTRIB], sufficient2;
qed by REWRITE_TAC [t0_space; OPEN_IN_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let HAUSDORFF_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. hausdorff_space(indiscrete_topology u) <=> ?a. u SUBSET {a}`,
  ("@binding:Multivariate/specialtopologies.ml:102:4:HAUSDORFF_SPACE_INDISCRETE_TOPOLOGY:0", {miz|by MESON_TAC
  [REGULAR_T1_EQ_HAUSDORFF_SPACE;
  REGULAR_SPACE_INDISCRETE_TOPOLOGY;
  T1_SPACE_INDISCRETE_TOPOLOGY];
|miz}));;

let NORMAL_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. normal_space(indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:107:4:NORMAL_SPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  forall s t.
      s = {} /\ (t = {} /\ DISJOINT s t \/ t = u /\ DISJOINT s t) \/
      s = u /\ (t = {} /\ DISJOINT s t \/ t = u /\ DISJOINT s t)
      ==> (exists u'.
               u' = {} /\
               ((exists v.
                     v = {} /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v) \/
                (exists v.
                     v = u /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v))) \/
          (exists u'.
               u' = u /\
               ((exists v.
                     v = {} /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v) \/
                (exists v.
                     v = u /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v))) [sufficient3] by (REWRITE_TAC [UNWIND_THM2] THEN SET_TAC []);
  forall s t.
      s = {} /\ (t = {} /\ DISJOINT s t \/ t = u /\ DISJOINT s t) \/
      s = u /\ (t = {} /\ DISJOINT s t \/ t = u /\ DISJOINT s t)
      ==> (exists u' v.
               u' = {} /\
               (v = {} /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v \/
                v = u /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v) \/
               u' = u /\
               (v = {} /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v \/
                v = u /\ s SUBSET u' /\ t SUBSET v /\ DISJOINT u' v)) [sufficient2] by REWRITE_TAC [EXISTS_OR_THM; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM], sufficient3;
  forall s t.
      (s = {} \/ s = u) /\ (t = {} \/ t = u) /\ DISJOINT s t
      ==> (exists u' v.
               open_in (indiscrete_topology u) u' /\
               open_in (indiscrete_topology u) v /\
               s SUBSET u' /\
               t SUBSET v /\
               DISJOINT u' v) [sufficient] by REWRITE_TAC [OPEN_IN_INDISCRETE_TOPOLOGY; RIGHT_OR_DISTRIB], sufficient2;
qed by REWRITE_TAC [normal_space; CLOSED_IN_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let DERIVED_SET_OF_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        (indiscrete_topology u) derived_set_of s =
        if ?a. u INTER s SUBSET {a} then if DISJOINT u s then {} else u DIFF s
        else u`,
  ("@binding:Multivariate/specialtopologies.ml:114:4:DERIVED_SET_OF_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  now [sufficient6]
    let s be A->bool;
    thus s SUBSET u
    ==> indiscrete_topology u derived_set_of s =
        (if exists a. s SUBSET {a}
         then if s = {} then {} else u DIFF s
         else u)
    proof
      assume s SUBSET u [hyp];
      cases;
      suppose s = {} [case_hyp];
      qed by ASM_REWRITE_TAC [DERIVED_SET_OF_EMPTY; INTER_EMPTY; EMPTY_SUBSET], case_hyp;
      suppose ~(s = {}) [case_hyp2];
        forall x.
            x IN u /\ (x IN u ==> (exists y. ~(y = x) /\ y IN s /\ y IN u)) <=>
            x IN (if exists a. s SUBSET {a} then u DIFF s else u) [sufficient11]
        proof
          let x be A;
          cases;
          suppose exists a. s SUBSET {a} [case_hyp3];
            x IN u /\ (x IN u ==> (exists y. ~(y = x) /\ y IN s /\ y IN u)) <=>
            x IN u DIFF s [reduced]
            proof
              cases;
              suppose x IN u [case_hyp4];
              qed by (ASM_REWRITE_TAC [NOT_IN_EMPTY; IN_DIFF] THEN ASM SET_TAC []), hyp, case_hyp2, case_hyp3, case_hyp4;
              suppose ~(x IN u) [case_hyp5];
              qed by ASM_REWRITE_TAC [NOT_IN_EMPTY; IN_DIFF], case_hyp5;
            end;
          qed by REWRITE_TAC, case_hyp3, reduced;
          suppose ~(exists a. s SUBSET {a}) [case_hyp6];
            x IN u /\ (x IN u ==> (exists y. ~(y = x) /\ y IN s /\ y IN u)) <=>
            x IN u [reduced2] by ASM SET_TAC [], hyp, case_hyp2, case_hyp6;
          qed by REWRITE_TAC, case_hyp6, reduced2;
        end;
        forall x.
            x IN u /\
            (forall t.
                 (t = {}
                  ==> x IN t
                  ==> (exists y. ~(y = x) /\ y IN s /\ y IN t)) /\
                 (t = u
                  ==> x IN t
                  ==> (exists y. ~(y = x) /\ y IN s /\ y IN t))) <=>
            x IN (if exists a. s SUBSET {a} then u DIFF s else u) [sufficient10] by SIMP_TAC [NOT_IN_EMPTY; FORALL_UNWIND_THM2], hyp, case_hyp2, sufficient11;
        forall x.
            x IN u /\
            (forall t.
                 x IN t /\ (t = {} \/ t = u)
                 ==> (exists y. ~(y = x) /\ y IN s /\ y IN t)) <=>
            x IN (if exists a. s SUBSET {a} then u DIFF s else u) [sufficient9] by REWRITE_TAC
          [TAUT
             `p /\ (q \/ r) ==> s <=> (q ==> p ==> s) /\ (r ==> p ==> s)`], sufficient10;
        forall x.
            x IN topspace (indiscrete_topology u) /\
            (forall t.
                 x IN t /\ open_in (indiscrete_topology u) t
                 ==> (exists y. ~(y = x) /\ y IN s /\ y IN t)) <=>
            x IN (if exists a. s SUBSET {a} then u DIFF s else u) [sufficient8] by REWRITE_TAC [OPEN_IN_INDISCRETE_TOPOLOGY; TOPSPACE_INDISCRETE_TOPOLOGY], sufficient9;
        indiscrete_topology u derived_set_of s =
        (if exists a. s SUBSET {a} then u DIFF s else u) [sufficient7] by REWRITE_TAC [derived_set_of; EXTENSION; IN_ELIM_THM; IN_INTER], sufficient8;
      qed by ASM_REWRITE_TAC [DERIVED_SET_OF_EMPTY; INTER_EMPTY; EMPTY_SUBSET], hyp, case_hyp2, sufficient7;
    end;
  end;
  forall t.
      t SUBSET u
      ==> indiscrete_topology u derived_set_of t =
          (if exists a. t SUBSET {a}
           then if t = {} then {} else u DIFF t
           else u) [sufficient5] by X_GEN_TAC `s:A->bool`, sufficient6;
  u INTER s SUBSET u
  ==> indiscrete_topology u derived_set_of (u INTER s) =
      (if exists a. u INTER s SUBSET {a}
       then if u INTER s = {} then {} else u DIFF u INTER s
       else u) [sufficient4] by SPEC_TAC (`u INTER s:A->bool`, `t:A->bool`), sufficient5;
  u INTER s SUBSET u
  ==> indiscrete_topology u derived_set_of
      (topspace (indiscrete_topology u) INTER s) =
      (if exists a. u INTER s SUBSET {a}
       then if u INTER s = {} then {} else u DIFF u INTER s
       else u) [sufficient3] by REWRITE_TAC [TOPSPACE_SUBTOPOLOGY; TOPSPACE_INDISCRETE_TOPOLOGY], sufficient4;
  indiscrete_topology u derived_set_of
  (topspace (indiscrete_topology u) INTER s) =
  (if exists a. u INTER s SUBSET {a}
   then if u INTER s = {} then {} else u DIFF u INTER s
   else u) [sufficient2] by MP_TAC (SET_RULE `(u INTER s:A->bool) SUBSET u`), sufficient3;
  indiscrete_topology u derived_set_of
  (topspace (indiscrete_topology u) INTER s) =
  (if exists a. u INTER s SUBSET {a}
   then if DISJOINT u s then {} else u DIFF s
   else u) [sufficient] by ONCE_REWRITE_TAC
    [DISJOINT; SET_RULE `u DIFF s = u DIFF (u INTER s)`], sufficient2;
qed by ONCE_REWRITE_TAC [DERIVED_SET_OF_RESTRICT], sufficient;
|miz}));;

let DERIVED_SET_OF_TOPSPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool.
        (indiscrete_topology u) derived_set_of u =
        if ?a. u SUBSET {a} then {} else u`,
  ("@binding:Multivariate/specialtopologies.ml:135:4:DERIVED_SET_OF_TOPSPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  (if exists a. u INTER u SUBSET {a}
   then if DISJOINT u u then {} else u DIFF u
   else u) =
  (if exists a. u SUBSET {a} then {} else u) [sufficient] by REWRITE_TAC [GSYM DISJOINT_EMPTY_REFL; INTER_IDEMPOT; DIFF_EQ_EMPTY; COND_ID];
qed by REWRITE_TAC [DERIVED_SET_OF_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let PERFECT_SET_INDISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u s:A->bool.
        (indiscrete_topology u) derived_set_of s = s <=>
        s = {} \/ s = u /\ ~(?a.  u SUBSET {a})`,
  ("@binding:Multivariate/specialtopologies.ml:143:4:PERFECT_SET_INDISCRETE_TOPOLOGY:0", {miz|!(u:A->bool) (s:A->bool).
    ((indiscrete_topology:(A->bool)->(A)topology) (u:A->bool) derived_set_of
     (s:A->bool) =
     (s:A->bool)) =
    ((s:A->bool) = {} \/
     (s:A->bool) = (u:A->bool) /\ ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [1]
proof
  !(s:A->bool) (u:A->bool).
      ((indiscrete_topology:(A->bool)->(A)topology) (u:A->bool) derived_set_of
       (s:A->bool) =
       (s:A->bool)) =
      ((s:A->bool) = {} \/
       (s:A->bool) = (u:A->bool) /\
       ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [2]
  proof
    let s u be A->bool;
    (s:A->bool) = {}
    ==> ((indiscrete_topology:(A->bool)->(A)topology) (u:A->bool) derived_set_of
    (s:A->bool) =
    (s:A->bool)) =
    ((s:A->bool) = {} \/
    (s:A->bool) = (u:A->bool) /\ ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [3]
    proof
      assume (s:A->bool) = {} [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DERIVED_SET_OF_EMPTY]),4;
    ~((s:A->bool) = {})
    ==> ((indiscrete_topology:(A->bool)->(A)topology) (u:A->bool) derived_set_of
    (s:A->bool) =
    (s:A->bool)) =
    ((s:A->bool) = {} \/
    (s:A->bool) = (u:A->bool) /\ ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [5]
    proof
      assume ~((s:A->bool) = {}) [6];
      (s:A->bool) = (u:A->bool)
      ==> ((if ?(a:A). (u:A->bool) INTER (s:A->bool) SUBSET {(a:A)}
            then if (DISJOINT:(A->bool)->(A->bool)->bool) (u:A->bool)
                    (s:A->bool)
                 then {}
                 else (u:A->bool) DIFF (s:A->bool)
            else (u:A->bool)) =
           (s:A->bool)) =
          ((s:A->bool) = (u:A->bool) /\
           ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [7]
      proof
        assume (s:A->bool) = (u:A->bool) [8];
        ~((u:A->bool) = {})
        ==> ((if ?(a:A). (u:A->bool) INTER (u:A->bool) SUBSET {(a:A)}
              then if (DISJOINT:(A->bool)->(A->bool)->bool) (u:A->bool)
                      (u:A->bool)
                   then {}
                   else (u:A->bool) DIFF (u:A->bool)
              else (u:A->bool)) =
             (u:A->bool)) =
            ((u:A->bool) = (u:A->bool) /\
             ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [9]
        proof
          assume ~((u:A->bool) = {}) [10];
          (?(a:A). (u:A->bool) SUBSET {(a:A)})
          ==> ((u:A->bool) DIFF (u:A->bool) = (u:A->bool)) = ~(T:bool) [11]
          proof
            assume ?(a:A). (u:A->bool) SUBSET {(a:A)} [12];
            ~((u:A->bool) DIFF (u:A->bool) = (u:A->bool)) [13]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),10,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,12,13;
          ~(?(a:A). (u:A->bool) SUBSET {(a:A)})
          ==> ((u:A->bool) = (u:A->bool)) = ~(F:bool) [14]
          proof
            assume ~(?(a:A). (u:A->bool) SUBSET {(a:A)}) [15];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),10,15;
          ((if ?(a:A). (u:A->bool) SUBSET {(a:A)}
            then (u:A->bool) DIFF (u:A->bool)
            else (u:A->bool)) =
           (u:A->bool)) =
          ~(?(a:A). (u:A->bool) SUBSET {(a:A)}) [16]
            by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),10,11,14;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM DISJOINT_EMPTY_REFL; INTER_IDEMPOT]),10,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),6,8,9;
      ~((s:A->bool) = (u:A->bool))
      ==> ((if ?(a:A). (u:A->bool) INTER (s:A->bool) SUBSET {(a:A)}
            then if (DISJOINT:(A->bool)->(A->bool)->bool) (u:A->bool)
                    (s:A->bool)
                 then {}
                 else (u:A->bool) DIFF (s:A->bool)
            else (u:A->bool)) =
           (s:A->bool)) =
          ((s:A->bool) = (u:A->bool) /\
           ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [17]
      proof
        assume ~((s:A->bool) = (u:A->bool)) [18];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC []),6,18;
      ((if ?(a:A). (u:A->bool) INTER (s:A->bool) SUBSET {(a:A)}
        then if (DISJOINT:(A->bool)->(A->bool)->bool) (u:A->bool)
                (s:A->bool)
             then {}
             else (u:A->bool) DIFF (s:A->bool)
        else (u:A->bool)) =
       (s:A->bool)) =
      ((s:A->bool) = (u:A->bool) /\
       ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [19]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = u")),6,7,17;
      ((indiscrete_topology:(A->bool)->(A)topology) (u:A->bool) derived_set_of
       (s:A->bool) =
       (s:A->bool)) =
      ((s:A->bool) = (u:A->bool) /\
       ~(?(a:A). (u:A->bool) SUBSET {(a:A)})) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [DERIVED_SET_OF_INDISCRETE_TOPOLOGY]),6,19;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [DERIVED_SET_OF_EMPTY]),6,20;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let CONTINUOUS_MAP_INTO_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!(f:A->B) top u.
        continuous_map (top,indiscrete_topology u) f <=>
        IMAGE f (topspace top) SUBSET u`,
  ("@binding:Multivariate/specialtopologies.ml:155:4:CONTINUOUS_MAP_INTO_INDISCRETE_TOPOLOGY:0", {miz|proof
  let f be A->B;
  let top be (A)topology;
  let u be B->bool;
  (forall x. x IN topspace top ==> f x IN u)
  ==> open_in top {x | x IN topspace top /\ f x IN u} [sufficient6] by (SIMP_TAC [TAUT `p /\ q <=> ~(p ==> ~q)`] THEN REWRITE_TAC [IN_GSPEC; OPEN_IN_TOPSPACE]);
  (forall x. x IN topspace top ==> f x IN u) /\
  open_in top {x | x IN topspace top /\ f x IN u} <=>
  (forall x. x IN topspace top ==> f x IN u) [sufficient5] by REWRITE_TAC [TAUT `(p /\ q <=> p) <=> p ==> q`], sufficient6;
  (forall x.
       x IN topspace top ==> f x IN topspace (indiscrete_topology u)) /\
  open_in top {x | x IN topspace top /\ f x IN u} <=>
  (forall x. x IN topspace top ==> f x IN u) [sufficient4] by REWRITE_TAC [TOPSPACE_INDISCRETE_TOPOLOGY], sufficient5;
  (forall x.
       x IN topspace top ==> f x IN topspace (indiscrete_topology u)) /\
  (forall u'. u' = u ==> open_in top {x | x IN topspace top /\ f x IN u}) <=>
  IMAGE f (topspace top) SUBSET u [sufficient3] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; FORALL_UNWIND_THM2], sufficient4;
  (forall x.
       x IN topspace top ==> f x IN topspace (indiscrete_topology u)) /\
  (forall u'.
       (u' = {} ==> open_in top {x | x IN topspace top /\ f x IN u'}) /\
       (u' = u ==> open_in top {x | x IN topspace top /\ f x IN u'})) <=>
  IMAGE f (topspace top) SUBSET u [sufficient2] by SIMP_TAC [NOT_IN_EMPTY; EMPTY_GSPEC; OPEN_IN_EMPTY], sufficient3;
  (forall x.
       x IN topspace top ==> f x IN topspace (indiscrete_topology u)) /\
  (forall u'.
       u' = {} \/ u' = u
       ==> open_in top {x | x IN topspace top /\ f x IN u'}) <=>
  IMAGE f (topspace top) SUBSET u [sufficient] by REWRITE_TAC [TAUT `p \/ q ==> r <=> (p ==> r) /\ (q ==> r)`], sufficient2;
qed by REWRITE_TAC [continuous_map; OPEN_IN_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

let CONTINUOUS_MAP_FROM_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!top u (f:A->B).
        t1_space top
        ==> (continuous_map(indiscrete_topology u,top) f <=>
             u = {} \/ ?a. a IN topspace top /\ !x. x IN u ==> f x = a)`,
  ("@binding:Multivariate/specialtopologies.ml:169:4:CONTINUOUS_MAP_FROM_INDISCRETE_TOPOLOGY:0", {miz|proof
  forall top (u :A->bool) f.
      (forall (x :B). (x :B) IN topspace top ==> closed_in top {(x :B)})
      ==> (continuous_map (indiscrete_topology (u :A->bool),top) f <=>
           (u :A->bool) = {} \/
           (exists a.
                a IN topspace top /\
                (forall x. x IN (u :A->bool) ==> f x = a))) [sufficient]
  proof
    let top be (B)topology;
    let u be A->bool;
    let f be A->B;
    assume forall x. x IN topspace top ==> closed_in top {x} [hyp];
    cases;
    suppose u = {} [case_hyp];
    qed by ASM_REWRITE_TAC
      [CONTINUOUS_MAP_CLOSED_IN;
      TOPSPACE_INDISCRETE_TOPOLOGY;
      CLOSED_IN_INDISCRETE_TOPOLOGY;
      NOT_IN_EMPTY;
      EMPTY_GSPEC], case_hyp;
    suppose ~(u = {}) [case_hyp2];
      (forall x. x IN u ==> f x IN topspace top) /\
      (forall c.
           closed_in top c
           ==> {x | x IN u /\ f x IN c} = {} \/ {x | x IN u /\ f x IN c} = u)
      ==> (exists a. a IN topspace top /\ (forall x. x IN u ==> f x = a)) [forward]
      proof
        assume (forall x. x IN u ==> f x IN topspace top) /\
        (forall c.
             closed_in top c
             ==> {x | x IN u /\ f x IN c} = {} \/ {x | x IN u /\ f x IN c} = u) [hyp2];
        forall x. x IN u ==> f x IN topspace top [part] by MESON_TAC, hyp2;
        forall c.
            closed_in top c
            ==> {x | x IN u /\ f x IN c} = {} \/ {x | x IN u /\ f x IN c} = u [part2] by MESON_TAC, hyp2;
        now [sufficient5]
          let a b be A;
          thus a IN u /\ b IN u ==> f a = f b
          proof
            assume a IN u /\ b IN u [hyp3];
            a IN u [part3] by MESON_TAC, hyp3;
            b IN u [part4] by MESON_TAC, hyp3;
            (closed_in top {f a}
             ==> {x | x IN u /\ f x IN {f a}} = {} \/
                 {x | x IN u /\ f x IN {f a}} = u)
            ==> (closed_in top {f b}
                 ==> {x | x IN u /\ f x IN {f b}} = {} \/
                     {x | x IN u /\ f x IN {f b}} = u)
            ==> f a = f b [sufficient6] by (ASM_SIMP_TAC [] THEN ASM SET_TAC []), hyp, case_hyp2, part, part3, part4;
          qed by FIRST_X_ASSUM
            (fun th ->
               then_ (MP_TAC (SPEC `{(f:A->B) b}` th))
                 (MP_TAC (SPEC `{(f:A->B) a}` th))), hyp, case_hyp2, part, part2, part3, part4, sufficient6;
        end;
        forall x y. x IN u /\ y IN u ==> f x = f y [sufficient4] by MAP_EVERY X_GEN_TAC [`a:A`; `b:A`], hyp, case_hyp2, part, part2, sufficient5;
        ~(u = {}) /\
        (forall x. x IN u ==> f x IN topspace top) /\
        (forall x y. x IN u /\ y IN u ==> f x = f y) [sufficient3] by ASM_REWRITE_TAC [], hyp, case_hyp2, part, part2, sufficient4;
      qed by MATCH_MP_TAC
        (SET_RULE
           `~(u = {}) /\
          (!x. x IN u ==> f x IN v) /\
          (!x y. x IN u /\ y IN u ==> f x = f y)
          ==> ?a. a IN v /\ (!x. x IN u ==> f x = a)`), sufficient3;
      (exists a. a IN topspace top /\ (forall x. x IN u ==> f x = a))
      ==> (forall x. x IN u ==> f x IN topspace top) /\
          (forall c.
               closed_in top c
               ==> {x | x IN u /\ f x IN c} = {} \/
                   {x | x IN u /\ f x IN c} = u) [backward] by ASM SET_TAC [], hyp, case_hyp2;
      (forall x. x IN u ==> f x IN topspace top) /\
      (forall c.
           closed_in top c
           ==> {x | x IN u /\ f x IN c} = {} \/ {x | x IN u /\ f x IN c} = u) <=>
      (exists a. a IN topspace top /\ (forall x. x IN u ==> f x = a)) [sufficient2] by EQ_TAC, forward, backward;
    qed by ASM_REWRITE_TAC
      [CONTINUOUS_MAP_CLOSED_IN;
      TOPSPACE_INDISCRETE_TOPOLOGY;
      CLOSED_IN_INDISCRETE_TOPOLOGY;
      NOT_IN_EMPTY;
      EMPTY_GSPEC], hyp, case_hyp2, sufficient2;
  end;
qed by REWRITE_TAC [T1_SPACE_CLOSED_IN_SING], sufficient;
|miz}));;

let PATH_CONNECTED_SPACE_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. path_connected_space(indiscrete_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:190:4:PATH_CONNECTED_SPACE_INDISCRETE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  forall x y.
      x IN u /\ y IN u
      ==> (exists g.
               IMAGE g (real_interval [&0,&1]) SUBSET u /\
               g (&0) = x /\
               g (&1) = y) [sufficient4]
  proof
    let x y be A;
    assume x IN u /\ y IN u [hyp];
    take \i. if i = &0 then x else y;
    (forall x'.
         x' IN real_interval [&0,&1] ==> (if x' = &0 then x else y) IN u) /\
    (if &1 = &0 then x else y) = y [sufficient5] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM SET_TAC []), hyp;
  qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient5;
  forall x y.
      x IN u /\ y IN u
      ==> (exists g.
               IMAGE g
               (topspace
               (subtopology euclideanreal (real_interval [&0,&1]))) SUBSET
               u /\
               g (&0) = x /\
               g (&1) = y) [sufficient3] by REWRITE_TAC [TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY], sufficient4;
  forall x y.
      x IN topspace (indiscrete_topology u) /\
      y IN topspace (indiscrete_topology u)
      ==> (exists g.
               IMAGE g
               (topspace
               (subtopology euclideanreal (real_interval [&0,&1]))) SUBSET
               u /\
               g (&0) = x /\
               g (&1) = y) [sufficient2] by REWRITE_TAC [TOPSPACE_INDISCRETE_TOPOLOGY], sufficient3;
  forall x y.
      x IN topspace (indiscrete_topology u) /\
      y IN topspace (indiscrete_topology u)
      ==> (exists g.
               path_in (indiscrete_topology u) g /\
               g (&0) = x /\
               g (&1) = y) [sufficient] by REWRITE_TAC [path_in; CONTINUOUS_MAP_INTO_INDISCRETE_TOPOLOGY], sufficient2;
qed by REWRITE_TAC [path_connected_space], sufficient;
|miz}));;

let PATH_CONNECTED_IN_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        path_connected_in (indiscrete_topology u) s <=> s SUBSET u`,
  ("@binding:Multivariate/specialtopologies.ml:201:4:PATH_CONNECTED_IN_INDISCRETE_TOPOLOGY:0", {miz|by REWRITE_TAC
  [path_connected_in;
  PATH_CONNECTED_SPACE_INDISCRETE_TOPOLOGY;
  SUBTOPOLOGY_INDISCRETE_TOPOLOGY;
  TOPSPACE_INDISCRETE_TOPOLOGY];
|miz}));;

let NEIGHBOURHOOD_BASE_OF_INDISCRETE_TOPOLOGY = Miz3_inline.prove_block
 (`!P u:A->bool.
        neighbourhood_base_of P (indiscrete_topology u) <=>
        u = {} \/ P u`,
  ("@binding:Multivariate/specialtopologies.ml:207:4:NEIGHBOURHOOD_BASE_OF_INDISCRETE_TOPOLOGY:0", {miz|proof
  forall P u.
      (forall (x :A).
           (x :A) IN u ==> (exists v. u = v /\ P v /\ (x :A) IN u)) <=>
      u = {} \/ P u [sufficient7] by (SIMP_TAC [UNWIND_THM1] THEN SET_TAC []);
  forall P u.
      (forall (x :A).
           (x :A) IN u ==> (exists v. P v /\ (x :A) IN u /\ u = v)) <=>
      u = {} \/ P u [sufficient6] by ONCE_REWRITE_TAC [TAUT `p /\ q /\ r <=> r /\ p /\ q`], sufficient7;
  forall P u.
      (forall (x :A).
           (x :A) IN u
           ==> (exists v.
                    P v /\ (x :A) IN {} /\ {} SUBSET v /\ v SUBSET u) \/
               (exists v. P v /\ (x :A) IN u /\ u SUBSET v /\ v SUBSET u)) <=>
      u = {} \/ P u [sufficient5] by REWRITE_TAC [NOT_IN_EMPTY; SUBSET_ANTISYM_EQ], sufficient6;
  forall P u.
      (forall (x :A).
           (x :A) IN u
           ==> (exists u' v.
                    u' = {} /\
                    P v /\
                    (x :A) IN u' /\
                    u' SUBSET v /\
                    v SUBSET u \/
                    u' = u /\
                    P v /\
                    (x :A) IN u' /\
                    u' SUBSET v /\
                    v SUBSET u)) <=>
      u = {} \/ P u [sufficient4] by REWRITE_TAC [EXISTS_OR_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM2], sufficient5;
  forall P u.
      (forall (w :A->bool).
           (w :A->bool) = u
           ==> (forall x.
                    x IN u
                    ==> (exists u' v.
                             (u' = {} \/ u' = u) /\
                             P v /\
                             x IN u' /\
                             u' SUBSET v /\
                             v SUBSET u))) <=>
      u = {} \/ P u [sufficient3] by REWRITE_TAC [FORALL_UNWIND_THM2; RIGHT_OR_DISTRIB], sufficient4;
  forall P u.
      (forall (w :A->bool) x.
           ((w :A->bool) = {}
            ==> x IN (w :A->bool)
            ==> (exists u' v.
                     (u' = {} \/ u' = u) /\
                     P v /\
                     x IN u' /\
                     u' SUBSET v /\
                     v SUBSET (w :A->bool))) /\
           ((w :A->bool) = u
            ==> x IN (w :A->bool)
            ==> (exists u' v.
                     (u' = {} \/ u' = u) /\
                     P v /\
                     x IN u' /\
                     u' SUBSET v /\
                     v SUBSET (w :A->bool)))) <=>
      u = {} \/ P u [sufficient2] by SIMP_TAC [IN_ELIM_THM; RIGHT_FORALL_IMP_THM; NOT_IN_EMPTY], sufficient3;
  forall P u.
      (forall (w :A->bool) x.
           ((w :A->bool) = {} \/ (w :A->bool) = u) /\ x IN (w :A->bool)
           ==> (exists u' v.
                    (u' = {} \/ u' = u) /\
                    P v /\
                    x IN u' /\
                    u' SUBSET v /\
                    v SUBSET (w :A->bool))) <=>
      u = {} \/ P u [sufficient] by REWRITE_TAC
    [TAUT
       `(p \/ q) /\ r ==> s <=> (p ==> r ==> s) /\ (q ==> r ==> s)`], sufficient2;
qed by REWRITE_TAC [NEIGHBOURHOOD_BASE_OF; OPEN_IN_INDISCRETE_TOPOLOGY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finite-complement (cofinite) topology.                                    *)
(* ------------------------------------------------------------------------- *)

let cofinite_topology = new_definition
 `cofinite_topology (u:A->bool) =
        topology ({} INSERT {s | s SUBSET u /\ FINITE(u DIFF s)})`;;

let OPEN_IN_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        open_in (cofinite_topology u) s <=>
        s = {} \/ s SUBSET u /\ FINITE(u DIFF s)`,
  ("@binding:Multivariate/specialtopologies.ml:229:4:OPEN_IN_COFINITE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  istopology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}) [first]
  proof
    (forall s.
         s IN {s | s SUBSET u /\ FINITE (u DIFF s)}
         ==> (forall t.
                  t IN {s | s SUBSET u /\ FINITE (u DIFF s)}
                  ==> s INTER t = {} \/
                      s INTER t IN {s | s SUBSET u /\ FINITE (u DIFF s)})) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
         ==> UNIONS k = {} \/
             UNIONS k IN {s | s SUBSET u /\ FINITE (u DIFF s)}) [sufficient5]
    proof
      thus forall s.
          s IN {s | s SUBSET u /\ FINITE (u DIFF s)}
          ==> (forall t.
                   t IN {s | s SUBSET u /\ FINITE (u DIFF s)}
                   ==> s INTER t = {} \/
                       s INTER t IN {s | s SUBSET u /\ FINITE (u DIFF s)})
      proof
        forall s.
            s SUBSET u /\ FINITE (u DIFF s)
            ==> (forall t.
                     t SUBSET u /\ FINITE (u DIFF t)
                     ==> s INTER t = {} \/
                         s INTER t SUBSET u /\ FINITE (u DIFF s INTER t)) [sufficient15]
        proof
          let s be A->bool;
          assume s SUBSET u /\ FINITE (u DIFF s) [hyp3];
          s SUBSET u [part3] by MESON_TAC, hyp3;
          FINITE (u DIFF s) [part4] by MESON_TAC, hyp3;
          let t be A->bool;
          assume t SUBSET u /\ FINITE (u DIFF t) [hyp4];
          t SUBSET u [part5] by MESON_TAC, hyp4;
          FINITE (u DIFF t) [part6] by MESON_TAC, hyp4;
          s INTER t SUBSET u /\ FINITE (u DIFF s UNION u DIFF t) [sufficient17] by (ASM_SIMP_TAC [FINITE_UNION] THEN ASM SET_TAC []), part3, part4, part5, part6;
          s INTER t SUBSET u /\ FINITE (u DIFF s INTER t) [sufficient16] by REWRITE_TAC
            [SET_RULE `u DIFF s INTER t = (u DIFF s) UNION (u DIFF t)`], sufficient17;
        qed by DISJ2_TAC, part3, part4, part5, part6, sufficient16;
      qed by REWRITE_TAC [IN_ELIM_THM], sufficient15;
      thus forall k.
          k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
          ==> UNIONS k = {} \/
              UNIONS k IN {s | s SUBSET u /\ FINITE (u DIFF s)}
      proof
        let k be (A->bool)->bool;
        forall v.
            v SUBSET {s | s SUBSET u /\ FINITE (u DIFF s)} /\ ~(v = {})
            ==> UNIONS v IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient10]
        proof
          let v be (A->bool)->bool;
          (forall x. x IN v ==> x SUBSET u /\ FINITE (u DIFF x)) /\ ~(v = {})
          ==> FINITE (u DIFF UNIONS v) [sufficient12]
          proof
            assume (forall x. x IN v ==> x SUBSET u /\ FINITE (u DIFF x)) /\ ~(v = {}) [hyp];
            forall x. x IN v ==> x SUBSET u /\ FINITE (u DIFF x) [part] by MESON_TAC, hyp;
            ~(v = {}) [part2] by MESON_TAC, hyp;
            now [sufficient13]
              let s be A->bool;
              assume s IN v [hyp2];
              thus FINITE (u DIFF UNIONS v)
              proof
                exists t. FINITE t /\ u DIFF UNIONS v SUBSET t [sufficient14]
                proof
                  take u DIFF s;
                qed by (ASM_SIMP_TAC [] THEN ASM SET_TAC []), part, hyp2;
              qed by MATCH_MP_TAC FINITE_SUBSET, sufficient14;
            end;
          qed by FIRST_X_ASSUM
            ((o) (X_CHOOSE_TAC `s:A->bool`)
               (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient13;
          (forall x. x IN v ==> x IN {s | s SUBSET u /\ FINITE (u DIFF s)}) /\
          ~(v = {})
          ==> UNIONS v IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient11] by SIMP_TAC [IN_ELIM_THM; UNIONS_SUBSET], sufficient12;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [SUBSET], sufficient11;
        k DELETE {} SUBSET {s | s SUBSET u /\ FINITE (u DIFF s)} /\
        ~(k DELETE {} = {})
        ==> UNIONS (k DELETE {}) IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient9] by SPEC_TAC
          (`(k DELETE {}):(A->bool)->bool`,
            `v:(A->bool)->bool`), sufficient10;
        k DELETE {} SUBSET {s | s SUBSET u /\ FINITE (u DIFF s)} /\
        ~(k DELETE {} = {})
        ==> UNIONS k IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient8] by ONCE_REWRITE_TAC [GSYM UNIONS_DELETE_EMPTY], sufficient9;
        k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
        ~(forall t. t IN k ==> t = {})
        ==> UNIONS k IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient7] by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP
                (SET_RULE
                   `k SUBSET a INSERT s /\ ~(!x. x IN k ==> x = a)
              ==> k DELETE a SUBSET s /\ ~(k DELETE a = {})`))), sufficient8;
        k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
        ==> (forall t. t IN k ==> t = {}) \/
            UNIONS k IN {s | s SUBSET u /\ FINITE (u DIFF s)} [sufficient6] by REWRITE_TAC [TAUT `p ==> q \/ r <=> p /\ ~q ==> r`], sufficient7;
      qed by REWRITE_TAC [EMPTY_UNIONS], sufficient6;
    end;
    {} IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
    (({} INTER {} IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
      (forall t.
           t IN {s | s SUBSET u /\ FINITE (u DIFF s)}
           ==> {} INTER t IN
               {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})) /\
     (forall s.
          s IN {s | s SUBSET u /\ FINITE (u DIFF s)}
          ==> s INTER {} IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
              (forall t.
                   t IN {s | s SUBSET u /\ FINITE (u DIFF s)}
                   ==> s INTER t IN
                       {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}))) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
         ==> UNIONS k IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}) [sufficient4] by REWRITE_TAC [IN_INSERT; INTER_EMPTY], sufficient5;
    {} IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
    (forall s t.
         s IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)} /\
         t IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
         ==> s INTER t IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
         ==> UNIONS k IN {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}) [sufficient3] by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_INSERT], sufficient4;
  qed by REWRITE_TAC [istopology], sufficient3;
  open_in (topology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})) =
  {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}
  ==> (open_in
       (topology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}))
       s <=>
       s = {} \/ s SUBSET u /\ FINITE (u DIFF s)) [second]
  proof
    ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}) s <=>
    s = {} \/ s SUBSET u /\ FINITE (u DIFF s) [sufficient18] by (GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC [IN_ELIM_THM; IN_INSERT]);
  qed by DISCH_THEN SUBST1_TAC, sufficient18;
  (istopology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})
   ==> open_in
       (topology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})) =
       {} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})
  ==> (open_in
       (topology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)}))
       s <=>
       s = {} \/ s SUBSET u /\ FINITE (u DIFF s)) [sufficient2] by ANTS_TAC, first, second;
  open_in (topology ({} INSERT {s | s SUBSET u /\ FINITE (u DIFF s)})) s <=>
  s = {} \/ s SUBSET u /\ FINITE (u DIFF s) [sufficient] by W
    ((o)
       ((o)
          ((o)
             ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE)
                (PART_MATCH ((o) lhand rand) (CONJUNCT2 topology_tybij))) rator)
          lhand) snd), sufficient2;
qed by REWRITE_TAC [cofinite_topology], sufficient;
|miz}));;

let TOPSPACE_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. topspace(cofinite_topology u) = u`,
  ("@binding:Multivariate/specialtopologies.ml:262:4:TOPSPACE_COFINITE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  (forall s. s = {} \/ s SUBSET u /\ FINITE (u DIFF s) ==> s SUBSET u) /\
  (u = {} \/ u SUBSET u /\ FINITE (u DIFF u)) [sufficient2] by (REWRITE_TAC [DIFF_EQ_EMPTY; FINITE_EMPTY] THEN SET_TAC []);
  UNIONS {s | s = {} \/ s SUBSET u /\ FINITE (u DIFF s)} = u [sufficient] by MATCH_MP_TAC
    (SET_RULE
       `(!s. P s ==> s SUBSET u) /\ P u ==> UNIONS {s | P s} = u`), sufficient2;
qed by REWRITE_TAC [topspace; OPEN_IN_COFINITE_TOPOLOGY], sufficient;
|miz}));;

let CLOSED_IN_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        closed_in (cofinite_topology u) s <=>
        s = u \/ s SUBSET u /\ FINITE s`,
  ("@binding:Multivariate/specialtopologies.ml:269:4:CLOSED_IN_COFINITE_TOPOLOGY:0", {miz|proof
  forall u (s :A->bool).
      (s :A->bool) SUBSET u /\
      (u DIFF (s :A->bool) = {} \/
       u DIFF (s :A->bool) SUBSET u /\
       FINITE (u DIFF (u DIFF (s :A->bool)))) <=>
      (s :A->bool) = u \/ (s :A->bool) SUBSET u /\ FINITE (s :A->bool) [sufficient]
  proof
    let u s be A->bool;
    cases;
    suppose s SUBSET u [case_hyp];
    qed by (ASM_SIMP_TAC [SET_RULE `s SUBSET u ==> u DIFF (u DIFF s) = s`] THEN ASM SET_TAC []), case_hyp;
    suppose ~(s SUBSET u) [case_hyp2];
    qed by (ASM_SIMP_TAC [SET_RULE `s SUBSET u ==> u DIFF (u DIFF s) = s`] THEN ASM SET_TAC []), case_hyp2;
  end;
qed by REWRITE_TAC
  [closed_in; OPEN_IN_COFINITE_TOPOLOGY; TOPSPACE_COFINITE_TOPOLOGY], sufficient;
|miz}));;

let T1_SPACE_COFINITE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. t1_space(cofinite_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:280:4:T1_SPACE_COFINITE_TOPOLOGY:0", {miz|!(u:A->bool). (t1_space (cofinite_topology u)) by (REWRITE_TAC [T1_SPACE_CLOSED_IN_SING; CLOSED_IN_COFINITE_TOPOLOGY] THEN SIMP_TAC [FINITE_SING; SING_SUBSET; TOPSPACE_COFINITE_TOPOLOGY]);
|miz}));;

let T1_SPACE_COFINITE_TOPOLOGY_MINIMAL = Miz3_inline.prove
 (`!top s:A->bool.
        t1_space top /\ closed_in (cofinite_topology(topspace top)) s
        ==> closed_in top s`,
  ("@binding:Multivariate/specialtopologies.ml:285:4:T1_SPACE_COFINITE_TOPOLOGY_MINIMAL:0", {miz|!(top:(A)topology) s. (t1_space top /\ closed_in (cofinite_topology (topspace top)) s
==> closed_in top s) by (REWRITE_TAC [CLOSED_IN_COFINITE_TOPOLOGY] THEN MESON_TAC [T1_SPACE_CLOSED_IN_FINITE; CLOSED_IN_TOPSPACE]);
|miz}));;

let COFINITE_EQ_DISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. FINITE u ==> cofinite_topology u = discrete_topology u`,
  ("@binding:Multivariate/specialtopologies.ml:292:4:COFINITE_EQ_DISCRETE_TOPOLOGY:0", {miz|!(u:A->bool). (FINITE u ==> cofinite_topology u = discrete_topology u) by (SIMP_TAC
  [TOPOLOGY_EQ;
  OPEN_IN_DISCRETE_TOPOLOGY;
  OPEN_IN_COFINITE_TOPOLOGY;
  FINITE_DIFF] THEN SET_TAC []);
|miz}));;

let CONNECTED_IN_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        INFINITE s /\ s SUBSET u ==> connected_in (cofinite_topology u) s`,
  ("@binding:Multivariate/specialtopologies.ml:298:4:CONNECTED_IN_COFINITE_TOPOLOGY:0", {miz|proof
  now [branch]
    let e2 e1 u s be A->bool;
    assume INFINITE s [hyp];
    assume s SUBSET u [hyp2];
    assume e1 = u [hyp3];
    assume e2 = u [hyp4];
    assume s SUBSET e1 UNION e2 [hyp5];
    assume e1 INTER e2 INTER s = {} [hyp6];
    assume ~(e1 INTER s = {}) [hyp7];
    assume ~(e2 INTER s = {}) [hyp8];
    thus false by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
  end;
  now [branch2]
    let e2 e1 u s be A->bool;
    assume INFINITE s [hyp9];
    assume s SUBSET u [hyp10];
    assume e1 = u [hyp11];
    assume e2 SUBSET u [hyp12];
    assume FINITE e2 [hyp13];
    assume s SUBSET e1 UNION e2 [hyp14];
    assume e1 INTER e2 INTER s = {} [hyp15];
    assume ~(e1 INTER s = {}) [hyp16];
    assume ~(e2 INTER s = {}) [hyp17];
    thus false by ASM SET_TAC [], hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17;
  end;
  now [branch3]
    let e2 e1 u s be A->bool;
    assume INFINITE s [hyp18];
    assume s SUBSET u [hyp19];
    assume e1 SUBSET u [hyp20];
    assume FINITE e1 [hyp21];
    assume e2 = u [hyp22];
    assume s SUBSET e1 UNION e2 [hyp23];
    assume e1 INTER e2 INTER s = {} [hyp24];
    assume ~(e1 INTER s = {}) [hyp25];
    assume ~(e2 INTER s = {}) [hyp26];
    thus false by ASM SET_TAC [], hyp18, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26;
  end;
  now [branch4]
    let e2 e1 u s be A->bool;
    assume INFINITE s [hyp27];
    assume s SUBSET u [hyp28];
    assume e1 SUBSET u [hyp29];
    assume FINITE e1 [hyp30];
    assume e2 SUBSET u [hyp31];
    assume FINITE e2 [hyp32];
    assume s SUBSET e1 UNION e2 [hyp33];
    assume e1 INTER e2 INTER s = {} [hyp34];
    assume ~(e1 INTER s = {}) [hyp35];
    assume ~(e2 INTER s = {}) [hyp36];
    thus false by ASM_MESON_TAC [INFINITE; FINITE_SUBSET; FINITE_UNION], hyp27, hyp28, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35, hyp36;
  end;
  forall u (s :A->bool).
      INFINITE (s :A->bool) /\ (s :A->bool) SUBSET u
      ==> ~(exists e1 e2.
                (e1 = u \/ e1 SUBSET u /\ FINITE e1) /\
                (e2 = u \/ e2 SUBSET u /\ FINITE e2) /\
                (s :A->bool) SUBSET e1 UNION e2 /\
                e1 INTER e2 INTER (s :A->bool) = {} /\
                ~(e1 INTER (s :A->bool) = {}) /\
                ~(e2 INTER (s :A->bool) = {})) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
  forall u (s :A->bool).
      INFINITE (s :A->bool) /\ (s :A->bool) SUBSET u
      ==> (s :A->bool) SUBSET topspace (cofinite_topology u) /\
          ~(exists e1 e2.
                (e1 = u \/ e1 SUBSET u /\ FINITE e1) /\
                (e2 = u \/ e2 SUBSET u /\ FINITE e2) /\
                (s :A->bool) SUBSET e1 UNION e2 /\
                e1 INTER e2 INTER (s :A->bool) = {} /\
                ~(e1 INTER (s :A->bool) = {}) /\
                ~(e2 INTER (s :A->bool) = {})) [sufficient] by SIMP_TAC [TOPSPACE_COFINITE_TOPOLOGY], sufficient2;
qed by REWRITE_TAC [CONNECTED_IN_CLOSED_IN; CLOSED_IN_COFINITE_TOPOLOGY], sufficient;
|miz}));;

let CONNECTED_SPACE_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool.
        connected_space(cofinite_topology u) <=>
        (?a. u SUBSET {a}) \/ INFINITE u`,
  ("@binding:Multivariate/specialtopologies.ml:306:4:CONNECTED_SPACE_COFINITE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  cases;
  suppose FINITE u [case_hyp];
  qed by (ASM_SIMP_TAC [INFINITE; COFINITE_EQ_DISCRETE_TOPOLOGY] THEN REWRITE_TAC [CONNECTED_SPACE_DISCRETE_TOPOLOGY]), case_hyp;
  suppose ~FINITE u [case_hyp2];
    INFINITE (topspace (cofinite_topology u)) /\
    topspace (cofinite_topology u) SUBSET u [sufficient3] by ASM_REWRITE_TAC [INFINITE; TOPSPACE_COFINITE_TOPOLOGY; SUBSET_REFL], case_hyp2;
    connected_in (cofinite_topology u) (topspace (cofinite_topology u)) [sufficient2] by MATCH_MP_TAC CONNECTED_IN_COFINITE_TOPOLOGY, sufficient3;
    connected_space (cofinite_topology u) [sufficient] by REWRITE_TAC [GSYM CONNECTED_IN_TOPSPACE], sufficient2;
  qed by ASM_SIMP_TAC [INFINITE; COFINITE_EQ_DISCRETE_TOPOLOGY], case_hyp2, sufficient;
end;
|miz}));;

let COMPACT_IN_COFINITE_TOPOLOGY = Miz3_inline.prove
 (`!u s:A->bool. compact_in(cofinite_topology u) s <=> s SUBSET u`,
  ("@binding:Multivariate/specialtopologies.ml:317:4:COMPACT_IN_COFINITE_TOPOLOGY:0", {miz|!(u:A->bool) (s:A->bool).
    (compact_in:(A)topology->(A->bool)->bool)
    ((cofinite_topology:(A->bool)->(A)topology) (u:A->bool))
    (s:A->bool) =
    ((s:A->bool) SUBSET (u:A->bool)) [1]
proof
  !(s:A->bool) (u:A->bool).
      (compact_in:(A)topology->(A->bool)->bool)
      ((cofinite_topology:(A->bool)->(A)topology) (u:A->bool))
      (s:A->bool) =
      ((s:A->bool) SUBSET (u:A->bool)) [2]
  proof
    let s u be A->bool;
    (s:A->bool) SUBSET (u:A->bool)
    ==> ((s:A->bool) SUBSET (u:A->bool) /\
    (!(f:(A->bool)->bool).
    (!(c:A->bool).
         (c:A->bool) IN (f:(A->bool)->bool)
         ==> (c:A->bool) = (u:A->bool) \/
             (c:A->bool) SUBSET (u:A->bool) /\
             (FINITE:(A->bool)->bool) (c:A->bool)) /\
    (!(f':(A->bool)->bool).
         (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
         (f':(A->bool)->bool) SUBSET (f:(A->bool)->bool)
         ==> ~((s:A->bool) INTER
               (INTERS:((A->bool)->bool)->A->bool) (f':(A->bool)->bool) =
               {}))
    ==> ~((s:A->bool) INTER
          (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
          {}))) =
    ((s:A->bool) SUBSET (u:A->bool)) [3]
    proof
      assume (s:A->bool) SUBSET (u:A->bool) [4];
      !(U:(A->bool)->bool).
          (!(c:A->bool).
               (c:A->bool) IN (U:(A->bool)->bool)
               ==> (c:A->bool) = (u:A->bool) \/
                   (c:A->bool) SUBSET (u:A->bool) /\
                   (FINITE:(A->bool)->bool) (c:A->bool)) /\
          (!(f':(A->bool)->bool).
               (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
               (f':(A->bool)->bool) SUBSET (U:(A->bool)->bool)
               ==> ~((s:A->bool) INTER
                     (INTERS:((A->bool)->bool)->A->bool)
                     (f':(A->bool)->bool) =
                     {}))
          ==> ~((s:A->bool) INTER
                (INTERS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
                {}) [5]
      proof
        let U be (A->bool)->bool;
        (!(f':(A->bool)->bool).
             (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
             (f':(A->bool)->bool) SUBSET (U:(A->bool)->bool)
             ==> ~((s:A->bool) INTER
                   (INTERS:((A->bool)->bool)->A->bool)
                   (f':(A->bool)->bool) =
                   {}))
        ==> (!(c:A->bool).
                 (c:A->bool) IN (U:(A->bool)->bool)
                 ==> (c:A->bool) = (u:A->bool) \/
                     (c:A->bool) SUBSET (u:A->bool) /\
                     (FINITE:(A->bool)->bool) (c:A->bool))
        ==> ~((s:A->bool) INTER
              (INTERS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
              {}) [6]
        proof
          assume !(f':(A->bool)->bool).
                     (FINITE:((A->bool)->bool)->bool)
                     (f':(A->bool)->bool) /\
                     (f':(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                     ==> ~((s:A->bool) INTER
                           (INTERS:((A->bool)->bool)->A->bool)
                           (f':(A->bool)->bool) =
                           {}) [7];
          assume !(c:A->bool).
                     (c:A->bool) IN (U:(A->bool)->bool)
                     ==> (c:A->bool) = (u:A->bool) \/
                         (c:A->bool) SUBSET (u:A->bool) /\
                         (FINITE:(A->bool)->bool) (c:A->bool) [8];
          (FINITE:((A->bool)->bool)->bool) (U:(A->bool)->bool)
          ==> ~((s:A->bool) INTER
                (INTERS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
                {}) [9]
          proof
            assume (FINITE:((A->bool)->bool)->bool) (U:(A->bool)->bool) [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET_REFL]),4,8,7,10;
          ~(FINITE:((A->bool)->bool)->bool) (U:(A->bool)->bool)
          ==> ~((s:A->bool) INTER
                (INTERS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
                {}) [11]
          proof
            assume ~(FINITE:((A->bool)->bool)->bool)
                    (U:(A->bool)->bool) [12];
            ~((U:(A->bool)->bool) SUBSET {(u:A->bool)}) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SUBSET; FINITE_SING]),4,8,7,12;
            ~(!(x:A->bool).
                  (x:A->bool) IN (U:(A->bool)->bool)
                  ==> (x:A->bool) = (u:A->bool))
            ==> (?(k:A->bool).
                     (k:A->bool) IN (U:(A->bool)->bool) /\
                     (!(x:A).
                          (x:A) IN (k:A->bool) ==> (x:A) IN (u:A->bool)) /\
                     (FINITE:(A->bool)->bool) (k:A->bool)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,8,7,12;
            ~((U:(A->bool)->bool) SUBSET {(u:A->bool)})
            ==> (?(k:A->bool).
                     (k:A->bool) IN (U:(A->bool)->bool) /\
                     (k:A->bool) SUBSET (u:A->bool) /\
                     (FINITE:(A->bool)->bool) (k:A->bool)) [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_SING]),4,8,7,12,14;
            ?(k:A->bool).
                (k:A->bool) IN (U:(A->bool)->bool) /\
                (k:A->bool) SUBSET (u:A->bool) /\
                (FINITE:(A->bool)->bool) (k:A->bool) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((U:(A->bool)->bool) SUBSET {u})") MP_TAC),4,8,7,12,13,15;
            !(k:A->bool).
                (FINITE:(A->bool)->bool) (k:A->bool)
                ==> (k:A->bool) SUBSET (u:A->bool)
                ==> (k:A->bool) IN (U:(A->bool)->bool)
                ==> ~((s:A->bool) INTER
                      (INTERS:((A->bool)->bool)->A->bool)
                      (U:(A->bool)->bool) =
                      {}) [17]
            proof
              let k be A->bool;
              assume (FINITE:(A->bool)->bool) (k:A->bool) [18];
              assume (k:A->bool) SUBSET (u:A->bool) [19];
              assume (k:A->bool) IN (U:(A->bool)->bool) [20];
              (U:(A->bool)->bool) =
              (k:A->bool) INSERT
              ((U:(A->bool)->bool) DELETE (k:A->bool)) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,8,7,12,20,19,18;
              (U:(A->bool)->bool) = {(k:A->bool)}
              ==> (?(V:(A->bool)->bool).
                       (V:(A->bool)->bool) SUBSET
                       (k:A->bool) INSERT
                       ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                       (FINITE:((A->bool)->bool)->bool)
                       (V:(A->bool)->bool) /\
                       (k:A->bool) =
                       (INTERS:((A->bool)->bool)->A->bool)
                       (V:(A->bool)->bool)) [22]
              proof
                assume (U:(A->bool)->bool) = {(k:A->bool)} [23];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SING]),4,8,7,12,20,19,18,23;
              ~((U:(A->bool)->bool) = {(k:A->bool)})
              ==> (?(V:(A->bool)->bool).
                       (V:(A->bool)->bool) SUBSET
                       (k:A->bool) INSERT
                       ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                       (FINITE:((A->bool)->bool)->bool)
                       (V:(A->bool)->bool) /\
                       (INTERS:((A->bool)->bool)->A->bool)
                       {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                       (t:A->bool) IN
                       (U:(A->bool)->bool) DELETE (k:A->bool)} =
                       (INTERS:((A->bool)->bool)->A->bool)
                       (V:(A->bool)->bool)) [24]
              proof
                assume ~((U:(A->bool)->bool) = {(k:A->bool)}) [25];
                !(t:A->bool).
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)
                    ==> (k:A->bool) INTER (t:A->bool) IN
                        {(l:A->bool) | (l:A->bool) SUBSET (k:A->bool)} [26]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_ELIM_THM; INTER_SUBSET]),4,8,7,12,20,19,18,25;
                !(x:A->bool).
                    (x:A->bool) IN
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)}
                    ==> (x:A->bool) IN
                        {(l:A->bool) | (l:A->bool) SUBSET (k:A->bool)} [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC]),4,8,7,12,20,19,18,25,26;
                {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                (t:A->bool) IN
                (U:(A->bool)->bool) DELETE (k:A->bool)} SUBSET
                {(l:A->bool) | (l:A->bool) SUBSET (k:A->bool)} [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [SUBSET]),4,8,7,12,20,19,18,25,27;
                (FINITE:((A->bool)->bool)->bool)
                {(l:A->bool) | (l:A->bool) SUBSET (k:A->bool)} /\
                {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                (t:A->bool) IN
                (U:(A->bool)->bool) DELETE (k:A->bool)} SUBSET
                {(l:A->bool) | (l:A->bool) SUBSET (k:A->bool)} [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_POWERSET]),4,8,7,12,20,19,18,25,28;
                ?(t:(A->bool)->bool).
                    (FINITE:((A->bool)->bool)->bool)
                    (t:(A->bool)->bool) /\
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)} SUBSET
                    (t:(A->bool)->bool) [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{l:A->bool | l SUBSET k}")),4,8,7,12,20,19,18,25,29;
                (FINITE:((A->bool)->bool)->bool)
                {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                (t:A->bool) IN
                (U:(A->bool)->bool) DELETE (k:A->bool)} [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,8,7,12,20,19,18,25,30;
                !(V:(A->bool)->bool).
                    (FINITE:((A->bool)->bool)->bool)
                    (V:(A->bool)->bool) /\
                    (V:(A->bool)->bool) SUBSET
                    (U:(A->bool)->bool) DELETE (k:A->bool) /\
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    (V:(A->bool)->bool)
                    ==> (k:A->bool) INSERT
                        (k:A->bool) INSERT
                        (V:(A->bool)->bool) SUBSET
                        (k:A->bool) INSERT
                        ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                        (FINITE:((A->bool)->bool)->bool)
                        (V:(A->bool)->bool) /\
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((k:A->bool) INSERT (V:(A->bool)->bool))) [32]
                proof
                  let V be (A->bool)->bool;
                  (V:(A->bool)->bool) = {}
                  ==> (FINITE:((A->bool)->bool)->bool)
                      (V:(A->bool)->bool) /\
                      (V:(A->bool)->bool) SUBSET
                      (U:(A->bool)->bool) DELETE (k:A->bool) /\
                      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      (V:(A->bool)->bool)
                  ==> (k:A->bool) INSERT
                      (k:A->bool) INSERT
                      (V:(A->bool)->bool) SUBSET
                      (k:A->bool) INSERT
                      ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                      (FINITE:((A->bool)->bool)->bool)
                      (V:(A->bool)->bool) /\
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((k:A->bool) INSERT (V:(A->bool)->bool))) [33]
                  proof
                    assume (V:(A->bool)->bool) = {} [34];
                    (FINITE:((A->bool)->bool)->bool) {} /\
                    {} SUBSET (U:(A->bool)->bool) DELETE (k:A->bool) /\
                    (U:(A->bool)->bool) DELETE (k:A->bool) = {}
                    ==> {(k:A->bool), (k:A->bool)} SUBSET
                        (k:A->bool) INSERT
                        ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                        (FINITE:((A->bool)->bool)->bool) {} /\
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                        (INTERS:((A->bool)->bool)->A->bool)
                        {(k:A->bool) INTER (k:A->bool)} [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_EMPTY; FINITE_DELETE]),4,8,7,12,20,19,18,25,34;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMAGE_CLAUSES; IMAGE_EQ_EMPTY]),4,8,7,12,20,19,18,25,34,35;
                  ~((V:(A->bool)->bool) = {})
                  ==> (FINITE:((A->bool)->bool)->bool)
                      (V:(A->bool)->bool) /\
                      (V:(A->bool)->bool) SUBSET
                      (U:(A->bool)->bool) DELETE (k:A->bool) /\
                      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                      (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      (V:(A->bool)->bool)
                  ==> (k:A->bool) INSERT
                      (k:A->bool) INSERT
                      (V:(A->bool)->bool) SUBSET
                      (k:A->bool) INSERT
                      ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                      (FINITE:((A->bool)->bool)->bool)
                      (V:(A->bool)->bool) /\
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((k:A->bool) INSERT (V:(A->bool)->bool))) [36]
                  proof
                    assume ~((V:(A->bool)->bool) = {}) [37];
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    (V:(A->bool)->bool)
                    ==> (V:(A->bool)->bool) SUBSET
                        (U:(A->bool)->bool) DELETE (k:A->bool)
                    ==> (FINITE:((A->bool)->bool)->bool)
                        (V:(A->bool)->bool)
                    ==> (k:A->bool) INSERT
                        (k:A->bool) INSERT
                        (V:(A->bool)->bool) SUBSET
                        (k:A->bool) INSERT
                        ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                        (FINITE:((A->bool)->bool)->bool)
                        (V:(A->bool)->bool) /\
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                        (INTERS:((A->bool)->bool)->A->bool)
                        (((k:A->bool) INTER (k:A->bool)) INSERT
                         (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         (V:(A->bool)->bool)) [38]
                    proof
                      assume (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                             (\(t:A->bool).
                                  (k:A->bool) INTER (t:A->bool))
                             ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                             (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                             (\(t:A->bool).
                                  (k:A->bool) INTER (t:A->bool))
                             (V:(A->bool)->bool) [39];
                      assume (V:(A->bool)->bool) SUBSET
                             (U:(A->bool)->bool) DELETE (k:A->bool) [40];
                      assume (FINITE:((A->bool)->bool)->bool)
                             (V:(A->bool)->bool) [41];
                      (k:A->bool) INSERT
                      (k:A->bool) INSERT
                      (V:(A->bool)->bool) SUBSET
                      (k:A->bool) INSERT
                      ((U:(A->bool)->bool) DELETE (k:A->bool)) [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,8,7,12,20,19,18,25,37,41,40,39;
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      (V:(A->bool)->bool)) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      {(k:A->bool) INTER (k:A->bool) INTER (x:A->bool) | 
                      (x:A->bool) IN
                      (V:(A->bool)->bool)} [43]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC
  [SIMPLE_IMAGE; SET_RULE (parse_term "k INTER k INTER s = k INTER s")]),4,8,7,12,20,19,18,25,37,41,40,39;
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      (V:(A->bool)->bool)) =
                      (if (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                          (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                          (V:(A->bool)->bool) =
                          {}
                       then (k:A->bool)
                       else (INTERS:((A->bool)->bool)->A->bool)
                            {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                            (t:A->bool) IN
                            (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                            (\(t:A->bool).
                                 (k:A->bool) INTER (t:A->bool))
                            (V:(A->bool)->bool)}) [44]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [IMAGE_EQ_EMPTY;
  SET_RULE (parse_term "{g y | y IN IMAGE f s} = {g(f x) | x IN s}")]),4,8,7,12,20,19,18,25,37,41,40,39,43;
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      (V:(A->bool)->bool)) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      (((k:A->bool) INTER (k:A->bool)) INSERT
                       (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                       (V:(A->bool)->bool)) [45]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_IDEMPOT; INTER_INTERS; INTERS_INSERT]),4,8,7,12,20,19,18,25,37,41,40,39,44;
                      (FINITE:((A->bool)->bool)->bool)
                      (V:(A->bool)->bool) /\
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                      ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      (((k:A->bool) INTER (k:A->bool)) INSERT
                       (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                       (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                       (V:(A->bool)->bool)) [46]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,7,12,20,19,18,25,37,41,40,39,45;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,8,7,12,20,19,18,25,37,41,40,39,42,46;
                    (FINITE:((A->bool)->bool)->bool)
                    (V:(A->bool)->bool) /\
                    (V:(A->bool)->bool) SUBSET
                    (U:(A->bool)->bool) DELETE (k:A->bool) /\
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    (V:(A->bool)->bool)
                    ==> (k:A->bool) INSERT
                        (k:A->bool) INSERT
                        (V:(A->bool)->bool) SUBSET
                        (k:A->bool) INSERT
                        ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                        (FINITE:((A->bool)->bool)->bool)
                        (V:(A->bool)->bool) /\
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                        (INTERS:((A->bool)->bool)->A->bool)
                        (((k:A->bool) INTER (k:A->bool)) INSERT
                         (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         (V:(A->bool)->bool)) [47]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,8,7,12,20,19,18,25,37,38;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMAGE_CLAUSES; IMAGE_EQ_EMPTY]),4,8,7,12,20,19,18,25,37,47;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "V:(A->bool)->bool = {}")),4,8,7,12,20,19,18,25,33,36;
                !(t:(A->bool)->bool).
                    (FINITE:((A->bool)->bool)->bool)
                    (t:(A->bool)->bool) /\
                    (t:(A->bool)->bool) SUBSET
                    (U:(A->bool)->bool) DELETE (k:A->bool) /\
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                    (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                    (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                    (t:(A->bool)->bool)
                    ==> (k:A->bool) INSERT
                        (k:A->bool) INSERT
                        (t:(A->bool)->bool) SUBSET
                        (k:A->bool) INSERT
                        ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                        (FINITE:((A->bool)->bool)->bool)
                        (t:(A->bool)->bool) /\
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                        (INTERS:((A->bool)->bool)->A->bool)
                        ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                         (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                        ((k:A->bool) INSERT (t:(A->bool)->bool))) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "V:(A->bool)->bool")),4,8,7,12,20,19,18,25,32;
                (?(t:(A->bool)->bool).
                     (FINITE:((A->bool)->bool)->bool)
                     (t:(A->bool)->bool) /\
                     (t:(A->bool)->bool) SUBSET
                     (U:(A->bool)->bool) DELETE (k:A->bool) /\
                     (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                     (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                     ((U:(A->bool)->bool) DELETE (k:A->bool)) =
                     (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                     (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                     (t:(A->bool)->bool))
                ==> (?(V:(A->bool)->bool).
                         (k:A->bool) INSERT
                         (k:A->bool) INSERT
                         (V:(A->bool)->bool) SUBSET
                         (k:A->bool) INSERT
                         ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                         (FINITE:((A->bool)->bool)->bool)
                         (V:(A->bool)->bool) /\
                         (INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                          (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                         (INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                          (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         ((k:A->bool) INSERT (V:(A->bool)->bool)))) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,8,7,12,20,19,18,25,48;
                (FINITE:((A->bool)->bool)->bool)
                ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                ((U:(A->bool)->bool) DELETE (k:A->bool)))
                ==> (?(V:(A->bool)->bool).
                         (k:A->bool) INSERT
                         (k:A->bool) INSERT
                         (V:(A->bool)->bool) SUBSET
                         (k:A->bool) INSERT
                         ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                         (FINITE:((A->bool)->bool)->bool)
                         (V:(A->bool)->bool) /\
                         (INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                          (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                         (INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                          (\(t:A->bool). (k:A->bool) INTER (t:A->bool))
                         ((k:A->bool) INSERT (V:(A->bool)->bool)))) [50]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [FINITE_IMAGE_EQ]),4,8,7,12,20,19,18,25,49;
                (FINITE:((A->bool)->bool)->bool)
                {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                (t:A->bool) IN
                (U:(A->bool)->bool) DELETE (k:A->bool)}
                ==> (?(V:(A->bool)->bool).
                         (k:A->bool) INSERT
                         (k:A->bool) INSERT
                         (V:(A->bool)->bool) SUBSET
                         (k:A->bool) INSERT
                         ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                         (FINITE:((A->bool)->bool)->bool)
                         (V:(A->bool)->bool) /\
                         (INTERS:((A->bool)->bool)->A->bool)
                         {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                         (t:A->bool) IN
                         (U:(A->bool)->bool) DELETE (k:A->bool)} =
                         (INTERS:((A->bool)->bool)->A->bool)
                         {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                         (t:A->bool) IN
                         (k:A->bool) INSERT (V:(A->bool)->bool)}) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),4,8,7,12,20,19,18,25,50;
                ?(V:(A->bool)->bool).
                    (k:A->bool) INSERT
                    (k:A->bool) INSERT
                    (V:(A->bool)->bool) SUBSET
                    (k:A->bool) INSERT
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                    (FINITE:((A->bool)->bool)->bool)
                    (V:(A->bool)->bool) /\
                    (INTERS:((A->bool)->bool)->A->bool)
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)} =
                    (INTERS:((A->bool)->bool)->A->bool)
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (k:A->bool) INSERT (V:(A->bool)->bool)} [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE {k INTER t:A->bool | t | t IN U DELETE k}")
  MP_TAC),4,8,7,12,20,19,18,25,31,51;
                ?(V:(A->bool)->bool).
                    (k:A->bool) INSERT
                    (k:A->bool) INSERT
                    (V:(A->bool)->bool) SUBSET
                    (k:A->bool) INSERT
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                    (FINITE:((A->bool)->bool)->bool)
                    ((k:A->bool) INSERT
                     (k:A->bool) INSERT
                     (V:(A->bool)->bool)) /\
                    (INTERS:((A->bool)->bool)->A->bool)
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)} =
                    (k:A->bool) INTER
                    (INTERS:((A->bool)->bool)->A->bool)
                    ((k:A->bool) INSERT (V:(A->bool)->bool)) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_INTERS; FINITE_INSERT; NOT_INSERT_EMPTY]),4,8,7,12,20,19,18,25,52;
                ?(V:(A->bool)->bool).
                    (k:A->bool) INSERT
                    (k:A->bool) INSERT
                    (V:(A->bool)->bool) SUBSET
                    (k:A->bool) INSERT
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                    (FINITE:((A->bool)->bool)->bool)
                    ((k:A->bool) INSERT
                     (k:A->bool) INSERT
                     (V:(A->bool)->bool)) /\
                    (INTERS:((A->bool)->bool)->A->bool)
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)} =
                    (INTERS:((A->bool)->bool)->A->bool)
                    ((k:A->bool) INSERT
                     (k:A->bool) INSERT
                     (V:(A->bool)->bool)) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [INTERS_INSERT]),4,8,7,12,20,19,18,25,53;
                ?(k':A->bool) (V:(A->bool)->bool).
                    (k':A->bool) INSERT
                    (k':A->bool) INSERT
                    (V:(A->bool)->bool) SUBSET
                    (k:A->bool) INSERT
                    ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                    (FINITE:((A->bool)->bool)->bool)
                    ((k':A->bool) INSERT
                     (k':A->bool) INSERT
                     (V:(A->bool)->bool)) /\
                    (INTERS:((A->bool)->bool)->A->bool)
                    {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                    (t:A->bool) IN
                    (U:(A->bool)->bool) DELETE (k:A->bool)} =
                    (INTERS:((A->bool)->bool)->A->bool)
                    ((k':A->bool) INSERT
                     (k':A->bool) INSERT
                     (V:(A->bool)->bool)) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:A->bool")),4,8,7,12,20,19,18,25,54;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "!k. (?s. P(k INSERT k INSERT s)) ==> (?s. P s)"))),4,8,7,12,20,19,18,25,55;
              ?(V:(A->bool)->bool).
                  (V:(A->bool)->bool) SUBSET
                  (k:A->bool) INSERT
                  ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                  (FINITE:((A->bool)->bool)->bool) (V:(A->bool)->bool) /\
                  (if (U:(A->bool)->bool) = {(k:A->bool)}
                   then (k:A->bool)
                   else (INTERS:((A->bool)->bool)->A->bool)
                        {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                        (t:A->bool) IN
                        (U:(A->bool)->bool) DELETE (k:A->bool)}) =
                  (INTERS:((A->bool)->bool)->A->bool)
                  (V:(A->bool)->bool) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,8,7,12,20,19,18,22,24;
              ?(V:(A->bool)->bool).
                  (V:(A->bool)->bool) SUBSET
                  (k:A->bool) INSERT
                  ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                  (FINITE:((A->bool)->bool)->bool) (V:(A->bool)->bool) /\
                  (if (U:(A->bool)->bool) DELETE (k:A->bool) = {}
                   then (k:A->bool)
                   else (INTERS:((A->bool)->bool)->A->bool)
                        {(k:A->bool) INTER (t:A->bool) | (t:A->bool) | 
                        (t:A->bool) IN
                        (U:(A->bool)->bool) DELETE (k:A->bool)}) =
                  (INTERS:((A->bool)->bool)->A->bool)
                  (V:(A->bool)->bool) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "a IN s ==> (s DELETE a = {} <=> s = {a})")]),4,8,7,12,20,19,18,56;
              ?(V:(A->bool)->bool).
                  (V:(A->bool)->bool) SUBSET
                  (k:A->bool) INSERT
                  ((U:(A->bool)->bool) DELETE (k:A->bool)) /\
                  (FINITE:((A->bool)->bool)->bool) (V:(A->bool)->bool) /\
                  (INTERS:((A->bool)->bool)->A->bool)
                  ((k:A->bool) INSERT
                   ((U:(A->bool)->bool) DELETE (k:A->bool))) =
                  (INTERS:((A->bool)->bool)->A->bool)
                  (V:(A->bool)->bool) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_INTERS; INTERS_INSERT]),4,8,7,12,20,19,18,57;
              ?(V:(A->bool)->bool).
                  (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool) /\
                  (FINITE:((A->bool)->bool)->bool) (V:(A->bool)->bool) /\
                  (INTERS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool) =
                  (INTERS:((A->bool)->bool)->A->bool)
                  (V:(A->bool)->bool) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "U = k INSERT (U DELETE (k:A->bool))") SUBST1_TAC),4,8,7,12,20,19,18,21,58;
              (?(V:(A->bool)->bool).
                   (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool) /\
                   (FINITE:((A->bool)->bool)->bool) (V:(A->bool)->bool) /\
                   (INTERS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool) =
                   (INTERS:((A->bool)->bool)->A->bool)
                   (V:(A->bool)->bool))
              ==> ~((s:A->bool) INTER
                    (INTERS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool) =
                    {}) [60]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,8,7,12,20,19,18;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?V. V SUBSET U /\\ FINITE V /\\ INTERS U :A->bool = INTERS V")
  MP_TAC),4,8,7,12,20,19,18,59,60;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k:A->bool. k IN U /\\ k SUBSET u /\\ FINITE k")
  STRIP_ASSUME_TAC),4,8,7,12,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "FINITE(U:(A->bool)->bool)")),4,8,7,9,11;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,6;
      !(f:(A->bool)->bool).
          (!(c:A->bool).
               (c:A->bool) IN (f:(A->bool)->bool)
               ==> (c:A->bool) = (u:A->bool) \/
                   (c:A->bool) SUBSET (u:A->bool) /\
                   (FINITE:(A->bool)->bool) (c:A->bool)) /\
          (!(f':(A->bool)->bool).
               (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
               (f':(A->bool)->bool) SUBSET (f:(A->bool)->bool)
               ==> ~((s:A->bool) INTER
                     (INTERS:((A->bool)->bool)->A->bool)
                     (f':(A->bool)->bool) =
                     {}))
          ==> ~((s:A->bool) INTER
                (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
                {}) [61]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "U:(A->bool)->bool")),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,61;
    ~((s:A->bool) SUBSET (u:A->bool))
    ==> ((s:A->bool) SUBSET (u:A->bool) /\
    (!(f:(A->bool)->bool).
    (!(c:A->bool).
         (c:A->bool) IN (f:(A->bool)->bool)
         ==> (c:A->bool) = (u:A->bool) \/
             (c:A->bool) SUBSET (u:A->bool) /\
             (FINITE:(A->bool)->bool) (c:A->bool)) /\
    (!(f':(A->bool)->bool).
         (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
         (f':(A->bool)->bool) SUBSET (f:(A->bool)->bool)
         ==> ~((s:A->bool) INTER
               (INTERS:((A->bool)->bool)->A->bool) (f':(A->bool)->bool) =
               {}))
    ==> ~((s:A->bool) INTER
          (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
          {}))) =
    ((s:A->bool) SUBSET (u:A->bool)) [62]
    proof
      assume ~((s:A->bool) SUBSET (u:A->bool)) [63];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),63;
    ((s:A->bool) SUBSET (u:A->bool) /\
    (!(f:(A->bool)->bool).
    (!(c:A->bool).
     (c:A->bool) IN (f:(A->bool)->bool)
     ==> (c:A->bool) = (u:A->bool) \/
         (c:A->bool) SUBSET (u:A->bool) /\
         (FINITE:(A->bool)->bool) (c:A->bool)) /\
    (!(f':(A->bool)->bool).
     (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
     (f':(A->bool)->bool) SUBSET (f:(A->bool)->bool)
     ==> ~((s:A->bool) INTER
           (INTERS:((A->bool)->bool)->A->bool) (f':(A->bool)->bool) =
           {}))
    ==> ~((s:A->bool) INTER
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
      {}))) =
    ((s:A->bool) SUBSET (u:A->bool)) [64]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(s:A->bool) SUBSET u")),3,62;
    ((s:A->bool) SUBSET
    (topspace:(A)topology->A->bool)
    ((cofinite_topology:(A->bool)->(A)topology) (u:A->bool)) /\
    (!(f:(A->bool)->bool).
    (!(c:A->bool).
     (c:A->bool) IN (f:(A->bool)->bool)
     ==> (c:A->bool) = (u:A->bool) \/
         (c:A->bool) SUBSET (u:A->bool) /\
         (FINITE:(A->bool)->bool) (c:A->bool)) /\
    (!(f':(A->bool)->bool).
     (FINITE:((A->bool)->bool)->bool) (f':(A->bool)->bool) /\
     (f':(A->bool)->bool) SUBSET (f:(A->bool)->bool)
     ==> ~((s:A->bool) INTER
           (INTERS:((A->bool)->bool)->A->bool) (f':(A->bool)->bool) =
           {}))
    ==> ~((s:A->bool) INTER
      (INTERS:((A->bool)->bool)->A->bool) (f:(A->bool)->bool) =
      {}))) =
    ((s:A->bool) SUBSET (u:A->bool)) [65]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TOPSPACE_COFINITE_TOPOLOGY]),64;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMPACT_IN_FIP; CLOSED_IN_COFINITE_TOPOLOGY]),65;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COMPACT_SPACE_COFINITE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. compact_space(cofinite_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:359:4:COMPACT_SPACE_COFINITE_TOPOLOGY:0", {miz|!(u:A->bool). (compact_space (cofinite_topology u)) by REWRITE_TAC [compact_space; COMPACT_IN_COFINITE_TOPOLOGY; TOPSPACE_COFINITE_TOPOLOGY; SUBSET_REFL];
|miz}));;

let HAUSDORFF_SPACE_SUBTOPOLOGY_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        hausdorff_space (subtopology (cofinite_topology u) s) <=>
        FINITE(u INTER s)`,
  ("@binding:Multivariate/specialtopologies.ml:364:4:HAUSDORFF_SPACE_SUBTOPOLOGY_COFINITE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  forall s.
      s SUBSET u
      ==> (hausdorff_space (subtopology (cofinite_topology u) s) <=>
           FINITE s) [sufficient4]
  proof
    let s be A->bool;
    assume s SUBSET u [hyp];
    now [forward]
      assume hausdorff_space (subtopology (cofinite_topology u) s) [hyp2];
      thus FINITE s
      proof
        cases;
        suppose exists a. s SUBSET {a} [case_hyp];
        qed by ASM_MESON_TAC [FINITE_SUBSET; FINITE_SING], hyp, hyp2, case_hyp;
        suppose ~(exists a. s SUBSET {a}) [case_hyp2];
          exists a b. a IN s /\ b IN s /\ ~(a = b) [fact] by MATCH_MP
            (SET_RULE
               `~(?a. s SUBSET {a}) ==> ?a b. a IN s /\ b IN s /\ ~(a = b)`), case_hyp2;
          forall a b. a IN s /\ b IN s /\ ~(a = b) ==> FINITE s [sufficient6]
          proof
            let a b be A;
            assume a IN s /\ b IN s /\ ~(a = b) [hyp3];
            forall t.
                t = {} \/ t SUBSET u /\ FINITE (u DIFF t)
                ==> (forall t'.
                         t' = {} \/ t' SUBSET u /\ FINITE (u DIFF t')
                         ==> a IN s /\ a IN t
                         ==> b IN s /\ b IN t'
                         ==> DISJOINT (s INTER t) (s INTER t')
                         ==> FINITE s) [sufficient11]
            proof
              let t be A->bool;
              now [first]
                assume t = {} [hyp4];
                thus forall t'.
                    t' = {} \/ t' SUBSET u /\ FINITE (u DIFF t')
                    ==> a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> FINITE s by ASM SET_TAC [], hyp, hyp3, hyp4;
              end;
              now [second]
                assume t SUBSET u [hyp5];
                assume FINITE (u DIFF t) [hyp6];
                thus forall t'.
                    t' = {} \/ t' SUBSET u /\ FINITE (u DIFF t')
                    ==> a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> FINITE s
                proof
                  let t' be A->bool;
                  now [first2]
                    assume t' = {} [hyp7];
                    thus a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> FINITE s by ASM SET_TAC [], hyp, hyp3, hyp5, hyp6, hyp7;
                  end;
                  now [second2]
                    assume t' SUBSET u [hyp8];
                    assume FINITE (u DIFF t') [hyp9];
                    thus a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> FINITE s
                    proof
                      now [sufficient12]
                        assume a IN t [hyp10];
                        assume b IN t' [hyp11];
                        assume DISJOINT (s INTER t) (s INTER t') [hyp12];
                        thus FINITE s
                        proof
                          exists t. FINITE t /\ s SUBSET t [sufficient13]
                          proof
                            take u DIFF t UNION u DIFF t';
                          qed by (ASM_REWRITE_TAC [FINITE_UNION] THEN ASM SET_TAC []), hyp, hyp3, hyp5, hyp6, hyp8, hyp9, hyp10, hyp11, hyp12;
                        qed by MATCH_MP_TAC FINITE_SUBSET, sufficient13;
                      end;
                    qed by REPEAT STRIP_TAC, hyp, hyp3, hyp5, hyp6, hyp8, hyp9, sufficient12;
                  end;
                qed by STRIP_TAC, hyp, hyp3, hyp5, hyp6, first2, second2;
              end;
            qed by STRIP_TAC, hyp, hyp3, first, second;
            forall t.
                open_in (cofinite_topology u) t
                ==> (forall t'.
                         open_in (cofinite_topology u) t'
                         ==> a IN s INTER t
                         ==> b IN s INTER t'
                         ==> DISJOINT (s INTER t) (s INTER t')
                         ==> FINITE s) [sufficient10] by REWRITE_TAC [IN_INTER; OPEN_IN_COFINITE_TOPOLOGY], sufficient11;
            forall u'.
                open_in (subtopology (cofinite_topology u) s) u'
                ==> (forall v.
                         open_in (subtopology (cofinite_topology u) s) v
                         ==> a IN u'
                         ==> b IN v
                         ==> DISJOINT u' v
                         ==> FINITE s) [sufficient9] by REWRITE_TAC [OPEN_IN_SUBTOPOLOGY_ALT; FORALL_IN_GSPEC], sufficient10;
            (exists u' v.
                 open_in (subtopology (cofinite_topology u) s) u' /\
                 open_in (subtopology (cofinite_topology u) s) v /\
                 a IN u' /\
                 b IN v /\
                 DISJOINT u' v)
            ==> FINITE s [sufficient8] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; RIGHT_FORALL_IMP_THM; IMP_CONJ], sufficient9;
            (a IN topspace (subtopology (cofinite_topology u) s) /\
             b IN topspace (subtopology (cofinite_topology u) s) /\
             ~(a = b)
             ==> (exists u' v.
                      open_in (subtopology (cofinite_topology u) s) u' /\
                      open_in (subtopology (cofinite_topology u) s) v /\
                      a IN u' /\
                      b IN v /\
                      DISJOINT u' v))
            ==> FINITE s [sufficient7] by ASM_SIMP_TAC [TOPSPACE_SUBTOPOLOGY_SUBSET; TOPSPACE_COFINITE_TOPOLOGY], hyp, hyp3, sufficient8;
          qed by FIRST_X_ASSUM
            ((o) ((o) MP_TAC (SPECL [`a:A`; `b:A`]))
               (GEN_REWRITE_RULE I [hausdorff_space])), hyp, hyp2, hyp3, sufficient7;
          (exists a b. a IN s /\ b IN s /\ ~(a = b)) ==> FINITE s [sufficient5] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient6;
        qed by MATCH_MP_TAC, sufficient5, fact;
      end;
    end;
    now [backward]
      assume FINITE s [hyp13];
      thus hausdorff_space (subtopology (cofinite_topology u) s)
      proof
        forall x y.
            x IN s /\ y IN s /\ ~(x = y)
            ==> (exists u' v.
                     open_in (subtopology (cofinite_topology u) s) u' /\
                     open_in (subtopology (cofinite_topology u) s) v /\
                     x IN u' /\
                     y IN v /\
                     DISJOINT u' v) [sufficient14]
        proof
          let x y be A;
          assume x IN s /\ y IN s /\ ~(x = y) [hyp14];
          exists t t'.
              (t = {} \/ t SUBSET u /\ FINITE (u DIFF t)) /\
              (t' = {} \/ t' SUBSET u /\ FINITE (u DIFF t')) /\
              x IN s INTER t /\
              y IN s INTER t' /\
              DISJOINT (s INTER t) (s INTER t') [sufficient17]
          proof
            take x INSERT (u DIFF s);
            take y INSERT (u DIFF s);
            x INSERT (u DIFF s) SUBSET u [branch] by ASM SET_TAC [], hyp, hyp13, hyp14;
            FINITE (u DIFF x INSERT (u DIFF s)) [branch2]
            proof
              FINITE s /\ u DIFF x INSERT (u DIFF s) SUBSET s [sufficient19] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp13, hyp14;
            qed by TRY
              (then_ (MATCH_MP_TAC FINITE_SUBSET) (EXISTS_TAC `s:A->bool`)), hyp, hyp13, hyp14, sufficient19;
            y INSERT (u DIFF s) SUBSET u [branch3] by ASM SET_TAC [], hyp, hyp13, hyp14;
            FINITE (u DIFF y INSERT (u DIFF s)) [branch4]
            proof
              FINITE s /\ u DIFF y INSERT (u DIFF s) SUBSET s [sufficient20] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp13, hyp14;
            qed by TRY
              (then_ (MATCH_MP_TAC FINITE_SUBSET) (EXISTS_TAC `s:A->bool`)), hyp, hyp13, hyp14, sufficient20;
            x IN s INTER x INSERT (u DIFF s) [branch5] by ASM SET_TAC [], hyp, hyp13, hyp14;
            y IN s INTER y INSERT (u DIFF s) [branch6] by ASM SET_TAC [], hyp, hyp13, hyp14;
            DISJOINT (s INTER x INSERT (u DIFF s)) (s INTER y INSERT (u DIFF s)) [branch7] by ASM SET_TAC [], hyp, hyp13, hyp14;
            (x INSERT (u DIFF s) SUBSET u /\ FINITE (u DIFF x INSERT (u DIFF s))) /\
            (y INSERT (u DIFF s) SUBSET u /\ FINITE (u DIFF y INSERT (u DIFF s))) /\
            x IN s INTER x INSERT (u DIFF s) /\
            y IN s INTER y INSERT (u DIFF s) /\
            DISJOINT (s INTER x INSERT (u DIFF s)) (s INTER y INSERT (u DIFF s)) [sufficient18] by REPEAT CONJ_TAC, hyp, hyp13, hyp14, branch, branch2, branch3, branch4, branch5, branch6, branch7;
          qed by REWRITE_TAC [NOT_INSERT_EMPTY], sufficient18;
          exists t.
              (t = {} \/ t SUBSET u /\ FINITE (u DIFF t)) /\
              (exists t'.
                   (t' = {} \/ t' SUBSET u /\ FINITE (u DIFF t')) /\
                   x IN s INTER t /\
                   y IN s INTER t' /\
                   DISJOINT (s INTER t) (s INTER t')) [sufficient16] by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient17;
          exists u'.
              u' IN {s INTER t | open_in (cofinite_topology u) t} /\
              (exists v.
                   v IN {s INTER t | open_in (cofinite_topology u) t} /\
                   x IN u' /\
                   y IN v /\
                   DISJOINT u' v) [sufficient15] by REWRITE_TAC [EXISTS_IN_GSPEC; OPEN_IN_COFINITE_TOPOLOGY], sufficient16;
        qed by REWRITE_TAC [RIGHT_EXISTS_AND_THM; OPEN_IN_SUBTOPOLOGY_ALT], sufficient15;
      qed by ASM_SIMP_TAC
        [hausdorff_space; TOPSPACE_SUBTOPOLOGY_SUBSET; TOPSPACE_COFINITE_TOPOLOGY], hyp, hyp13, sufficient14;
    end;
  qed by EQ_TAC, forward, backward;
  u INTER s SUBSET u
  ==> (hausdorff_space (subtopology (cofinite_topology u) (u INTER s)) <=>
       FINITE (u INTER s)) [sufficient3] by SPEC_TAC (`u INTER (s:A->bool)`, `s:A->bool`), sufficient4;
  hausdorff_space (subtopology (cofinite_topology u) (u INTER s)) <=>
  FINITE (u INTER s) [sufficient2] by MP_TAC (SET_RULE `u INTER (s:A->bool) SUBSET u`), sufficient3;
  hausdorff_space
  (subtopology (cofinite_topology u)
  (topspace (cofinite_topology u) INTER s)) <=>
  FINITE (u INTER s) [sufficient] by REWRITE_TAC [TOPSPACE_COFINITE_TOPOLOGY], sufficient2;
qed by ONCE_REWRITE_TAC [SUBTOPOLOGY_RESTRICT], sufficient;
|miz}));;

let HAUSDORFF_SPACE_COFINITE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. hausdorff_space(cofinite_topology u) <=> FINITE u`,
  ("@binding:Multivariate/specialtopologies.ml:403:4:HAUSDORFF_SPACE_COFINITE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  hausdorff_space
  (subtopology (cofinite_topology u) (topspace (cofinite_topology u))) <=>
  FINITE u [sufficient] by REWRITE_TAC [HAUSDORFF_SPACE_SUBTOPOLOGY_COFINITE_TOPOLOGY; TOPSPACE_COFINITE_TOPOLOGY; INTER_IDEMPOT];
qed by ONCE_REWRITE_TAC [GSYM SUBTOPOLOGY_TOPSPACE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Countable-complement (cocountable) topology.                              *)
(* ------------------------------------------------------------------------- *)

let cocountable_topology = new_definition
 `cocountable_topology (u:A->bool) =
        topology ({} INSERT {s | s SUBSET u /\ COUNTABLE(u DIFF s)})`;;

let OPEN_IN_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        open_in (cocountable_topology u) s <=>
        s = {} \/ s SUBSET u /\ COUNTABLE(u DIFF s)`,
  ("@binding:Multivariate/specialtopologies.ml:417:4:OPEN_IN_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  istopology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) [first]
  proof
    (forall s.
         s IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
         ==> (forall t.
                  t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
                  ==> s INTER t = {} \/
                      s INTER t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)})) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
         ==> UNIONS k = {} \/
             UNIONS k IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) [sufficient5]
    proof
      thus forall s.
          s IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
          ==> (forall t.
                   t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
                   ==> s INTER t = {} \/
                       s INTER t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)})
      proof
        forall s.
            s SUBSET u /\ COUNTABLE (u DIFF s)
            ==> (forall t.
                     t SUBSET u /\ COUNTABLE (u DIFF t)
                     ==> s INTER t = {} \/
                         s INTER t SUBSET u /\ COUNTABLE (u DIFF s INTER t)) [sufficient15]
        proof
          let s be A->bool;
          assume s SUBSET u /\ COUNTABLE (u DIFF s) [hyp3];
          s SUBSET u [part3] by MESON_TAC, hyp3;
          COUNTABLE (u DIFF s) [part4] by MESON_TAC, hyp3;
          let t be A->bool;
          assume t SUBSET u /\ COUNTABLE (u DIFF t) [hyp4];
          t SUBSET u [part5] by MESON_TAC, hyp4;
          COUNTABLE (u DIFF t) [part6] by MESON_TAC, hyp4;
          s INTER t SUBSET u /\ COUNTABLE (u DIFF s UNION u DIFF t) [sufficient17] by (ASM_SIMP_TAC [COUNTABLE_UNION] THEN ASM SET_TAC []), part3, part4, part5, part6;
          s INTER t SUBSET u /\ COUNTABLE (u DIFF s INTER t) [sufficient16] by REWRITE_TAC
            [SET_RULE `u DIFF s INTER t = (u DIFF s) UNION (u DIFF t)`], sufficient17;
        qed by DISJ2_TAC, part3, part4, part5, part6, sufficient16;
      qed by REWRITE_TAC [IN_ELIM_THM], sufficient15;
      thus forall k.
          k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
          ==> UNIONS k = {} \/
              UNIONS k IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
      proof
        let k be (A->bool)->bool;
        forall v.
            v SUBSET {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\ ~(v = {})
            ==> UNIONS v IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient10]
        proof
          let v be (A->bool)->bool;
          (forall x. x IN v ==> x SUBSET u /\ COUNTABLE (u DIFF x)) /\ ~(v = {})
          ==> COUNTABLE (u DIFF UNIONS v) [sufficient12]
          proof
            assume (forall x. x IN v ==> x SUBSET u /\ COUNTABLE (u DIFF x)) /\ ~(v = {}) [hyp];
            forall x. x IN v ==> x SUBSET u /\ COUNTABLE (u DIFF x) [part] by MESON_TAC, hyp;
            ~(v = {}) [part2] by MESON_TAC, hyp;
            now [sufficient13]
              let s be A->bool;
              assume s IN v [hyp2];
              thus COUNTABLE (u DIFF UNIONS v)
              proof
                exists t. COUNTABLE t /\ u DIFF UNIONS v SUBSET t [sufficient14]
                proof
                  take u DIFF s;
                qed by (ASM_SIMP_TAC [] THEN ASM SET_TAC []), part, hyp2;
              qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient14;
            end;
          qed by FIRST_X_ASSUM
            ((o) (X_CHOOSE_TAC `s:A->bool`)
               (REWRITE_RULE [GSYM MEMBER_NOT_EMPTY])), part, part2, sufficient13;
          (forall x. x IN v ==> x IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) /\
          ~(v = {})
          ==> UNIONS v IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient11] by SIMP_TAC [IN_ELIM_THM; UNIONS_SUBSET], sufficient12;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [SUBSET], sufficient11;
        k DELETE {} SUBSET {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
        ~(k DELETE {} = {})
        ==> UNIONS (k DELETE {}) IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient9] by SPEC_TAC
          (`(k DELETE {}):(A->bool)->bool`,
            `v:(A->bool)->bool`), sufficient10;
        k DELETE {} SUBSET {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
        ~(k DELETE {} = {})
        ==> UNIONS k IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient8] by ONCE_REWRITE_TAC [GSYM UNIONS_DELETE_EMPTY], sufficient9;
        k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
        ~(forall t. t IN k ==> t = {})
        ==> UNIONS k IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient7] by DISCH_THEN
          ((o) MP_TAC
             (MATCH_MP
                (SET_RULE
                   `k SUBSET a INSERT s /\ ~(!x. x IN k ==> x = a)
              ==> k DELETE a SUBSET s /\ ~(k DELETE a = {})`))), sufficient8;
        k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
        ==> (forall t. t IN k ==> t = {}) \/
            UNIONS k IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)} [sufficient6] by REWRITE_TAC [TAUT `p ==> q \/ r <=> p /\ ~q ==> r`], sufficient7;
      qed by REWRITE_TAC [EMPTY_UNIONS], sufficient6;
    end;
    {} IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
    (({} INTER {} IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
      (forall t.
           t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
           ==> {} INTER t IN
               {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)})) /\
     (forall s.
          s IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
          ==> s INTER {} IN
              {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
              (forall t.
                   t IN {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
                   ==> s INTER t IN
                       {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}))) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
         ==> UNIONS k IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) [sufficient4] by REWRITE_TAC [IN_INSERT; INTER_EMPTY], sufficient5;
    {} IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
    (forall s t.
         s IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)} /\
         t IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
         ==> s INTER t IN
             {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) /\
    (forall k.
         k SUBSET {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
         ==> UNIONS k IN {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) [sufficient3] by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_INSERT], sufficient4;
  qed by REWRITE_TAC [istopology], sufficient3;
  open_in (topology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)})) =
  {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}
  ==> (open_in
       (topology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}))
       s <=>
       s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s)) [second]
  proof
    ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}) s <=>
    s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s) [sufficient18] by (GEN_REWRITE_TAC LAND_CONV [GSYM IN] THEN REWRITE_TAC [IN_ELIM_THM; IN_INSERT]);
  qed by DISCH_THEN SUBST1_TAC, sufficient18;
  (istopology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)})
   ==> open_in
       (topology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)})) =
       {} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)})
  ==> (open_in
       (topology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}))
       s <=>
       s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s)) [sufficient2] by ANTS_TAC, first, second;
  open_in (topology ({} INSERT {s | s SUBSET u /\ COUNTABLE (u DIFF s)}))
  s <=>
  s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s) [sufficient] by W
    ((o)
       ((o)
          ((o)
             ((o) ((o) ((o) MP_TAC fst) EQ_IMP_RULE)
                (PART_MATCH ((o) lhand rand) (CONJUNCT2 topology_tybij))) rator)
          lhand) snd), sufficient2;
qed by REWRITE_TAC [cocountable_topology], sufficient;
|miz}));;

let TOPSPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. topspace(cocountable_topology u) = u`,
  ("@binding:Multivariate/specialtopologies.ml:450:4:TOPSPACE_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  (forall s. s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s) ==> s SUBSET u) /\
  (u = {} \/ u SUBSET u /\ COUNTABLE (u DIFF u)) [sufficient2] by (REWRITE_TAC [DIFF_EQ_EMPTY; COUNTABLE_EMPTY] THEN SET_TAC []);
  UNIONS {s | s = {} \/ s SUBSET u /\ COUNTABLE (u DIFF s)} = u [sufficient] by MATCH_MP_TAC
    (SET_RULE
       `(!s. P s ==> s SUBSET u) /\ P u ==> UNIONS {s | P s} = u`), sufficient2;
qed by REWRITE_TAC [topspace; OPEN_IN_COCOUNTABLE_TOPOLOGY], sufficient;
|miz}));;

let CLOSED_IN_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        closed_in (cocountable_topology u) s <=>
        s = u \/ s SUBSET u /\ COUNTABLE s`,
  ("@binding:Multivariate/specialtopologies.ml:457:4:CLOSED_IN_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  forall u (s :A->bool).
      (s :A->bool) SUBSET u /\
      (u DIFF (s :A->bool) = {} \/
       u DIFF (s :A->bool) SUBSET u /\
       COUNTABLE (u DIFF (u DIFF (s :A->bool)))) <=>
      (s :A->bool) = u \/ (s :A->bool) SUBSET u /\ COUNTABLE (s :A->bool) [sufficient]
  proof
    let u s be A->bool;
    cases;
    suppose s SUBSET u [case_hyp];
    qed by (ASM_SIMP_TAC [SET_RULE `s SUBSET u ==> u DIFF (u DIFF s) = s`] THEN ASM SET_TAC []), case_hyp;
    suppose ~(s SUBSET u) [case_hyp2];
    qed by (ASM_SIMP_TAC [SET_RULE `s SUBSET u ==> u DIFF (u DIFF s) = s`] THEN ASM SET_TAC []), case_hyp2;
  end;
qed by REWRITE_TAC
  [closed_in; OPEN_IN_COCOUNTABLE_TOPOLOGY; TOPSPACE_COCOUNTABLE_TOPOLOGY], sufficient;
|miz}));;

let T1_SPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. t1_space(cocountable_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:468:4:T1_SPACE_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  forall u (x :A).
      (x :A) IN topspace (cocountable_topology u)
      ==> {(x :A)} = u \/ {(x :A)} SUBSET u /\ COUNTABLE {(x :A)} [sufficient] by SIMP_TAC [COUNTABLE_SING; SING_SUBSET; TOPSPACE_COCOUNTABLE_TOPOLOGY];
qed by REWRITE_TAC [T1_SPACE_CLOSED_IN_SING; CLOSED_IN_COCOUNTABLE_TOPOLOGY], sufficient;
|miz}));;

let COCOUNTABLE_EQ_DISCRETE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. COUNTABLE u ==> cocountable_topology u = discrete_topology u`,
  ("@binding:Multivariate/specialtopologies.ml:473:4:COCOUNTABLE_EQ_DISCRETE_TOPOLOGY:0", {miz|!(u:A->bool). (COUNTABLE u ==> cocountable_topology u = discrete_topology u) by (SIMP_TAC
  [TOPOLOGY_EQ;
  OPEN_IN_DISCRETE_TOPOLOGY;
  OPEN_IN_COCOUNTABLE_TOPOLOGY;
  COUNTABLE_DIFF] THEN SET_TAC []);
|miz}));;

let CONNECTED_IN_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        ~COUNTABLE s /\ s SUBSET u
        ==> connected_in (cocountable_topology u) s`,
  ("@binding:Multivariate/specialtopologies.ml:479:4:CONNECTED_IN_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  now [branch]
    let e2 e1 u s be A->bool;
    assume ~COUNTABLE s [hyp];
    assume s SUBSET u [hyp2];
    assume e1 = u [hyp3];
    assume e2 = u [hyp4];
    assume s SUBSET e1 UNION e2 [hyp5];
    assume e1 INTER e2 INTER s = {} [hyp6];
    assume ~(e1 INTER s = {}) [hyp7];
    assume ~(e2 INTER s = {}) [hyp8];
    thus false by ASM SET_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
  end;
  now [branch2]
    let e2 e1 u s be A->bool;
    assume ~COUNTABLE s [hyp9];
    assume s SUBSET u [hyp10];
    assume e1 = u [hyp11];
    assume e2 SUBSET u [hyp12];
    assume COUNTABLE e2 [hyp13];
    assume s SUBSET e1 UNION e2 [hyp14];
    assume e1 INTER e2 INTER s = {} [hyp15];
    assume ~(e1 INTER s = {}) [hyp16];
    assume ~(e2 INTER s = {}) [hyp17];
    thus false by ASM SET_TAC [], hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, hyp16, hyp17;
  end;
  now [branch3]
    let e2 e1 u s be A->bool;
    assume ~COUNTABLE s [hyp18];
    assume s SUBSET u [hyp19];
    assume e1 SUBSET u [hyp20];
    assume COUNTABLE e1 [hyp21];
    assume e2 = u [hyp22];
    assume s SUBSET e1 UNION e2 [hyp23];
    assume e1 INTER e2 INTER s = {} [hyp24];
    assume ~(e1 INTER s = {}) [hyp25];
    assume ~(e2 INTER s = {}) [hyp26];
    thus false by ASM SET_TAC [], hyp18, hyp19, hyp20, hyp21, hyp22, hyp23, hyp24, hyp25, hyp26;
  end;
  now [branch4]
    let e2 e1 u s be A->bool;
    assume ~COUNTABLE s [hyp27];
    assume s SUBSET u [hyp28];
    assume e1 SUBSET u [hyp29];
    assume COUNTABLE e1 [hyp30];
    assume e2 SUBSET u [hyp31];
    assume COUNTABLE e2 [hyp32];
    assume s SUBSET e1 UNION e2 [hyp33];
    assume e1 INTER e2 INTER s = {} [hyp34];
    assume ~(e1 INTER s = {}) [hyp35];
    assume ~(e2 INTER s = {}) [hyp36];
    thus false by ASM_MESON_TAC [COUNTABLE_SUBSET; COUNTABLE_UNION], hyp27, hyp28, hyp29, hyp30, hyp31, hyp32, hyp33, hyp34, hyp35, hyp36;
  end;
  forall u (s :A->bool).
      ~COUNTABLE (s :A->bool) /\ (s :A->bool) SUBSET u
      ==> ~(exists e1 e2.
                (e1 = u \/ e1 SUBSET u /\ COUNTABLE e1) /\
                (e2 = u \/ e2 SUBSET u /\ COUNTABLE e2) /\
                (s :A->bool) SUBSET e1 UNION e2 /\
                e1 INTER e2 INTER (s :A->bool) = {} /\
                ~(e1 INTER (s :A->bool) = {}) /\
                ~(e2 INTER (s :A->bool) = {})) [sufficient2] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
  forall u (s :A->bool).
      ~COUNTABLE (s :A->bool) /\ (s :A->bool) SUBSET u
      ==> (s :A->bool) SUBSET topspace (cocountable_topology u) /\
          ~(exists e1 e2.
                (e1 = u \/ e1 SUBSET u /\ COUNTABLE e1) /\
                (e2 = u \/ e2 SUBSET u /\ COUNTABLE e2) /\
                (s :A->bool) SUBSET e1 UNION e2 /\
                e1 INTER e2 INTER (s :A->bool) = {} /\
                ~(e1 INTER (s :A->bool) = {}) /\
                ~(e2 INTER (s :A->bool) = {})) [sufficient] by SIMP_TAC [TOPSPACE_COCOUNTABLE_TOPOLOGY], sufficient2;
qed by REWRITE_TAC [CONNECTED_IN_CLOSED_IN; CLOSED_IN_COCOUNTABLE_TOPOLOGY], sufficient;
|miz}));;

let CONNECTED_SPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool.
        connected_space(cocountable_topology u) <=>
        (?a. u SUBSET {a}) \/ ~COUNTABLE u`,
  ("@binding:Multivariate/specialtopologies.ml:488:4:CONNECTED_SPACE_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  cases;
  suppose COUNTABLE u [case_hyp];
  qed by (ASM_SIMP_TAC [COCOUNTABLE_EQ_DISCRETE_TOPOLOGY] THEN REWRITE_TAC [CONNECTED_SPACE_DISCRETE_TOPOLOGY]), case_hyp;
  suppose ~COUNTABLE u [case_hyp2];
    ~COUNTABLE (topspace (cocountable_topology u)) /\
    topspace (cocountable_topology u) SUBSET u [sufficient3] by ASM_REWRITE_TAC [TOPSPACE_COCOUNTABLE_TOPOLOGY; SUBSET_REFL], case_hyp2;
    connected_in (cocountable_topology u)
    (topspace (cocountable_topology u)) [sufficient2] by MATCH_MP_TAC CONNECTED_IN_COCOUNTABLE_TOPOLOGY, sufficient3;
    connected_space (cocountable_topology u) [sufficient] by REWRITE_TAC [GSYM CONNECTED_IN_TOPSPACE], sufficient2;
  qed by ASM_SIMP_TAC [COCOUNTABLE_EQ_DISCRETE_TOPOLOGY], case_hyp2, sufficient;
end;
|miz}));;

let COMPACT_IN_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool. compact_in(cocountable_topology u) s <=>
                 s SUBSET u /\ FINITE s`,
  ("@binding:Multivariate/specialtopologies.ml:499:4:COMPACT_IN_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  cases;
  suppose s SUBSET u [case_hyp];
    compact_in (cocountable_topology u) s ==> s SUBSET u /\ FINITE s [forward]
    proof
      now [sufficient4]
        let t be A->bool;
        assume t SUBSET s [hyp];
        assume (:num) =_c t [hyp2];
        thus ~compact_in (cocountable_topology u) s
        proof
          FINITE (:num) <=> FINITE t [fact] by MATCH_MP CARD_FINITE_CONG, hyp2;
          ~FINITE t ==> ~compact_in (cocountable_topology u) s [sufficient6]
          proof
            cases;
            suppose t = {} [case_hyp2];
            qed by ASM_REWRITE_TAC [FINITE_EMPTY], case_hyp2;
            suppose ~(t = {}) [case_hyp3];
              assume ~FINITE t [hyp3];
              forall x.
                  x IN t
                  ==> t DIFF {x} = u \/ t DIFF {x} SUBSET u /\ COUNTABLE (t DIFF {x}) [branch]
              proof
                now [sufficient11]
                  let a be A;
                  thus a IN t
                  ==> t DIFF {a} = u \/ t DIFF {a} SUBSET u /\ COUNTABLE (t DIFF {a})
                  proof
                    assume a IN t [hyp4];
                    t DIFF {a} SUBSET u /\ COUNTABLE (t DIFF {a}) [sufficient12]
                    proof
                      thus t DIFF {a} SUBSET u by ASM SET_TAC [], case_hyp, hyp, hyp2, case_hyp3, hyp3, hyp4;
                      thus COUNTABLE (t DIFF {a})
                      proof
                        exists t'. COUNTABLE t' /\ t DIFF {a} SUBSET t' [sufficient13]
                        proof
                          take t;
                        qed by (REWRITE_TAC [SUBSET_DIFF; COUNTABLE; ge_c] THEN ASM_MESON_TAC [CARD_EQ_SYM; CARD_EQ_IMP_LE]), case_hyp, hyp, hyp2, case_hyp3, hyp3, hyp4;
                      qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient13;
                    end;
                  qed by DISJ2_TAC, case_hyp, hyp, hyp2, case_hyp3, hyp3, hyp4, sufficient12;
                end;
              qed by X_GEN_TAC `a:A`, case_hyp, hyp, hyp2, case_hyp3, hyp3, sufficient11;
              forall f'.
                  FINITE f' /\ f' SUBSET {t DIFF {x} | x | x IN t}
                  ==> ~(s INTER INTERS f' = {}) [branch2]
              proof
                now [sufficient15]
                  let v be A->bool;
                  thus FINITE v /\ v SUBSET t
                  ==> ~(s INTER INTERS (IMAGE (\x. t DIFF {x}) v) = {})
                  proof
                    assume FINITE v /\ v SUBSET t [hyp5];
                    ~(t DIFF v = {}) [sufficient19] by (ASM_SIMP_TAC
                      [SET_RULE `v SUBSET t ==> (t DIFF v = {} <=> t = v)`] THEN ASM_MESON_TAC []), case_hyp, hyp2, case_hyp3, hyp3, hyp5;
                    ~(t DIFF UNIONS (IMAGE (\x. {x}) v) = {}) [sufficient18] by REWRITE_TAC [GSYM SIMPLE_IMAGE; UNIONS_SINGS], sufficient19;
                    ~(t INTER INTERS {t DIFF u | u IN IMAGE (\x. {x}) v} = {}) [sufficient17] by REWRITE_TAC [GSYM DIFF_UNIONS], sufficient18;
                    ~(t INTER INTERS (IMAGE (\x. t DIFF {x}) v) = {}) [sufficient16] by REWRITE_TAC
                      [SET_RULE
                         `IMAGE (\x. t DIFF {x}) v = {t DIFF u | u IN IMAGE (\x. {x}) v}`], sufficient17;
                  qed by FIRST_X_ASSUM
                    ((o) MATCH_MP_TAC
                       (MATCH_MP
                          (SET_RULE
                             `t SUBSET s ==> ~(t INTER u = {}) ==> ~(s INTER u = {})`))), case_hyp, hyp, hyp2, case_hyp3, hyp3, hyp5, sufficient16;
                end;
                forall f'.
                    FINITE f' /\ f' SUBSET t
                    ==> ~(s INTER INTERS (IMAGE (\x. t DIFF {x}) f') = {}) [sufficient14] by X_GEN_TAC `v:A->bool`, case_hyp, hyp, hyp2, case_hyp3, hyp3, sufficient15;
              qed by REWRITE_TAC [FORALL_FINITE_SUBSET_IMAGE; SIMPLE_IMAGE], sufficient14;
              s INTER INTERS {t DIFF {x} | x | x IN t} = {} [branch3] by (REWRITE_TAC [INTERS_GSPEC] THEN ASM SET_TAC []), case_hyp, hyp, hyp2, case_hyp3, hyp3;
              ((forall x.
                    x IN t
                    ==> t DIFF {x} = u \/
                        t DIFF {x} SUBSET u /\ COUNTABLE (t DIFF {x})) /\
               (forall f'.
                    FINITE f' /\ f' SUBSET {t DIFF {x} | x | x IN t}
                    ==> ~(s INTER INTERS f' = {}))) /\
              s INTER INTERS {t DIFF {x} | x | x IN t} = {} [sufficient10] by REPEAT CONJ_TAC, case_hyp, hyp, hyp2, case_hyp3, hyp3, branch, branch2, branch3;
              ((forall c.
                    c IN {t DIFF {x} | x | x IN t}
                    ==> c = u \/ c SUBSET u /\ COUNTABLE c) /\
               (forall f'.
                    FINITE f' /\ f' SUBSET {t DIFF {x} | x | x IN t}
                    ==> ~(s INTER INTERS f' = {}))
               ==> ~(s INTER INTERS {t DIFF {x} | x | x IN t} = {}))
              ==> false [sufficient9] by REWRITE_TAC [NOT_IMP; FORALL_IN_GSPEC], sufficient10;
              ~(forall f.
                    (forall c. c IN f ==> c = u \/ c SUBSET u /\ COUNTABLE c) /\
                    (forall f'.
                         FINITE f' /\ f' SUBSET f ==> ~(s INTER INTERS f' = {}))
                    ==> ~(s INTER INTERS f = {})) [sufficient8] by DISCH_THEN ((o) MP_TAC (SPEC `{t DIFF {x:A} | x | x IN t}`)), case_hyp, hyp, hyp2, case_hyp3, hyp3, sufficient9;
              ~(s SUBSET topspace (cocountable_topology u) /\
                (forall f.
                     (forall c. c IN f ==> c = u \/ c SUBSET u /\ COUNTABLE c) /\
                     (forall f'.
                          FINITE f' /\ f' SUBSET f ==> ~(s INTER INTERS f' = {}))
                     ==> ~(s INTER INTERS f = {}))) [sufficient7] by ASM_REWRITE_TAC [TOPSPACE_COCOUNTABLE_TOPOLOGY], case_hyp, hyp, hyp2, case_hyp3, hyp3, sufficient8;
            qed by REWRITE_TAC [COMPACT_IN_FIP; CLOSED_IN_COCOUNTABLE_TOPOLOGY], sufficient7;
          end;
          (FINITE (:num) <=> FINITE t) ==> ~compact_in (cocountable_topology u) s [sufficient5] by REWRITE_TAC [REWRITE_RULE [INFINITE] num_INFINITE], sufficient6;
        qed by MATCH_MP_TAC, sufficient5, fact;
      end;
      (exists u. u SUBSET s /\ (:num) =_c u)
      ==> ~compact_in (cocountable_topology u) s [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC), case_hyp, sufficient4;
      ~FINITE s ==> ~compact_in (cocountable_topology u) s [sufficient2] by REWRITE_TAC [FINITE_CARD_LT; CARD_NOT_LT; CARD_LE_EQ_SUBSET], sufficient3;
      compact_in (cocountable_topology u) s ==> FINITE s [sufficient] by GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM], case_hyp, sufficient2;
    qed by ASM_SIMP_TAC [FINITE_IMP_COMPACT_IN; TOPSPACE_COCOUNTABLE_TOPOLOGY], case_hyp, sufficient;
    s SUBSET u /\ FINITE s ==> compact_in (cocountable_topology u) s [backward] by ASM_SIMP_TAC [FINITE_IMP_COMPACT_IN; TOPSPACE_COCOUNTABLE_TOPOLOGY];
  qed by EQ_TAC, forward, backward;
  suppose ~(s SUBSET u) [case_hyp4];
  qed by ASM_MESON_TAC [COMPACT_IN_SUBSET_TOPSPACE; TOPSPACE_COCOUNTABLE_TOPOLOGY], case_hyp4;
end;
|miz}));;

let COMPACT_SPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. compact_space(cocountable_topology u) <=> FINITE u`,
  ("@binding:Multivariate/specialtopologies.ml:536:4:COMPACT_SPACE_COCOUNTABLE_TOPOLOGY:0", {miz|!(u:A->bool). (compact_space (cocountable_topology u) <=> FINITE u) by REWRITE_TAC [compact_space; COMPACT_IN_COCOUNTABLE_TOPOLOGY; TOPSPACE_COCOUNTABLE_TOPOLOGY; SUBSET_REFL];
|miz}));;

let HAUSDORFF_SPACE_SUBTOPOLOGY_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u s:A->bool.
        hausdorff_space (subtopology (cocountable_topology u) s) <=>
        COUNTABLE(u INTER s)`,
  ("@binding:Multivariate/specialtopologies.ml:541:4:HAUSDORFF_SPACE_SUBTOPOLOGY_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u s be A->bool;
  forall s.
      s SUBSET u
      ==> (hausdorff_space (subtopology (cocountable_topology u) s) <=>
           COUNTABLE s) [sufficient4]
  proof
    let s be A->bool;
    assume s SUBSET u [hyp];
    now [forward]
      assume hausdorff_space (subtopology (cocountable_topology u) s) [hyp2];
      thus COUNTABLE s
      proof
        cases;
        suppose exists a. s SUBSET {a} [case_hyp];
        qed by ASM_MESON_TAC [COUNTABLE_SUBSET; COUNTABLE_SING], hyp, hyp2, case_hyp;
        suppose ~(exists a. s SUBSET {a}) [case_hyp2];
          exists a b. a IN s /\ b IN s /\ ~(a = b) [fact] by MATCH_MP
            (SET_RULE
               `~(?a. s SUBSET {a}) ==> ?a b. a IN s /\ b IN s /\ ~(a = b)`), case_hyp2;
          forall a b. a IN s /\ b IN s /\ ~(a = b) ==> COUNTABLE s [sufficient6]
          proof
            let a b be A;
            assume a IN s /\ b IN s /\ ~(a = b) [hyp3];
            forall t.
                t = {} \/ t SUBSET u /\ COUNTABLE (u DIFF t)
                ==> (forall t'.
                         t' = {} \/ t' SUBSET u /\ COUNTABLE (u DIFF t')
                         ==> a IN s /\ a IN t
                         ==> b IN s /\ b IN t'
                         ==> DISJOINT (s INTER t) (s INTER t')
                         ==> COUNTABLE s) [sufficient11]
            proof
              let t be A->bool;
              now [first]
                assume t = {} [hyp4];
                thus forall t'.
                    t' = {} \/ t' SUBSET u /\ COUNTABLE (u DIFF t')
                    ==> a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> COUNTABLE s by ASM SET_TAC [], hyp, hyp3, hyp4;
              end;
              now [second]
                assume t SUBSET u [hyp5];
                assume COUNTABLE (u DIFF t) [hyp6];
                thus forall t'.
                    t' = {} \/ t' SUBSET u /\ COUNTABLE (u DIFF t')
                    ==> a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> COUNTABLE s
                proof
                  let t' be A->bool;
                  now [first2]
                    assume t' = {} [hyp7];
                    thus a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> COUNTABLE s by ASM SET_TAC [], hyp, hyp3, hyp5, hyp6, hyp7;
                  end;
                  now [second2]
                    assume t' SUBSET u [hyp8];
                    assume COUNTABLE (u DIFF t') [hyp9];
                    thus a IN s /\ a IN t
                    ==> b IN s /\ b IN t'
                    ==> DISJOINT (s INTER t) (s INTER t')
                    ==> COUNTABLE s
                    proof
                      now [sufficient12]
                        assume a IN t [hyp10];
                        assume b IN t' [hyp11];
                        assume DISJOINT (s INTER t) (s INTER t') [hyp12];
                        thus COUNTABLE s
                        proof
                          exists t. COUNTABLE t /\ s SUBSET t [sufficient13]
                          proof
                            take u DIFF t UNION u DIFF t';
                          qed by (ASM_REWRITE_TAC [COUNTABLE_UNION] THEN ASM SET_TAC []), hyp, hyp3, hyp5, hyp6, hyp8, hyp9, hyp10, hyp11, hyp12;
                        qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient13;
                      end;
                    qed by REPEAT STRIP_TAC, hyp, hyp3, hyp5, hyp6, hyp8, hyp9, sufficient12;
                  end;
                qed by STRIP_TAC, hyp, hyp3, hyp5, hyp6, first2, second2;
              end;
            qed by STRIP_TAC, hyp, hyp3, first, second;
            forall t.
                open_in (cocountable_topology u) t
                ==> (forall t'.
                         open_in (cocountable_topology u) t'
                         ==> a IN s INTER t
                         ==> b IN s INTER t'
                         ==> DISJOINT (s INTER t) (s INTER t')
                         ==> COUNTABLE s) [sufficient10] by REWRITE_TAC [IN_INTER; OPEN_IN_COCOUNTABLE_TOPOLOGY], sufficient11;
            forall u'.
                open_in (subtopology (cocountable_topology u) s) u'
                ==> (forall v.
                         open_in (subtopology (cocountable_topology u) s) v
                         ==> a IN u'
                         ==> b IN v
                         ==> DISJOINT u' v
                         ==> COUNTABLE s) [sufficient9] by REWRITE_TAC [OPEN_IN_SUBTOPOLOGY_ALT; FORALL_IN_GSPEC], sufficient10;
            (exists u' v.
                 open_in (subtopology (cocountable_topology u) s) u' /\
                 open_in (subtopology (cocountable_topology u) s) v /\
                 a IN u' /\
                 b IN v /\
                 DISJOINT u' v)
            ==> COUNTABLE s [sufficient8] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; RIGHT_FORALL_IMP_THM; IMP_CONJ], sufficient9;
            (a IN topspace (subtopology (cocountable_topology u) s) /\
             b IN topspace (subtopology (cocountable_topology u) s) /\
             ~(a = b)
             ==> (exists u' v.
                      open_in (subtopology (cocountable_topology u) s) u' /\
                      open_in (subtopology (cocountable_topology u) s) v /\
                      a IN u' /\
                      b IN v /\
                      DISJOINT u' v))
            ==> COUNTABLE s [sufficient7] by ASM_SIMP_TAC [TOPSPACE_SUBTOPOLOGY_SUBSET; TOPSPACE_COCOUNTABLE_TOPOLOGY], hyp, hyp3, sufficient8;
          qed by FIRST_X_ASSUM
            ((o) ((o) MP_TAC (SPECL [`a:A`; `b:A`]))
               (GEN_REWRITE_RULE I [hausdorff_space])), hyp, hyp2, hyp3, sufficient7;
          (exists a b. a IN s /\ b IN s /\ ~(a = b)) ==> COUNTABLE s [sufficient5] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient6;
        qed by MATCH_MP_TAC, sufficient5, fact;
      end;
    end;
    now [backward]
      assume COUNTABLE s [hyp13];
      thus hausdorff_space (subtopology (cocountable_topology u) s)
      proof
        forall x y.
            x IN s /\ y IN s /\ ~(x = y)
            ==> (exists u' v.
                     open_in (subtopology (cocountable_topology u) s) u' /\
                     open_in (subtopology (cocountable_topology u) s) v /\
                     x IN u' /\
                     y IN v /\
                     DISJOINT u' v) [sufficient14]
        proof
          let x y be A;
          assume x IN s /\ y IN s /\ ~(x = y) [hyp14];
          exists t t'.
              (t = {} \/ t SUBSET u /\ COUNTABLE (u DIFF t)) /\
              (t' = {} \/ t' SUBSET u /\ COUNTABLE (u DIFF t')) /\
              x IN s INTER t /\
              y IN s INTER t' /\
              DISJOINT (s INTER t) (s INTER t') [sufficient17]
          proof
            take x INSERT (u DIFF s);
            take y INSERT (u DIFF s);
            x INSERT (u DIFF s) SUBSET u [branch] by ASM SET_TAC [], hyp, hyp13, hyp14;
            COUNTABLE (u DIFF x INSERT (u DIFF s)) [branch2]
            proof
              COUNTABLE s /\ u DIFF x INSERT (u DIFF s) SUBSET s [sufficient19] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp13, hyp14;
            qed by TRY
              (then_ (MATCH_MP_TAC COUNTABLE_SUBSET)
                 (EXISTS_TAC `s:A->bool`)), hyp, hyp13, hyp14, sufficient19;
            y INSERT (u DIFF s) SUBSET u [branch3] by ASM SET_TAC [], hyp, hyp13, hyp14;
            COUNTABLE (u DIFF y INSERT (u DIFF s)) [branch4]
            proof
              COUNTABLE s /\ u DIFF y INSERT (u DIFF s) SUBSET s [sufficient20] by (ASM_REWRITE_TAC [] THEN ASM SET_TAC []), hyp, hyp13, hyp14;
            qed by TRY
              (then_ (MATCH_MP_TAC COUNTABLE_SUBSET)
                 (EXISTS_TAC `s:A->bool`)), hyp, hyp13, hyp14, sufficient20;
            x IN s INTER x INSERT (u DIFF s) [branch5] by ASM SET_TAC [], hyp, hyp13, hyp14;
            y IN s INTER y INSERT (u DIFF s) [branch6] by ASM SET_TAC [], hyp, hyp13, hyp14;
            DISJOINT (s INTER x INSERT (u DIFF s)) (s INTER y INSERT (u DIFF s)) [branch7] by ASM SET_TAC [], hyp, hyp13, hyp14;
            (x INSERT (u DIFF s) SUBSET u /\
             COUNTABLE (u DIFF x INSERT (u DIFF s))) /\
            (y INSERT (u DIFF s) SUBSET u /\
             COUNTABLE (u DIFF y INSERT (u DIFF s))) /\
            x IN s INTER x INSERT (u DIFF s) /\
            y IN s INTER y INSERT (u DIFF s) /\
            DISJOINT (s INTER x INSERT (u DIFF s)) (s INTER y INSERT (u DIFF s)) [sufficient18] by REPEAT CONJ_TAC, hyp, hyp13, hyp14, branch, branch2, branch3, branch4, branch5, branch6, branch7;
          qed by REWRITE_TAC [NOT_INSERT_EMPTY], sufficient18;
          exists t.
              (t = {} \/ t SUBSET u /\ COUNTABLE (u DIFF t)) /\
              (exists t'.
                   (t' = {} \/ t' SUBSET u /\ COUNTABLE (u DIFF t')) /\
                   x IN s INTER t /\
                   y IN s INTER t' /\
                   DISJOINT (s INTER t) (s INTER t')) [sufficient16] by REWRITE_TAC [RIGHT_AND_EXISTS_THM], sufficient17;
          exists u'.
              u' IN {s INTER t | open_in (cocountable_topology u) t} /\
              (exists v.
                   v IN {s INTER t | open_in (cocountable_topology u) t} /\
                   x IN u' /\
                   y IN v /\
                   DISJOINT u' v) [sufficient15] by REWRITE_TAC [EXISTS_IN_GSPEC; OPEN_IN_COCOUNTABLE_TOPOLOGY], sufficient16;
        qed by REWRITE_TAC [RIGHT_EXISTS_AND_THM; OPEN_IN_SUBTOPOLOGY_ALT], sufficient15;
      qed by ASM_SIMP_TAC
        [hausdorff_space;
        TOPSPACE_SUBTOPOLOGY_SUBSET;
        TOPSPACE_COCOUNTABLE_TOPOLOGY], hyp, hyp13, sufficient14;
    end;
  qed by EQ_TAC, forward, backward;
  u INTER s SUBSET u
  ==> (hausdorff_space (subtopology (cocountable_topology u) (u INTER s)) <=>
       COUNTABLE (u INTER s)) [sufficient3] by SPEC_TAC (`u INTER (s:A->bool)`, `s:A->bool`), sufficient4;
  hausdorff_space (subtopology (cocountable_topology u) (u INTER s)) <=>
  COUNTABLE (u INTER s) [sufficient2] by MP_TAC (SET_RULE `u INTER (s:A->bool) SUBSET u`), sufficient3;
  hausdorff_space
  (subtopology (cocountable_topology u)
  (topspace (cocountable_topology u) INTER s)) <=>
  COUNTABLE (u INTER s) [sufficient] by REWRITE_TAC [TOPSPACE_COCOUNTABLE_TOPOLOGY], sufficient2;
qed by ONCE_REWRITE_TAC [SUBTOPOLOGY_RESTRICT], sufficient;
|miz}));;

let HAUSDORFF_SPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove_block
 (`!u:A->bool. hausdorff_space(cocountable_topology u) <=> COUNTABLE u`,
  ("@binding:Multivariate/specialtopologies.ml:581:4:HAUSDORFF_SPACE_COCOUNTABLE_TOPOLOGY:0", {miz|proof
  let u be A->bool;
  hausdorff_space
  (subtopology (cocountable_topology u)
  (topspace (cocountable_topology u))) <=>
  COUNTABLE u [sufficient] by REWRITE_TAC [HAUSDORFF_SPACE_SUBTOPOLOGY_COCOUNTABLE_TOPOLOGY; TOPSPACE_COCOUNTABLE_TOPOLOGY; INTER_IDEMPOT];
qed by ONCE_REWRITE_TAC [GSYM SUBTOPOLOGY_TOPSPACE], sufficient;
|miz}));;

let KC_SPACE_COCOUNTABLE_TOPOLOGY = Miz3_inline.prove
 (`!u:A->bool. kc_space(cocountable_topology u)`,
  ("@binding:Multivariate/specialtopologies.ml:587:4:KC_SPACE_COCOUNTABLE_TOPOLOGY:0", {miz|!(u:A->bool). (kc_space (cocountable_topology u)) by (REWRITE_TAC
  [kc_space; CLOSED_IN_COCOUNTABLE_TOPOLOGY; COMPACT_IN_COCOUNTABLE_TOPOLOGY] THEN SIMP_TAC [FINITE_IMP_COUNTABLE]);
|miz}));;

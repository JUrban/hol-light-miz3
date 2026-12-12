(* ========================================================================= *)
(* Independence of events and random variables; Borel-Cantelli lemmas.       *)
(*                                                                           *)
(* Follows Williams "Probability with Martingales" Chapter 4.                *)
(* ========================================================================= *)

needs "Probability/random_variables.ml";;

let indep_events = new_definition
  `indep_events (p:(A)prob_space) a b <=>
   a IN prob_events p /\ b IN prob_events p /\
   prob p (a INTER b) = prob p a * prob p b`;;

let INDEP_EVENTS_SYM = Miz3_inline.prove
  (`!p:A prob_space a b. indep_events p a b <=> indep_events p b a`,
   ("@binding:Probability/independence.ml:14:4:INDEP_EVENTS_SYM:0", {miz|!(p:(A)prob_space) a b. (indep_events p a b <=> indep_events p b a)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  a IN prob_events p /\
  b IN prob_events p /\
  prob p (a INTER b) = prob p a * prob p b <=>
  b IN prob_events p /\
  a IN prob_events p /\
  prob p (a INTER b) = prob p b * prob p a [sufficient] by (REWRITE_TAC [REAL_MUL_SYM] THEN MESON_TAC []);
qed by REWRITE_TAC [indep_events; INTER_COMM], sufficient;
|miz}));;

let INDEP_EVENTS_EMPTY = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p ==> indep_events p a {}`,
   ("@binding:Probability/independence.ml:19:4:INDEP_EVENTS_EMPTY:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> indep_events p a {})
proof
  let p be (A)prob_space;
  let a be A->bool;
  assume a IN prob_events p [hyp];
  a IN prob_events p /\
  {} IN prob_events p /\
  prob p (a INTER {}) = prob p a * prob p {} [sufficient] by (ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS; INTER_EMPTY; PROB_EMPTY] THEN REAL_ARITH_TAC), hyp;
qed by REWRITE_TAC [indep_events], sufficient;
|miz}));;

let INDEP_EVENTS_SPACE = Miz3_inline.prove
  (`!p:A prob_space a. a IN prob_events p ==> indep_events p a (prob_carrier p)`,
   ("@binding:Probability/independence.ml:25:4:INDEP_EVENTS_SPACE:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p ==> indep_events p a (prob_carrier p))
proof
  let p be (A)prob_space;
  let a be A->bool;
  assume a IN prob_events p [hyp];
  (a IN prob_events p ==> a SUBSET prob_carrier p)
  ==> a INTER prob_carrier p = a [sufficient4] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
  a INTER prob_carrier p = a [sufficient3] by MP_TAC
    (ISPECL [`p:A prob_space`; `a:A->bool`]
       PROB_EVENT_SUBSET), hyp, sufficient4;
  prob p (a INTER prob_carrier p) = prob p a [sufficient2] by AP_TERM_TAC, sufficient3;
  a IN prob_events p /\
  prob_carrier p IN prob_events p /\
  prob p (a INTER prob_carrier p) = prob p a * prob p (prob_carrier p) [sufficient] by ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS; PROB_SPACE; REAL_MUL_RID], hyp, sufficient2;
qed by REWRITE_TAC [indep_events], sufficient;
|miz}));;

let INDEP_EVENTS_COMPL = Miz3_inline.prove
  (`!p:A prob_space a b.
      indep_events p a b
      ==> indep_events p a (prob_carrier p DIFF b)`,
   ("@binding:Probability/independence.ml:33:4:INDEP_EVENTS_COMPL:0", {miz|!(p:(A)prob_space) a b. (indep_events p a b ==> indep_events p a (prob_carrier p DIFF b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume indep_events p a b [hyp];
  a IN prob_events p /\
  b IN prob_events p /\
  prob p (a INTER b) = prob p a * prob p b
  ==> indep_events p a (prob_carrier p DIFF b) [sufficient]
  proof
    assume a IN prob_events p /\
    b IN prob_events p /\
    prob p (a INTER b) = prob p a * prob p b [hyp2];
    a INTER (prob_carrier p DIFF b) = a DIFF b [first]
    proof
      (a IN prob_events p ==> a SUBSET prob_carrier p)
      ==> a INTER (prob_carrier p DIFF b) = a DIFF b [sufficient4] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp2;
    qed by MP_TAC
      (ISPECL [`p:A prob_space`; `a:A->bool`]
         PROB_EVENT_SUBSET), hyp2, sufficient4;
    prob p (a DIFF b) = prob p a * (&1 - prob p b) [second]
    proof
      prob p a - prob p a * prob p b = prob p a * (&1 - prob p b) [sufficient5] by REAL_ARITH_TAC, hyp2;
    qed by ASM_SIMP_TAC [PROB_DIFF], hyp2, sufficient5;
    prob p (a INTER (prob_carrier p DIFF b)) = prob p a * (&1 - prob p b) [sufficient3] by SUBGOAL_THEN
      `a INTER (prob_carrier p DIFF b) = a DIFF b:A->bool`
      SUBST1_TAC, hyp2, first, second;
    a IN prob_events p /\
    prob_carrier p DIFF b IN prob_events p /\
    prob p (a INTER (prob_carrier p DIFF b)) =
    prob p a * prob p (prob_carrier p DIFF b) [sufficient2] by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS; PROB_COMPL], hyp2, sufficient3;
  qed by REWRITE_TAC [indep_events], sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [indep_events])), hyp, sufficient;
|miz}));;

(* Complement of both independent events *)
let INDEP_EVENTS_COMPL_BOTH = Miz3_inline.prove
  (`!p:A prob_space a b.
      indep_events p a b
      ==> indep_events p (prob_carrier p DIFF a) (prob_carrier p DIFF b)`,
   ("@binding:Probability/independence.ml:50:4:INDEP_EVENTS_COMPL_BOTH:0", {miz|!(p:(A)prob_space) a b. (indep_events p a b
==> indep_events p (prob_carrier p DIFF a) (prob_carrier p DIFF b))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume indep_events p a b [hyp];
  indep_events p b a [sufficient3] by (ONCE_REWRITE_TAC [INDEP_EVENTS_SYM] THEN ASM_REWRITE_TAC []), hyp;
  indep_events p b (prob_carrier p DIFF a) [sufficient2] by MATCH_MP_TAC INDEP_EVENTS_COMPL, sufficient3;
  indep_events p (prob_carrier p DIFF a) b [sufficient] by ONCE_REWRITE_TAC [INDEP_EVENTS_SYM], sufficient2;
qed by MATCH_MP_TAC INDEP_EVENTS_COMPL, sufficient;
|miz}));;

(* Probability-zero events are independent of everything *)
let INDEP_EVENTS_PROB_ZERO = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
      ==> indep_events p a b`,
   ("@binding:Probability/independence.ml:62:4:INDEP_EVENTS_PROB_ZERO:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
==> indep_events p a b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ prob p a = &0 [hyp];
  prob p (a INTER b) <= &0 /\ &0 <= prob p (a INTER b) [sufficient3]
  proof
    thus prob p (a INTER b) <= &0
    proof
      (a INTER b IN prob_events p /\ a IN prob_events p /\ a INTER b SUBSET a
       ==> prob p (a INTER b) <= prob p a)
      ==> prob p (a INTER b) <= &0 [sufficient5] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; INTER_SUBSET], hyp;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `a INTER b:A->bool`;
         `a:A->bool`] PROB_MONO), hyp, sufficient5;
    thus &0 <= prob p (a INTER b)
    proof
      a INTER b IN prob_events p [sufficient4] by ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], hyp;
    qed by MATCH_MP_TAC PROB_POSITIVE, sufficient4;
  end;
  prob p (a INTER b) = &0 [sufficient2] by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient3;
  a IN prob_events p /\
  b IN prob_events p /\
  prob p (a INTER b) = prob p a * prob p b [sufficient] by ASM_REWRITE_TAC [REAL_MUL_LZERO], hyp, sufficient2;
qed by REWRITE_TAC [indep_events], sufficient;
|miz}));;

(* Probability-one events are independent of everything *)
let INDEP_EVENTS_PROB_ONE = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
      ==> indep_events p a b`,
   ("@binding:Probability/independence.ml:76:4:INDEP_EVENTS_PROB_ONE:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
==> indep_events p a b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ prob p a = &1 [hyp];
  prob p (b DIFF a) = &0 [fact]
  proof
    prob p (b DIFF a) <= &0 /\ &0 <= prob p (b DIFF a) [sufficient4]
    proof
      thus prob p (b DIFF a) <= &0
      proof
        b DIFF a SUBSET prob_carrier p DIFF a [first3]
        proof
          (b IN prob_events p ==> b SUBSET prob_carrier p)
          ==> b DIFF a SUBSET prob_carrier p DIFF a [sufficient8] by (ASM_REWRITE_TAC [] THEN SET_TAC []), hyp;
        qed by MP_TAC
          (ISPECL [`p:A prob_space`; `b:A->bool`]
             PROB_EVENT_SUBSET), hyp, sufficient8;
        prob p (b DIFF a) <= &1 - &1 ==> prob p (b DIFF a) <= &0 [second3] by REAL_ARITH_TAC, hyp;
        (b DIFF a SUBSET prob_carrier p DIFF a
         ==> prob p (b DIFF a) <= &1 - &1)
        ==> prob p (b DIFF a) <= &0 [sufficient7] by ANTS_TAC, hyp, first3, second3;
        (b DIFF a IN prob_events p /\
         prob_carrier p DIFF a IN prob_events p /\
         b DIFF a SUBSET prob_carrier p DIFF a
         ==> prob p (b DIFF a) <= prob p (prob_carrier p DIFF a))
        ==> prob p (b DIFF a) <= &0 [sufficient6] by ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS; PROB_COMPL_IN_EVENTS; PROB_COMPL], hyp, sufficient7;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `b DIFF a:A->bool`;
           `prob_carrier p DIFF a:A->bool`] PROB_MONO), hyp, sufficient6;
      thus &0 <= prob p (b DIFF a)
      proof
        b DIFF a IN prob_events p [sufficient5] by ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS], hyp;
      qed by MATCH_MP_TAC PROB_POSITIVE, sufficient5;
    end;
  qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient4;
  prob p b = prob p (a INTER b) + prob p (b DIFF a) [first]
  proof
    b = a INTER b UNION b DIFF a [first2] by SET_TAC [], hyp, fact;
    prob p (a INTER b UNION b DIFF a) =
    prob p (a INTER b) + prob p (b DIFF a) [second]
    proof
      a INTER b IN prob_events p /\
      b DIFF a IN prob_events p /\
      DISJOINT (a INTER b) (b DIFF a) [sufficient3] by (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS; PROB_DIFF_IN_EVENTS] THEN SET_TAC []), hyp, fact;
    qed by MATCH_MP_TAC PROB_ADDITIVE, sufficient3;
  qed by SUBGOAL_THEN `b = (a INTER b) UNION (b DIFF a):A->bool`
    (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [th]), hyp, fact, first2, second;
  prob p b = prob p (a INTER b) + prob p (b DIFF a)
  ==> prob p (a INTER b) = prob p b [second2] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp, fact;
  prob p (a INTER b) = prob p b [sufficient2] by SUBGOAL_THEN
    `prob p (b:A->bool) =
       prob p (a INTER b) + prob p (b DIFF a)`
    MP_TAC, hyp, fact, first, second2;
  a IN prob_events p /\
  b IN prob_events p /\
  prob p (a INTER b) = prob p a * prob p b [sufficient] by ASM_REWRITE_TAC [REAL_MUL_LID], hyp, sufficient2;
qed by REWRITE_TAC [indep_events], sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Borel-Cantelli Lemma (first part) - limsup definition                     *)
(* ------------------------------------------------------------------------- *)

let limsup_events = new_definition
  `limsup_events (A:num->A->bool) =
   INTERS {UNIONS {A n | n >= m} | m IN (:num)}`;;

let LIMSUP_EVENTS_ALT = Miz3_inline.prove
  (`!A:num->A->bool. limsup_events A =
     {x | !m. ?n. n >= m /\ x IN A n}`,
   ("@binding:Probability/independence.ml:113:4:LIMSUP_EVENTS_ALT:0", {miz|!(A:num->A->bool). (limsup_events A = {x | forall m. exists n. n >= m /\ x IN A n})
proof
  let A be num->A->bool;
  forall x.
      (forall t. (exists m. t = UNIONS {A n | n >= m}) ==> x IN t) <=>
      (forall m. exists n. n >= m /\ x IN A n) [sufficient2]
  proof
    let x be A;
    now [forward]
      assume forall t. (exists m. t = UNIONS {A n | n >= m}) ==> x IN t [hyp];
      thus forall m. exists n. n >= m /\ x IN A n
      proof
        let m be num;
        (exists m'. UNIONS {A n | n >= m} = UNIONS {A n | n >= m'})
        ==> x IN UNIONS {A n | n >= m} [fact] by SPEC `UNIONS {(A:num->A->bool) n | n >= m}`, hyp;
        exists m'. UNIONS {A n | n >= m} = UNIONS {A n | n >= m'} [first] by MESON_TAC [];
        x IN UNIONS {A n | n >= m} ==> (exists n. n >= m /\ x IN A n) [second] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []);
        ((exists m'. UNIONS {A n | n >= m} = UNIONS {A n | n >= m'})
         ==> x IN UNIONS {A n | n >= m})
        ==> (exists n. n >= m /\ x IN A n) [sufficient3] by ANTS_TAC, first, second;
      qed by MATCH_MP_TAC, sufficient3, fact;
    end;
    now [backward]
      assume forall m. exists n. n >= m /\ x IN A n [hyp2];
      thus forall t. (exists m. t = UNIONS {A n | n >= m}) ==> x IN t
      proof
        let t be A->bool;
        assume exists m. t = UNIONS {A n | n >= m} [given];
        consider m such that t = UNIONS {A n | n >= m} [given_fact] by MESON_TAC, given;
        exists n. n >= m /\ x IN A n [fact2] by SPEC `m:num`, hyp2;
        (exists n. n >= m /\ x IN A n) ==> x IN UNIONS {A n | n >= m} [sufficient5] by (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM] THEN MESON_TAC []), given_fact;
        x IN UNIONS {A n | n >= m} [sufficient4] by MATCH_MP_TAC, sufficient5, fact2;
      qed by ASM_REWRITE_TAC [], hyp2, given_fact, sufficient4;
    end;
  qed by EQ_TAC, forward, backward;
  forall x.
      (forall t. t IN {UNIONS {A n | n >= m} | m IN (:num)} ==> x IN t) <=>
      x IN {x | forall m. exists n. n >= m /\ x IN A n} [sufficient] by REWRITE_TAC [IN_ELIM_THM; IN_UNIV; IN_UNIONS], sufficient2;
qed by REWRITE_TAC [limsup_events; EXTENSION; IN_INTERS], sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* More conditional probability results                                      *)
(* ------------------------------------------------------------------------- *)

let COND_PROB_SELF = Miz3_inline.prove
  (`!p:A prob_space a.
      a IN prob_events p /\ &0 < prob p a
      ==> cond_prob p a a = &1`,
   ("@binding:Probability/independence.ml:134:4:COND_PROB_SELF:0", {miz|!(p:(A)prob_space) a. (a IN prob_events p /\ &0 < prob p a ==> cond_prob p a a = &1)
proof
  let p be (A)prob_space;
  let a be A->bool;
  assume a IN prob_events p /\ &0 < prob p a [hyp];
  a INTER a = a [first] by SET_TAC [], hyp;
  prob p a / prob p a = &1 [second]
  proof
    ~(prob p a = &0) [sufficient2] by ASM_SIMP_TAC [REAL_LT_IMP_NZ], hyp;
  qed by MATCH_MP_TAC REAL_DIV_REFL, sufficient2;
  prob p (a INTER a) / prob p a = &1 [sufficient] by SUBGOAL_THEN `(a:A->bool) INTER a = a` SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [cond_prob], sufficient;
|miz}));;

let COND_PROB_INTER = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ ~(prob p b = &0)
      ==> prob p (a INTER b) = cond_prob p a b * prob p b`,
   ("@binding:Probability/independence.ml:144:4:COND_PROB_INTER:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ ~(prob p b = &0)
==> prob p (a INTER b) = cond_prob p a b * prob p b)
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ ~(prob p b = &0) [hyp];
  prob p (a INTER b) / prob p b * prob p b = prob p (a INTER b) [sufficient2] by MATCH_MP_TAC REAL_DIV_RMUL, hyp;
  prob p (a INTER b) = prob p (a INTER b) / prob p b * prob p b [sufficient] by ONCE_REWRITE_TAC [EQ_SYM_EQ], sufficient2;
qed by REWRITE_TAC [cond_prob], sufficient;
|miz}));;

let INDEP_EVENTS_COND_PROB = Miz3_inline.prove
  (`!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b
      ==> (indep_events p a b <=> cond_prob p a b = prob p a)`,
   ("@binding:Probability/independence.ml:152:4:INDEP_EVENTS_COND_PROB:0", {miz|!(p:(A)prob_space) a b. (a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b
==> (indep_events p a b <=> cond_prob p a b = prob p a))
proof
  let p be (A)prob_space;
  let a b be A->bool;
  assume a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b [hyp];
  ~(prob p b = &0) [fact] by ASM_SIMP_TAC [REAL_LT_IMP_NZ], hyp;
  now [forward]
    assume prob p (a INTER b) = prob p a * prob p b [hyp2];
    thus prob p (a INTER b) / prob p b = prob p a by (ASM_REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_RINV; REAL_MUL_RID]), hyp, fact, hyp2;
  end;
  now [backward]
    assume prob p (a INTER b) / prob p b = prob p a [hyp3];
    thus prob p (a INTER b) = prob p a * prob p b
    proof
      prob p (a INTER b) / prob p b * prob p b = prob p a * prob p b [first]
      proof
        (*) (prob p (a INTER b) / prob p b) = (*) (prob p a) [sufficient3] by (AP_TERM_TAC THEN ASM_REWRITE_TAC []), hyp, fact, hyp3;
      qed by AP_THM_TAC, hyp, fact, hyp3, sufficient3;
      prob p (a INTER b) / prob p b * prob p b = prob p a * prob p b
      ==> prob p (a INTER b) = prob p a * prob p b [second] by fact from ASM_SIMP_TAC [REAL_DIV_RMUL];
    qed by SUBGOAL_THEN
      `prob p ((a:A->bool) INTER b) / prob p b * prob p b =
           prob p a * prob p b`
      MP_TAC, hyp, fact, hyp3, first, second;
  end;
  prob p (a INTER b) = prob p a * prob p b <=>
  prob p (a INTER b) / prob p b = prob p a [sufficient2] by EQ_TAC, forward, backward;
  a IN prob_events p /\
  b IN prob_events p /\
  prob p (a INTER b) = prob p a * prob p b <=>
  prob p (a INTER b) / prob p b = prob p a [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [indep_events; cond_prob], sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Borel-Cantelli infrastructure                                             *)
(* ------------------------------------------------------------------------- *)

let LIMSUP_EVENTS_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n. A n IN prob_events p)
      ==> limsup_events A IN prob_events p`,
   ("@binding:Probability/independence.ml:177:4:LIMSUP_EVENTS_IN_EVENTS:0", {miz|!(p:(A)prob_space) A. ((forall n. A n IN prob_events p) ==> limsup_events A IN prob_events p)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  assume forall n. A n IN prob_events p [hyp];
  {UNIONS {A n | n >= m} | m IN (:num)} SUBSET prob_events p [branch]
  proof
    now [sufficient4]
      let m be num;
      let x be A->bool;
      assume x = UNIONS {A n | n >= m} [hyp2];
      thus x IN prob_events p
      proof
        {A n | n >= m} SUBSET prob_events p /\ COUNTABLE {A n | n >= m} [sufficient6]
        proof
          thus {A n | n >= m} SUBSET prob_events p by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp, hyp2;
          thus COUNTABLE {A n | n >= m}
          proof
            exists t. COUNTABLE t /\ {A n | n >= m} SUBSET t [sufficient7]
            proof
              take IMAGE A (:num);
              thus COUNTABLE (IMAGE A (:num))
              proof
                COUNTABLE (:num) [sufficient8] by REWRITE_TAC [NUM_COUNTABLE];
              qed by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient8;
              thus {A n | n >= m} SUBSET IMAGE A (:num) by (REWRITE_TAC [SUBSET; IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC []), hyp, hyp2;
            end;
          qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient7;
        end;
        UNIONS {A n | n >= m} IN prob_events p [sufficient5] by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
    end;
    forall x. (exists m. x = UNIONS {A n | n >= m}) ==> x IN prob_events p [sufficient3] by REPEAT STRIP_TAC, hyp, sufficient4;
  qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIV], sufficient3;
  COUNTABLE {UNIONS {A n | n >= m} | m IN (:num)} [branch2]
  proof
    COUNTABLE (:num) [sufficient10] by REWRITE_TAC [NUM_COUNTABLE];
    COUNTABLE (IMAGE (\m. UNIONS {A n | n >= m}) (:num)) [sufficient9] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient10;
  qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient9;
  ~({UNIONS {A n | n >= m} | m IN (:num)} = {}) [branch3]
  proof
    exists x m. x = UNIONS {A n | n >= m} [sufficient11] by (MAP_EVERY EXISTS_TAC
      [`UNIONS {(A:num->A->bool) n | n >= 0}`; `0`] THEN REWRITE_TAC []), hyp;
  qed by REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_UNIV], sufficient11;
  {UNIONS {A n | n >= m} | m IN (:num)} SUBSET prob_events p /\
  COUNTABLE {UNIONS {A n | n >= m} | m IN (:num)} /\
  ~({UNIONS {A n | n >= m} | m IN (:num)} = {}) [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
  INTERS {UNIONS {A n | n >= m} | m IN (:num)} IN prob_events p [sufficient] by MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS, sufficient2;
qed by REWRITE_TAC [limsup_events], sufficient;
|miz}));;

let LIMSUP_SUBSET_TAIL = Miz3_inline.prove
  (`!A:num->A->bool m.
      limsup_events A SUBSET UNIONS {A n | n >= m}`,
   ("@binding:Probability/independence.ml:202:4:LIMSUP_SUBSET_TAIL:0", {miz|!(A:num->A->bool) m. (limsup_events A SUBSET UNIONS {A n | n >= m})
proof
  let A be num->A->bool;
  let m be num;
  forall x.
      (forall t. (exists m. t = UNIONS {A n | n >= m}) ==> x IN t)
      ==> x IN UNIONS {A n | n >= m} [sufficient2]
  proof
    let x be A;
    assume forall t. (exists m. t = UNIONS {A n | n >= m}) ==> x IN t [hyp];
    exists m'. UNIONS {A n | n >= m} = UNIONS {A n | n >= m'} [sufficient3]
    proof
      take m;
    qed by REWRITE_TAC [];
  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, sufficient3;
  INTERS {UNIONS {A n | n >= m} | m IN (:num)} SUBSET
  UNIONS {A n | n >= m} [sufficient] by REWRITE_TAC [SUBSET; IN_INTERS; IN_ELIM_THM; IN_UNIV], sufficient2;
qed by REWRITE_TAC [limsup_events], sufficient;
|miz}));;

let TAIL_UNION_DECREASING = Miz3_inline.prove
  (`!A:num->A->bool m.
      UNIONS {A n | n >= SUC m} SUBSET UNIONS {A n | n >= m}`,
   ("@binding:Probability/independence.ml:211:4:TAIL_UNION_DECREASING:0", {miz|!(A:num->A->bool) m. (UNIONS {A n | n >= SUC m} SUBSET UNIONS {A n | n >= m})
proof
  let A be num->A->bool;
  let m be num;
  now [sufficient3]
    let S be A->bool;
    thus (exists n. n >= SUC m /\ S = A n) ==> (exists n. n >= m /\ S = A n)
    proof
      now [sufficient4]
        let n be num;
        assume n >= SUC m [hyp];
        assume S = A n [hyp2];
        thus exists n. n >= m /\ S = A n
        proof
          n >= m /\ S = A n [sufficient5] by (ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC), hyp, hyp2;
        qed by EXISTS_TAC `n:num`, hyp, hyp2, sufficient5;
      end;
    qed by STRIP_TAC, sufficient4;
  end;
  forall x.
      (exists n. n >= SUC m /\ x = A n) ==> (exists n. n >= m /\ x = A n) [sufficient2] by X_GEN_TAC `S:A->bool`, sufficient3;
  {A n | n >= SUC m} SUBSET {A n | n >= m} [sufficient] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient2;
qed by MATCH_MP_TAC SUBSET_UNIONS, sufficient;
|miz}));;

let COUNTABLE_GSPEC_NUM = Miz3_inline.prove
  (`!(f:num->B) (P:num->bool). COUNTABLE {f n | P n}`,
   ("@binding:Probability/independence.ml:219:4:COUNTABLE_GSPEC_NUM:0", {miz|!(f:num->B) P. (COUNTABLE {f n | P n})
proof
  let f be num->B;
  let P be num->bool;
  COUNTABLE {n | P n} [sufficient2] by REWRITE_TAC [COUNTABLE_SUBSET_NUM];
  COUNTABLE (IMAGE f {n | P n}) [sufficient] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient2;
qed by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient;
|miz}));;

let TAIL_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) m.
      (!n. B n IN prob_events p)
      ==> UNIONS {B n | n >= m} IN prob_events p`,
   ("@binding:Probability/independence.ml:226:4:TAIL_UNION_IN_EVENTS:0", {miz|!p (B:num->A->bool) m. ((forall n. B n IN prob_events p)
==> UNIONS {B n | n >= m} IN prob_events p)
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  let m be num;
  assume forall n. B n IN prob_events p [hyp];
  {B n | n >= m} SUBSET prob_events p /\ COUNTABLE {B n | n >= m} [sufficient]
  proof
    thus {B n | n >= m} SUBSET prob_events p by (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC []), hyp;
    thus COUNTABLE {B n | n >= m}
    proof
      COUNTABLE {n | n >= m} [sufficient3] by REWRITE_TAC [COUNTABLE_SUBSET_NUM];
      COUNTABLE (IMAGE B {n | n >= m}) [sufficient2] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient3;
    qed by ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN], sufficient2;
  end;
qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient;
|miz}));;


(* --- Toward First Borel-Cantelli Lemma --- *)

(* Helper: union of finite approximations equals the full union *)
let UNIONS_IMAGE_NUMSEG_FULL = Miz3_inline.prove
  (`!(B:num->A->bool).
      UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)} =
      UNIONS {B n | n IN (:num)}`,
   ("@binding:Probability/independence.ml:243:4:UNIONS_IMAGE_NUMSEG_FULL:0", {miz|!(B:num->A->bool). (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)} =
UNIONS {B n | n IN (:num)})
proof
  let B be num->A->bool;
  forall x.
      x IN UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)} <=>
      x IN UNIONS {B n | n IN (:num)} [sufficient]
  proof
    let x be A;
  qed by (REWRITE_TAC
    [UNIONS_GSPEC; UNIONS_IMAGE; IN_ELIM_THM; IN_NUMSEG; IN_UNIV; LE_0] THEN MESON_TAC [LE_REFL]);
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

(* Renamed version of PROB_FINITE_SUBADDITIVE to avoid type variable clash *)
let PROB_FINITE_SUBADDITIVE' = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) k.
      (!i. i <= k ==> B i IN prob_events p)
      ==> prob p (UNIONS (IMAGE B (0..k))) <= sum (0..k) (\i. prob p (B i))`,
   ("@binding:Probability/independence.ml:254:4:PROB_FINITE_SUBADDITIVE':0", {miz|!(p:(A)prob_space) B k. ((forall i. i <= k ==> B i IN prob_events p)
==> prob p (UNIONS (IMAGE B (0..k))) <= sum (0..k) (\i. prob p (B i)))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  let k be num;
  assume forall i. i <= k ==> B i IN prob_events p [hyp];
  ((forall i. i <= k ==> B i IN prob_events p)
   ==> prob p (UNIONS (IMAGE B (0..k))) <= sum (0..k) (\i. prob p (B i)))
  ==> prob p (UNIONS (IMAGE B (0..k))) <= sum (0..k) (\i. prob p (B i)) [sufficient] by ASM_REWRITE_TAC [], hyp;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `B:num->A->bool`;
     `k:num`] PROB_FINITE_SUBADDITIVE), hyp, sufficient;
|miz}));;

(* Helper: finite partial unions converge to full union *)
let PROB_CONTINUITY_FROM_BELOW' = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\ (!n. B n SUBSET B (SUC n))
      ==> ((\n. prob p (B n)) --->
           prob p (UNIONS {B n | n IN (:num)})) sequentially`,
   ("@binding:Probability/independence.ml:264:4:PROB_CONTINUITY_FROM_BELOW':0", {miz|!(p:(A)prob_space) B. ((forall n. B n IN prob_events p) /\ (forall n. B n SUBSET B (SUC n))
==> ((\n. prob p (B n)) ---> prob p (UNIONS {B n | n IN (:num)}))
    sequentially)
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume (forall n. B n IN prob_events p) /\ (forall n. B n SUBSET B (SUC n)) [hyp];
qed by (MP_TAC
  (ISPECL [`p:A prob_space`; `B:num->A->bool`]
     PROB_CONTINUITY_FROM_BELOW) THEN ASM_REWRITE_TAC []), hyp;
|miz}));;

let FINITE_UNION_CONVERGENCE = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p)
      ==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
           prob p (UNIONS {B n | n IN (:num)})) sequentially`,
   ("@binding:Probability/independence.ml:274:4:FINITE_UNION_CONVERGENCE:0", {miz|!(p:(A)prob_space) B. ((forall n. B n IN prob_events p)
==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
     prob p (UNIONS {B n | n IN (:num)}))
    sequentially)
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume forall n. B n IN prob_events p [hyp];
  (forall n. UNIONS (IMAGE B (0..n)) IN prob_events p) /\
  (forall n. UNIONS (IMAGE B (0..n)) SUBSET UNIONS (IMAGE B (0..SUC n))) [first]
  proof
    thus forall n. UNIONS (IMAGE B (0..n)) IN prob_events p
    proof
      let n be num;
      ((forall i. i <= n ==> B i IN prob_events p)
       ==> UNIONS (IMAGE B (0..n)) IN prob_events p)
      ==> UNIONS (IMAGE B (0..n)) IN prob_events p [sufficient5] by ASM_REWRITE_TAC [], hyp;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `B:num->A->bool`;
         `n:num`] PROB_FINITE_INDEXED_UNION_IN_EVENTS), hyp, sufficient5;
    thus forall n. UNIONS (IMAGE B (0..n)) SUBSET UNIONS (IMAGE B (0..SUC n))
    proof
      let n be num;
      0..n SUBSET 0..SUC n [sufficient4] by (REWRITE_TAC [SUBSET_NUMSEG] THEN ARITH_TAC), hyp;
      IMAGE B (0..n) SUBSET IMAGE B (0..SUC n) [sufficient3] by MATCH_MP_TAC IMAGE_SUBSET, sufficient4;
    qed by MATCH_MP_TAC SUBSET_UNIONS, sufficient3;
  end;
  ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
   prob p (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)}))
  sequentially
  ==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
       prob p (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)}))
      sequentially [second] by SIMP_TAC [];
  ((forall n. UNIONS (IMAGE B (0..n)) IN prob_events p) /\
   (forall n. UNIONS (IMAGE B (0..n)) SUBSET UNIONS (IMAGE B (0..SUC n)))
   ==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
        prob p (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)}))
       sequentially)
  ==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
       prob p (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)}))
      sequentially [sufficient2] by ANTS_TAC, hyp, first, second;
  ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
   prob p (UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)}))
  sequentially [sufficient] by MP_TAC
    (CONV_RULE (DEPTH_CONV BETA_CONV)
       (ISPECL
          [`p:A prob_space`;
          `\n:num. UNIONS (IMAGE (B:num->A->bool) (0..n))`]
          PROB_CONTINUITY_FROM_BELOW')), hyp, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM UNIONS_IMAGE_NUMSEG_FULL], sufficient;
|miz}));;

(* Helper: each finite partial union prob bounded by infsum *)
let FINITE_UNION_BOUNDED_BY_INFSUM = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) n.
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS (IMAGE B (0..n))) <=
          real_infsum (from 0) (\i. prob p (B i))`,
   ("@binding:Probability/independence.ml:297:4:FINITE_UNION_BOUNDED_BY_INFSUM:0", {miz|!p B n. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool)
        (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))))
 (((real_le :real->real->bool)
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((UNIONS :((A->bool)->bool)->A->bool)
     (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
       (B :num->A->bool))
      ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
       (n :num))))))
  (((real_infsum :(num->bool)->(num->real)->real)
    ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
   (\(i :num).
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((B :num->A->bool) (i :num))))))))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  let n be num;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [hyp];
  (((?) :(real->bool)->bool)
   (\(y :real).
    ((((/\) :bool->bool->bool)
      (((real_le :real->real->bool)
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
            (B :num->A->bool))
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (n :num)))))) (y :real)))
     (((real_le :real->real->bool) (y :real))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))))) [sufficient]
  proof
    take sum (0..n) (\i. prob p (B i));
    thus prob p (UNIONS (IMAGE B (0..n))) <= sum (0..n) (\i. prob p (B i))
    proof
      forall i. i <= n ==> B i IN prob_events p [first2] by ASM_MESON_TAC [], hyp;
      prob p (UNIONS (IMAGE B (0..n))) <= sum (0..n) (\i. prob p (B i))
      ==> prob p (UNIONS (IMAGE B (0..n))) <= sum (0..n) (\i. prob p (B i)) [second2] by SIMP_TAC [];
      ((forall i. i <= n ==> B i IN prob_events p)
       ==> prob p (UNIONS (IMAGE B (0..n))) <= sum (0..n) (\i. prob p (B i)))
      ==> prob p (UNIONS (IMAGE B (0..n))) <= sum (0..n) (\i. prob p (B i)) [sufficient5] by ANTS_TAC, hyp, first2, second2;
    qed by MP_TAC
      (ISPECL
         [parse_term "p:A prob_space";
         parse_term "B:num->A->bool";
         parse_term "n:num"] PROB_FINITE_SUBADDITIVE'), hyp, sufficient5;
    thus (((real_le :real->real->bool)
      (((sum :(num->bool)->(num->real)->real)
        ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         (n :num)))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))
     (((real_infsum :(num->bool)->(num->real)->real)
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
      (\(i :num).
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((B :num->A->bool) (i :num))))))
    proof
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
           (((real_le :real->real->bool)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))))
       (((real_summable :(num->bool)->(num->real)->bool)
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) (i :num)))))) [first]
      proof
        thus (((!) :(num->bool)->bool)
         (\(i :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
           (((real_le :real->real->bool)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num)))))))
        proof
          forall i. &0 <= prob p (B i) [sufficient3]
          proof
            let i be num;
            B i IN prob_events p [sufficient4] by ASM_REWRITE_TAC [], hyp;
          qed by MATCH_MP_TAC PROB_POSITIVE, sufficient4;
        qed by REWRITE_TAC [IN_FROM; LE_0], sufficient3;
        thus (((real_summable :(num->bool)->(num->real)->bool)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) (i :num))))) by ASM_REWRITE_TAC [], hyp;
      end;
      ((((==>) :bool->bool->bool)
        (((real_le :real->real->bool)
          (((sum :(num->bool)->(num->real)->real)
            ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (n :num)))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))
         (((real_infsum :(num->bool)->(num->real)->real)
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num)))))))
       (((real_le :real->real->bool)
         (((sum :(num->bool)->(num->real)->real)
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (n :num)))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num))))))
        (((real_infsum :(num->bool)->(num->real)->real)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) (i :num))))))) [second] by SIMP_TAC [];
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(i :num).
              ((((==>) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
               (((real_le :real->real->bool)
                 ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                 ((B :num->A->bool) (i :num))))))))
           (((real_summable :(num->bool)->(num->real)->bool)
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num)))))))
         (((real_le :real->real->bool)
           (((sum :(num->bool)->(num->real)->real)
             ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (n :num)))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num))))))
          (((real_infsum :(num->bool)->(num->real)->real)
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))))
       (((real_le :real->real->bool)
         (((sum :(num->bool)->(num->real)->real)
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (n :num)))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num))))))
        (((real_infsum :(num->bool)->(num->real)->real)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) (i :num))))))) [sufficient2] by ANTS_TAC, hyp, first, second;
    qed by MP_TAC
      (CONV_RULE (DEPTH_CONV BETA_CONV)
         (REWRITE_RULE [FROM_INTER_NUMSEG]
            (ISPECL
               [parse_term "\\i:num. prob (p:A prob_space) ((B:num->A->bool) i)";
               parse_term "from 0";
               parse_term "n:num"] REAL_PARTIAL_SUMS_LE_INFSUM))), hyp, sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

(* Countable subadditivity for indexed events:
   P(UNION_n B_n) <= sum_n P(B_n) *)
let PROB_COUNTABLE_SUBADDITIVE_INDEXED = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS {B n | n IN (:num)}) <=
          real_infsum (from 0) (\i. prob p (B i))`,
   ("@binding:Probability/independence.ml:324:4:PROB_COUNTABLE_SUBADDITIVE_INDEXED:0", {miz|!p B. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool)
        (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))))
 (((real_le :real->real->bool)
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((UNIONS :((A->bool)->bool)->A->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((IN) :num->(num->bool)->bool) (n :num))
            (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
  (((real_infsum :(num->bool)->(num->real)->real)
    ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
   (\(i :num).
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((B :num->A->bool) (i :num))))))))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [hyp];
  ((((/\) :bool->bool->bool)
    (((((--->) :(num->real)->real->(num)net->bool)
       (\(n :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
            (B :num->A->bool))
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (n :num)))))))
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((UNIONS :((A->bool)->bool)->A->bool)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :(num->bool)->bool)
           (\(n :num).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
              ((((IN) :num->(num->bool)->bool) (n :num))
               (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
     (sequentially :(num)net)))
   (((eventually :(num->bool)->(num)net->bool)
     (\(x :num).
      (((real_le :real->real->bool)
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
            (B :num->A->bool))
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (x :num))))))
       (((real_infsum :(num->bool)->(num->real)->real)
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) (i :num)))))))) (sequentially :(num)net))) [sufficient3]
  proof
    thus ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
     prob p (UNIONS {B n | n IN (:num)}))
    sequentially by (MP_TAC
      (ISPECL [parse_term "p:A prob_space"; parse_term "B:num->A->bool"]
         FINITE_UNION_CONVERGENCE) THEN ASM_REWRITE_TAC []), hyp;
    thus (((eventually :(num->bool)->(num)net->bool)
      (\(x :num).
       (((real_le :real->real->bool)
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((UNIONS :((A->bool)->bool)->A->bool)
           (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
             (B :num->A->bool))
            ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (x :num))))))
        (((real_infsum :(num->bool)->(num->real)->real)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) (i :num)))))))) (sequentially :(num)net))
    proof
      (((?) :(num->bool)->bool)
       (\(N :num).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((<=) :num->num->bool) (N :num)) (n :num)))
           (((real_le :real->real->bool)
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((UNIONS :((A->bool)->bool)->A->bool)
               (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                 (B :num->A->bool))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) (_0 :num))) (n :num))))))
            (((real_infsum :(num->bool)->(num->real)->real)
              ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) (i :num))))))))))) [sufficient4]
      proof
        take 0;
        let n be num;
        assume 0 <= n [hyp2];
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  ((B :num->A->bool) (n :num)))
                 ((prob_events :(A)prob_space->(A->bool)->bool)
                  (p :(A)prob_space))))))
             (((real_summable :(num->bool)->(num->real)->bool)
               ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
              (\(i :num).
               (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                ((B :num->A->bool) (i :num)))))))
           (((real_le :real->real->bool)
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((UNIONS :((A->bool)->bool)->A->bool)
               (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                 (B :num->A->bool))
                ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
                 (n :num))))))
            (((real_infsum :(num->bool)->(num->real)->real)
              ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) (i :num))))))))
         (((real_le :real->real->bool)
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((UNIONS :((A->bool)->bool)->A->bool)
             (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
               (B :num->A->bool))
              ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
               (n :num))))))
          (((real_infsum :(num->bool)->(num->real)->real)
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))) [sufficient5] by ASM_REWRITE_TAC [], hyp;
      qed by MP_TAC
        (ISPECL
           [parse_term "p:A prob_space";
           parse_term "B:num->A->bool";
           parse_term "n:num"] FINITE_UNION_BOUNDED_BY_INFSUM), hyp, hyp2, sufficient5;
    qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient4;
  end;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((--->) :(num->real)->real->(num)net->bool)
           (\(n :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((UNIONS :((A->bool)->bool)->A->bool)
              (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                (B :num->A->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num))) (n :num)))))))
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
         (sequentially :(num)net)))
       (((eventually :(num->bool)->(num)net->bool)
         (\(x :num).
          (((real_le :real->real->bool)
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((UNIONS :((A->bool)->bool)->A->bool)
              (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                (B :num->A->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num))) (x :num))))))
           (((real_infsum :(num->bool)->(num->real)->real)
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num))))))))
        (sequentially :(num)net))))
     (((real_le :real->real->bool)
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))))
   (((real_le :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((UNIONS :((A->bool)->bool)->A->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((IN) :num->(num->bool)->bool) (n :num))
              (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
    (((real_infsum :(num->bool)->(num->real)->real)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))))) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((((--->) :(num->real)->real->(num)net->bool)
           (\(n :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((UNIONS :((A->bool)->bool)->A->bool)
              (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                (B :num->A->bool))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) (_0 :num))) (n :num)))))))
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
         (sequentially :(num)net)))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((trivial_limit :(num)net->bool) (sequentially :(num)net))))
        (((eventually :(num->bool)->(num)net->bool)
          (\(x :num).
           (((real_le :real->real->bool)
             ((\(n :num).
               (((prob :(A)prob_space->(A->bool)->real)
                 (p :(A)prob_space))
                ((UNIONS :((A->bool)->bool)->A->bool)
                 (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                   (B :num->A->bool))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) (_0 :num))) (n :num))))))
              (x :num)))
            (((real_infsum :(num->bool)->(num->real)->real)
              ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real)
                (p :(A)prob_space)) ((B :num->A->bool) (i :num))))))))
         (sequentially :(num)net)))))
     (((real_le :real->real->bool)
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))))
   (((real_le :real->real->bool)
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((UNIONS :((A->bool)->bool)->A->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :(num->bool)->bool)
          (\(n :num).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((IN) :num->(num->bool)->bool) (n :num))
              (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
    (((real_infsum :(num->bool)->(num->real)->real)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))))) [sufficient] by REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], sufficient2;
qed by MP_TAC
  (ISPECL
     [parse_term "sequentially";
     parse_term
       "\\n:num. prob (p:A prob_space) (UNIONS (IMAGE (B:num->A->bool) (0..n)))";
     parse_term
       "prob (p:A prob_space) (UNIONS {(B:num->A->bool) n | n IN (:num)})";
     parse_term
       "real_infsum (from 0) (\\i:num. prob (p:A prob_space) ((B:num->A->bool) i))"]
     REALLIM_UBOUND), hyp, sufficient;
|miz}));;

(* Countable union of probability-zero events has probability zero *)
let PROB_COUNTABLE_UNION_ZERO = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\ (!n. prob p (B n) = &0)
      ==> prob p (UNIONS {B n | n IN (:num)}) = &0`,
   ("@binding:Probability/independence.ml:349:4:PROB_COUNTABLE_UNION_ZERO:0", {miz|!(p:(A)prob_space) B. ((forall n. B n IN prob_events p) /\ (forall n. prob p (B n) = &0)
==> prob p (UNIONS {B n | n IN (:num)}) = &0)
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume (forall n. B n IN prob_events p) /\ (forall n. prob p (B n) = &0) [hyp];
  prob p (UNIONS {B n | n IN (:num)}) <= &0 /\
  &0 <= prob p (UNIONS {B n | n IN (:num)}) [sufficient]
  proof
    thus prob p (UNIONS {B n | n IN (:num)}) <= &0
    proof
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
            ((B :num->A->bool) (n :num)))
           ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
       (((real_summable :(num->bool)->(num->real)->bool)
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) (i :num)))))) [first]
      proof
        (\i. prob p (B i)) = (\i. &0) [first2] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC []), hyp;
        (((real_summable :(num->bool)->(num->real)->bool)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [second] by REWRITE_TAC [REAL_SUMMABLE_0];
        (((real_summable :(num->bool)->(num->real)->bool)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient4] by SUBGOAL_THEN
          `(\i. prob (p:A prob_space) ((B:num->A->bool) i)) = (\i. &0)`
          SUBST1_TAC, hyp, first2, second;
      qed by ASM_REWRITE_TAC [], hyp, sufficient4;
      ((((==>) :bool->bool->bool)
        (((real_le :real->real->bool)
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((UNIONS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
         (((real_infsum :(num->bool)->(num->real)->real)
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num)))))))
       (((real_le :real->real->bool)
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [second2]
      proof
        (\i. prob p (B i)) = (\i. &0) [first3] by (REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC []), hyp;
        ((((==>) :bool->bool->bool)
          (((real_le :real->real->bool)
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((UNIONS :((A->bool)->bool)->A->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                    ((((IN) :num->(num->bool)->bool) (n :num))
                     (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
           (((real_infsum :(num->bool)->(num->real)->real)
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
            (\(i :num).
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
         (((real_le :real->real->bool)
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((UNIONS :((A->bool)->bool)->A->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                   ((((IN) :num->(num->bool)->bool) (n :num))
                    (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [second3] by REWRITE_TAC [REAL_INFSUM_0];
      qed by SUBGOAL_THEN
        `(\i. prob (p:A prob_space) ((B:num->A->bool) i)) = (\i. &0)`
        SUBST1_TAC, hyp, first3, second3;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                ((B :num->A->bool) (n :num)))
               ((prob_events :(A)prob_space->(A->bool)->bool)
                (p :(A)prob_space))))))
           (((real_summable :(num->bool)->(num->real)->bool)
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num)))))))
         (((real_le :real->real->bool)
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((UNIONS :((A->bool)->bool)->A->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                   ((((IN) :num->(num->bool)->bool) (n :num))
                    (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
          (((real_infsum :(num->bool)->(num->real)->real)
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))))
       (((real_le :real->real->bool)
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool))) ((B :num->A->bool) (n :num))))))))))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient3] by ANTS_TAC, hyp, first, second2;
    qed by MP_TAC
      (ISPECL [`p:A prob_space`; `B:num->A->bool`]
         PROB_COUNTABLE_SUBADDITIVE_INDEXED), hyp, sufficient3;
    thus &0 <= prob p (UNIONS {B n | n IN (:num)})
    proof
      UNIONS {B n | n IN (:num)} IN prob_events p [sufficient2] by MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS, hyp;
    qed by MATCH_MP_TAC PROB_POSITIVE, sufficient2;
  end;
qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient;
|miz}));;

(* Countable intersection of probability-one events has probability one *)
let PROB_COUNTABLE_INTER_ONE = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\ (!n. prob p (B n) = &1)
      ==> prob p (INTERS {B n | n IN (:num)}) = &1`,
   ("@binding:Probability/independence.ml:372:4:PROB_COUNTABLE_INTER_ONE:0", {miz|!(p:(A)prob_space) B. ((forall n. B n IN prob_events p) /\ (forall n. prob p (B n) = &1)
==> prob p (INTERS {B n | n IN (:num)}) = &1)
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume (forall n. B n IN prob_events p) /\ (forall n. prob p (B n) = &1) [hyp];
  INTERS {B n | n IN (:num)} IN prob_events p [fact]
  proof
    IMAGE B (:num) SUBSET prob_events p /\ COUNTABLE (IMAGE B (:num)) [sufficient11] by (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN MESON_TAC [COUNTABLE_IMAGE; NUM_COUNTABLE]), hyp;
    {B n | n IN (:num)} SUBSET prob_events p /\
    COUNTABLE {B n | n IN (:num)} /\
    ~({B n | n IN (:num)} = {}) [sufficient10] by REWRITE_TAC [SIMPLE_IMAGE; IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY], sufficient11;
  qed by MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS, sufficient10;
  prob p (INTERS {B n | n IN (:num)}) =
  &1 - prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) [first]
  proof
    prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) =
    &1 - prob p (INTERS {B n | n IN (:num)}) [sufficient] by MATCH_MP_TAC PROB_COMPL, fact;
  qed by MATCH_MP_TAC (REAL_ARITH `b = &1 - a ==> a = &1 - b`), sufficient;
  &1 - prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) = &1 [second]
  proof
    prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) = &0 [first2]
    proof
      prob_carrier p DIFF INTERS {B n | n IN (:num)} SUBSET
      UNIONS {prob_carrier p DIFF B n | n IN (:num)} [fact2] by (REWRITE_TAC [SUBSET; IN_DIFF; IN_INTERS; IN_UNIONS; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC [IN_DIFF]), hyp, fact;
      prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)}) = &0 [fact3]
      proof
        (forall n. prob_carrier p DIFF B n IN prob_events p) /\
        (forall n. prob p (prob_carrier p DIFF B n) = &0) [sufficient9] by (ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS; PROB_COMPL] THEN REAL_ARITH_TAC), hyp, fact, fact2;
        ((forall n. prob_carrier p DIFF B n IN prob_events p) /\
         (forall n. prob p (prob_carrier p DIFF B n) = &0)
         ==> prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)}) = &0)
        ==> prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)}) = &0 [sufficient8] by DISCH_THEN MATCH_MP_TAC, hyp, fact, fact2, sufficient9;
        ((forall n. (\n. prob_carrier p DIFF B n) n IN prob_events p) /\
         (forall n. prob p ((\n. prob_carrier p DIFF B n) n) = &0)
         ==> prob p (UNIONS {(\n. prob_carrier p DIFF B n) n | n IN (:num)}) =
             &0)
        ==> prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)}) = &0 [sufficient7] by BETA_TAC, hyp, fact, fact2, sufficient8;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `\n:num. prob_carrier p DIFF (B:num->A->bool) n`]
           PROB_COUNTABLE_UNION_ZERO), hyp, fact, fact2, sufficient7;
      prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <= &0 /\
      &0 <= prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) [sufficient2]
      proof
        thus prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <= &0
        proof
          prob_carrier p DIFF INTERS {B n | n IN (:num)} IN prob_events p /\
          UNIONS {prob_carrier p DIFF B n | n IN (:num)} IN prob_events p /\
          prob_carrier p DIFF INTERS {B n | n IN (:num)} SUBSET
          UNIONS {prob_carrier p DIFF B n | n IN (:num)} [first3]
          proof
            forall n. prob_carrier p DIFF B n IN prob_events p [sufficient6] by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], hyp;
            UNIONS {prob_carrier p DIFF B n | n IN (:num)} IN prob_events p [sufficient5] by MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS, sufficient6;
          qed by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], hyp, fact, fact2, fact3, sufficient5;
          prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <=
          prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)})
          ==> prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <= &0 [second2] by ASM_REWRITE_TAC [], fact3;
          (prob_carrier p DIFF INTERS {B n | n IN (:num)} IN prob_events p /\
           UNIONS {prob_carrier p DIFF B n | n IN (:num)} IN prob_events p /\
           prob_carrier p DIFF INTERS {B n | n IN (:num)} SUBSET
           UNIONS {prob_carrier p DIFF B n | n IN (:num)}
           ==> prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <=
               prob p (UNIONS {prob_carrier p DIFF B n | n IN (:num)}))
          ==> prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)}) <= &0 [sufficient4] by ANTS_TAC, hyp, fact, fact2, fact3, first3, second2;
        qed by MP_TAC
          (ISPECL
             [`p:A prob_space`;
             `prob_carrier p DIFF INTERS {(B:num->A->bool) n | n IN (:num)}`;
             `UNIONS {prob_carrier p DIFF (B:num->A->bool) n | n IN (:num)}`]
             PROB_MONO), hyp, fact, fact2, fact3, sufficient4;
        thus &0 <= prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)})
        proof
          prob_carrier p DIFF INTERS {B n | n IN (:num)} IN prob_events p [sufficient3] by ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], fact;
        qed by MATCH_MP_TAC PROB_POSITIVE, sufficient3;
      end;
    qed by REWRITE_TAC [GSYM REAL_LE_ANTISYM], sufficient2;
    &1 - &0 = &1 [second3] by REAL_ARITH_TAC, hyp, fact;
  qed by SUBGOAL_THEN
    `prob p (prob_carrier p DIFF INTERS {(B:num->A->bool) n | n IN (:num)}) = &0`
    SUBST1_TAC, hyp, fact, first2, second3;
qed by SUBGOAL_THEN
  `prob p (INTERS {(B:num->A->bool) n | n IN (:num)}) =
      &1 - prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)})`
  SUBST1_TAC, hyp, fact, first, second;
|miz}));;


(* A constant bounded by a sequence tending to 0 is <= 0 *)
let REAL_LE_SEQUENTIALLY = Miz3_inline.prove
  (`!c f. (!n. c <= f n) /\ (f ---> &0) sequentially ==> c <= &0`,
   ("@binding:Probability/independence.ml:425:4:REAL_LE_SEQUENTIALLY:0", {miz|forall c f.
    (forall n. c <= f n) /\ (f ---> &0) sequentially ==> c <= &0
proof
  let c be real;
  let f be num->real;
  assume (forall n. c <= f n) /\ (f ---> &0) sequentially [hyp];
  forall n. c <= f n [part] by MESON_TAC, hyp;
  (f ---> &0) sequentially [part2] by MESON_TAC, hyp;
  now [sufficient2]
    assume &0 < c [hyp2];
    thus false
    proof
      now [sufficient6]
        let N be num;
        thus (forall n. N <= n ==> abs (f n - &0) < c) ==> false
        proof
          c <= f N [fact] by SPEC `N:num`, part;
          c <= f N ==> ~(abs (f N - &0) < c) [sufficient9] by REAL_ARITH_TAC, hyp2;
          ~(abs (f N - &0) < c) [sufficient8] by MATCH_MP_TAC, sufficient9, fact;
          (N <= N ==> abs (f N - &0) < c) ==> false [sufficient7] by REWRITE_TAC [LE_REFL], sufficient8;
        qed by DISCH_THEN ((o) MP_TAC (SPEC `N:num`)), part, hyp2, sufficient7;
      end;
      ~(exists N. forall n. N <= n ==> abs (f n - &0) < c) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `N:num` MP_TAC), part, hyp2, sufficient6;
      (&0 < c ==> (exists N. forall n. N <= n ==> abs (f n - &0) < c))
      ==> false [sufficient4] by ASM_REWRITE_TAC [], part, hyp2, sufficient5;
      (forall e.
           &0 < e ==> (exists N. forall n. N <= n ==> abs (f n - &0) < e))
      ==> false [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `c:real`)), part, hyp2, sufficient4;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY])), part, part2, hyp2, sufficient3;
  end;
  ~(&0 < c) [sufficient] by DISCH_TAC, part, part2, sufficient2;
qed by REWRITE_TAC [GSYM REAL_NOT_LT], sufficient;
|miz}));;

(* Set identity for shifting indexed unions *)
let UNIONS_GEQ_SHIFT = Miz3_inline.prove
  (`!(B:num->A->bool) m.
      {B n | n >= m} = {B(n + m) | n IN (:num)}`,
   ("@binding:Probability/independence.ml:438:4:UNIONS_GEQ_SHIFT:0", {miz|!(B:num->A->bool) m. ({B n | n >= m} = {B (n + m) | n IN (:num)})
proof
  let B be num->A->bool;
  let m be num;
  now [sufficient2]
    let s be A->bool;
    thus s IN {B n | n >= m} <=> s IN {B (n + m) | n IN (:num)}
    proof
      (exists n. m <= n /\ s = B n) ==> (exists n. s = B (n + m)) [forward]
      proof
        now [sufficient4]
          let k be num;
          assume m <= k [hyp];
          thus exists n. B k = B (n + m)
          proof
            take k - m;
            k = k - m + m [sufficient5] by ASM_ARITH_TAC, hyp;
          qed by AP_TERM_TAC, sufficient5;
        end;
      qed by DISCH_THEN
        (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)), sufficient4;
      (exists n. s = B (n + m)) ==> (exists n. m <= n /\ s = B n) [backward]
      proof
        now [sufficient6]
          let k be num;
          thus exists n. m <= n /\ B (k + m) = B n
          proof
            take k + m;
          qed by ARITH_TAC;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC), sufficient6;
      (exists n. m <= n /\ s = B n) <=> (exists n. s = B (n + m)) [sufficient3] by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [IN_ELIM_THM; IN_UNIV; GE], sufficient3;
  end;
  forall x. x IN {B n | n >= m} <=> x IN {B (n + m) | n IN (:num)} [sufficient] by X_GEN_TAC `s:A->bool`, sufficient2;
qed by GEN_REWRITE_TAC I [EXTENSION], sufficient;
|miz}));;

(* Tail countable subadditivity *)
let PROB_TAIL_SUBADDITIVE = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) m.
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS {B n | n >= m}) <=
          real_infsum (from m) (\i. prob p (B i))`,
   ("@binding:Probability/independence.ml:453:4:PROB_TAIL_SUBADDITIVE:0", {miz|!p B m. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool)
        (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))))
 (((real_le :real->real->bool)
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((UNIONS :((A->bool)->bool)->A->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((>=) :num->num->bool) (n :num)) (m :num)))
          ((B :num->A->bool) (n :num))))))))))
  (((real_infsum :(num->bool)->(num->real)->real)
    ((from :num->num->bool) (m :num)))
   (\(i :num).
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((B :num->A->bool) (i :num))))))))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  let m be num;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [hyp];
  ((((=) :real->real->bool)
    (((real_infsum :(num->bool)->(num->real)->real)
      ((from :num->num->bool) (m :num)))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))))
   (((real_infsum :(num->bool)->(num->real)->real)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))) [first]
  proof
    (((?) :(num->bool)->bool)
     (\(m :num).
      (((real_summable :(num->bool)->(num->real)->bool)
        ((from :num->num->bool) (m :num)))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))) [sufficient7]
    proof
      take 0;
    qed by ASM_REWRITE_TAC [], hyp;
    (((real_summable :(num->bool)->(num->real)->bool)
      ((from :num->num->bool) (m :num)))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))) [sufficient6] by MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE, sufficient7;
    (((((real_sums) :(num->real)->real->(num->bool)->bool)
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num)))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) (m :num)))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))
     ((from :num->num->bool) (m :num))) [sufficient5] by REWRITE_TAC [REAL_SUMS_INFSUM], sufficient6;
    ((((==>) :bool->bool->bool)
      ((((=) :bool->bool->bool)
        (((((real_sums) :(num->real)->real->(num->bool)->bool)
           (\(x :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) ((((+) :num->num->num) (x :num)) (m :num))))))
          (((real_infsum :(num->bool)->(num->real)->real)
            ((from :num->num->bool) (m :num)))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num)))))
         (((real_infsum :(num->bool)->(num->real)->real)
           ((from :num->num->bool) (m :num)))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) (i :num))))))
        ((from :num->num->bool) (m :num)))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
       (((real_infsum :(num->bool)->(num->real)->real)
         ((from :num->num->bool) (m :num)))
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) (i :num))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [sufficient4] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, sufficient5;
    (((((real_sums) :(num->real)->real->(num->bool)->bool)
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) (m :num)))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) (i :num))))))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient3] by MP_TAC
      (CONV_RULE (DEPTH_CONV BETA_CONV)
         (REWRITE_RULE [ADD_CLAUSES]
            (ISPECL
               [parse_term "m:num";
               parse_term "\\i:num. prob (p:A prob_space) ((B:num->A->bool) i)";
               parse_term
                 "real_infsum (from m)\n                    (\\i:num. prob (p:A prob_space) ((B:num->A->bool) i))";
               parse_term "0"] REAL_SUMS_REINDEX))), hyp, sufficient4;
    ((((=) :real->real->bool)
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num)))))))
     (((real_infsum :(num->bool)->(num->real)->real)
       ((from :num->num->bool) (m :num)))
      (\(i :num).
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((B :num->A->bool) (i :num)))))) [sufficient2] by MATCH_MP_TAC REAL_INFSUM_UNIQUE, sufficient3;
  qed by CONV_TAC SYM_CONV, hyp, sufficient2;
  (((real_le :real->real->bool)
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((UNIONS :((A->bool)->bool)->A->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
           ((B :num->A->bool) ((((+) :num->num->num) (n :num)) (m :num)))))))))))
   (((real_infsum :(num->bool)->(num->real)->real)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))) [second]
  proof
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((IN) :(A->bool)->((A->bool)->bool)->bool)
          ((B :num->A->bool) ((((+) :num->num->num) (n :num)) (m :num))))
         ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
     (((real_summable :(num->bool)->(num->real)->bool)
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
      (\(i :num).
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))) [first2]
    proof
      thus forall n. B (n + m) IN prob_events p
      proof
        let n be num;
      qed by ASM_REWRITE_TAC [], hyp;
      thus (((real_summable :(num->bool)->(num->real)->bool)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
      proof
        (((real_summable :(num->bool)->(num->real)->bool)
          ((from :num->num->bool) (m :num)))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) (i :num))))) [first3]
        proof
          (((?) :(num->bool)->bool)
           (\(m :num).
            (((real_summable :(num->bool)->(num->real)->bool)
              ((from :num->num->bool) (m :num)))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) (i :num))))))) [sufficient10]
          proof
            take 0;
          qed by ASM_REWRITE_TAC [], hyp;
        qed by MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE, sufficient10;
        ((((==>) :bool->bool->bool)
          (((real_summable :(num->bool)->(num->real)->bool)
            ((from :num->num->bool) (m :num)))
           (\(i :num).
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((B :num->A->bool) (i :num))))))
         (((?) :(real->bool)->bool)
          (\(l :real).
           (((((real_sums) :(num->real)->real->(num->bool)->bool)
              (\(i :num).
               (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
             (l :real))
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))) [second2]
        proof
          ((((==>) :bool->bool->bool)
            (((?) :(real->bool)->bool)
             (\(l :real).
              (((((real_sums) :(num->real)->real->(num->bool)->bool)
                 (\(i :num).
                  (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                   ((B :num->A->bool) (i :num))))) (l :real))
               ((from :num->num->bool) (m :num))))))
           (((?) :(real->bool)->bool)
            (\(l :real).
             (((((real_sums) :(num->real)->real->(num->bool)->bool)
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
               (l :real))
              ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))) [sufficient11]
          proof
            assume (((?) :(real->bool)->bool)
             (\(l :real).
              (((((real_sums) :(num->real)->real->(num->bool)->bool)
                 (\(i :num).
                  (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                   ((B :num->A->bool) (i :num))))) (l :real))
               ((from :num->num->bool) (m :num))))) [given];
            consider l such that (((((real_sums) :(num->real)->real->(num->bool)->bool)
               (\(i :num).
                (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                 ((B :num->A->bool) (i :num))))) (l :real))
             ((from :num->num->bool) (m :num))) [given_fact] by MESON_TAC, given;
            ((((==>) :bool->bool->bool)
              ((((=) :bool->bool->bool)
                (((((real_sums) :(num->real)->real->(num->bool)->bool)
                   (\(x :num).
                    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                     ((B :num->A->bool) ((((+) :num->num->num) (x :num)) (m :num))))))
                  (l :real))
                 ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
               (((((real_sums) :(num->real)->real->(num->bool)->bool)
                  (\(i :num).
                   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                    ((B :num->A->bool) (i :num))))) (l :real))
                ((from :num->num->bool) (m :num)))))
             (((((real_sums) :(num->real)->real->(num->bool)->bool)
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
               (l :real)) ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [sufficient13] by ASM_MESON_TAC [], hyp, given_fact;
            (((((real_sums) :(num->real)->real->(num->bool)->bool)
               (\(i :num).
                (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                 ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
              (l :real)) ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient12] by MP_TAC
              (CONV_RULE (DEPTH_CONV BETA_CONV)
                 (REWRITE_RULE [ADD_CLAUSES]
                    (ISPECL
                       [parse_term "m:num";
                       parse_term "\\i:num. prob (p:A prob_space) ((B:num->A->bool) i)";
                       parse_term "l:real";
                       parse_term "0"] REAL_SUMS_REINDEX))), hyp, given_fact, sufficient13;
          qed by EXISTS_TAC (parse_term "l:real"), hyp, given_fact, sufficient12;
        qed by REWRITE_TAC [real_summable], sufficient11;
        (((?) :(real->bool)->bool)
         (\(l :real).
          (((((real_sums) :(num->real)->real->(num->bool)->bool)
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))
            (l :real))
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))) [sufficient9] by SUBGOAL_THEN
          (parse_term
             "real_summable (from m)\n          (\\i:num. prob (p:A prob_space) ((B:num->A->bool) i))")
          MP_TAC, hyp, first3, second2;
      qed by REWRITE_TAC [real_summable], sufficient9;
    end;
    ((((==>) :bool->bool->bool)
      (((real_le :real->real->bool)
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                ((((IN) :num->(num->bool)->bool) (n :num))
                 (UNIV :num->bool)))
               ((B :num->A->bool)
                ((((+) :num->num->num) (n :num)) (m :num)))))))))))
       (((real_infsum :(num->bool)->(num->real)->real)
         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
        (\(i :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))))
     (((real_le :real->real->bool)
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((B :num->A->bool)
               ((((+) :num->num->num) (n :num)) (m :num)))))))))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num)))))))) [second3] by SIMP_TAC [];
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((B :num->A->bool)
               ((((+) :num->num->num) (n :num)) (m :num))))
             ((prob_events :(A)prob_space->(A->bool)->bool)
              (p :(A)prob_space))))))
         (((real_summable :(num->bool)->(num->real)->bool)
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
          (\(i :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num))))))))
       (((real_le :real->real->bool)
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool)))
                ((B :num->A->bool)
                 ((((+) :num->num->num) (n :num)) (m :num)))))))))))
        (((real_infsum :(num->bool)->(num->real)->real)
          ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
         (\(i :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num)))))))))
     (((real_le :real->real->bool)
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((B :num->A->bool)
               ((((+) :num->num->num) (n :num)) (m :num)))))))))))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (\(i :num).
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((B :num->A->bool) ((((+) :num->num->num) (i :num)) (m :num)))))))) [sufficient8] by ANTS_TAC, hyp, first2, second3;
  qed by MP_TAC
    (CONV_RULE (DEPTH_CONV BETA_CONV)
       (ISPECL
          [parse_term "p:A prob_space";
          parse_term "\\n:num. (B:num->A->bool)(n + m)"]
          PROB_COUNTABLE_SUBADDITIVE_INDEXED)), hyp, sufficient8;
  (((real_le :real->real->bool)
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((UNIONS :((A->bool)->bool)->A->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
           ((B :num->A->bool) ((((+) :num->num->num) (n :num)) (m :num)))))))))))
   (((real_infsum :(num->bool)->(num->real)->real)
     ((from :num->num->bool) (m :num)))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [sufficient] by SUBGOAL_THEN
    (parse_term
       "real_infsum (from m) (\\i:num. prob (p:A prob_space) ((B:num->A->bool) i)) =\n      real_infsum (from 0) (\\i. prob p (B(i + m)))")
    SUBST1_TAC, hyp, first, second;
qed by ONCE_REWRITE_TAC [UNIONS_GEQ_SHIFT], sufficient;
|miz}));;

(* Tail of convergent non-negative series -> 0 *)
let TAIL_INFSUM_TENDS_TO_ZERO = Miz3_inline.prove
  (`!f. (!i. &0 <= f i) /\ real_summable (from 0) f
       ==> ((\n. real_infsum (from (SUC n)) f) ---> &0) sequentially`,
   ("@binding:Probability/independence.ml:509:4:TAIL_INFSUM_TENDS_TO_ZERO:0", {miz|!f. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      (((real_le :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       ((f :num->real) (i :num))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (f :num->real))))
 (((((--->) :(num->real)->real->(num)net->bool)
    (\(n :num).
     (((real_infsum :(num->bool)->(num->real)->real)
       ((from :num->num->bool) ((SUC :num->num) (n :num))))
      (f :num->real))))
   ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
  (sequentially :(num)net))))
proof
  let f be num->real;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      (((real_le :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       ((f :num->real) (i :num))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (f :num->real))) [hyp];
  set L = (((real_infsum :(num->bool)->(num->real)->real)
    ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
   (f :num->real)) [definition];
  ((((=) :real->real->bool)
    (((real_infsum :(num->bool)->(num->real)->real)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (f :num->real))) (L :real)) [fold] by SYM, definition;
  (((((real_sums) :(num->real)->real->(num->bool)->bool) (f :num->real))
    (L :real)) ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [fact]
  proof
    (((((real_sums) :(num->real)->real->(num->bool)->bool) (f :num->real))
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (f :num->real)))
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient5] by (REWRITE_TAC [REAL_SUMS_INFSUM] THEN ASM_REWRITE_TAC []), hyp, fold;
  qed by EXPAND_TAC "L", hyp, fold, sufficient5;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((=) :real->real->bool)
      (((real_infsum :(num->bool)->(num->real)->real)
        ((from :num->num->bool) ((SUC :num->num) (n :num))))
       (f :num->real)))
     (((real_sub :real->real->real) (L :real))
      (((sum :(num->bool)->(num->real)->real)
        ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         (n :num))) (f :num->real)))))) [first]
  proof
    let n be num;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((real_sums) :(num->real)->real->(num->bool)->bool)
             (f :num->real)) (L :real))
           ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
         ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
          ((SUC :num->num) (n :num)))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (f :num->real))
         (((real_sub :real->real->real) (L :real))
          (((sum :(num->bool)->(num->real)->real)
            ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             ((((-) :num->num->num) ((SUC :num->num) (n :num)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (f :num->real))))
        ((from :num->num->bool) ((SUC :num->num) (n :num))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool) (f :num->real))
       (((real_sub :real->real->real) (L :real))
        (((sum :(num->bool)->(num->real)->real)
          ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
           (n :num))) (f :num->real))))
      ((from :num->num->bool) ((SUC :num->num) (n :num))))) [sufficient2] by ASM_REWRITE_TAC [LT_0; SUC_SUB1], fact;
    (((((real_sums) :(num->real)->real->(num->bool)->bool) (f :num->real))
      (((real_sub :real->real->real) (L :real))
       (((sum :(num->bool)->(num->real)->real)
         ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
          (n :num))) (f :num->real))))
     ((from :num->num->bool) ((SUC :num->num) (n :num)))) [sufficient] by MP_TAC
      (ISPECL
         [parse_term "f:num->real";
         parse_term "L:real";
         parse_term "0";
         parse_term "SUC n"] REAL_SUMS_OFFSET), hyp, fold, fact, sufficient2;
  qed by MATCH_MP_TAC REAL_INFSUM_UNIQUE, sufficient;
  ((\n. L - sum (0..n) f) ---> &0) sequentially [second]
  proof
    &0 = L - L [first2] by REAL_ARITH_TAC, hyp, fold, fact;
    ((\n. L - sum (0..n) f) ---> L - L) sequentially [second2]
    proof
      ((\n. L) ---> L) sequentially /\
      ((\n. sum (0..n) f) ---> L) sequentially [sufficient3]
      proof
        thus ((\n. L) ---> L) sequentially by REWRITE_TAC [REALLIM_CONST];
        thus ((\n. sum (0..n) f) ---> L) sequentially
        proof
          ((\n. sum (0..n) f) ---> L) sequentially
          ==> ((\n. sum (0..n) f) ---> L) sequentially [sufficient4] by SIMP_TAC [];
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [REAL_SERIES_FROM])), hyp, fold, fact, sufficient4;
      end;
    qed by MATCH_MP_TAC REALLIM_SUB, sufficient3;
  qed by SUBGOAL_THEN (parse_term "&0 = L - L") SUBST1_TAC, hyp, fold, fact, first2, second2;
qed by SUBGOAL_THEN
  (parse_term "!n. real_infsum (from (SUC n)) f = L - sum (0..n) f")
  (fun th -> REWRITE_TAC [th]), hyp, fold, fact, first, second;
|miz}));;

(* First Borel-Cantelli Lemma *)
let FIRST_BOREL_CANTELLI = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (limsup_events B) = &0`,
   ("@binding:Probability/independence.ml:534:4:FIRST_BOREL_CANTELLI:0", {miz|!p B. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool)
        (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))))
 ((((=) :real->real->bool)
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
  ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
        ((B :num->A->bool) (n :num)))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))))
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [hyp];
  &0 <= prob p (limsup_events B) /\ prob p (limsup_events B) <= &0 [sufficient]
  proof
    thus &0 <= prob p (limsup_events B)
    proof
      limsup_events B IN prob_events p [sufficient10] by MATCH_MP_TAC LIMSUP_EVENTS_IN_EVENTS, hyp;
    qed by MATCH_MP_TAC PROB_POSITIVE, sufficient10;
    thus prob p (limsup_events B) <= &0
    proof
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(n :num).
          (((real_le :real->real->bool)
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
           (((real_infsum :(num->bool)->(num->real)->real)
             ((from :num->num->bool) ((SUC :num->num) (n :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num)))))))))
       (((((--->) :(num->real)->real->(num)net->bool)
          (\(n :num).
           (((real_infsum :(num->bool)->(num->real)->real)
             ((from :num->num->bool) ((SUC :num->num) (n :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num)))))))
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
        (sequentially :(num)net))) [sufficient3]
      proof
        thus (((!) :(num->bool)->bool)
         (\(n :num).
          (((real_le :real->real->bool)
            (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
             ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
           (((real_infsum :(num->bool)->(num->real)->real)
             ((from :num->num->bool) ((SUC :num->num) (n :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num))))))))
        proof
          now [sufficient6]
            let N be num;
            thus (((real_le :real->real->bool)
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
             (((real_infsum :(num->bool)->(num->real)->real)
               ((from :num->num->bool) ((SUC :num->num) (N :num))))
              (\(i :num).
               (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                ((B :num->A->bool) (i :num))))))
            proof
              (((?) :(real->bool)->bool)
               (\(y :real).
                ((((/\) :bool->bool->bool)
                  (((real_le :real->real->bool)
                    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                     ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
                   (y :real)))
                 (((real_le :real->real->bool) (y :real))
                  (((real_infsum :(num->bool)->(num->real)->real)
                    ((from :num->num->bool) ((SUC :num->num) (N :num))))
                   (\(i :num).
                    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                     ((B :num->A->bool) (i :num))))))))) [sufficient7]
              proof
                take prob p (UNIONS {B n | n >= SUC N});
                thus prob p (limsup_events B) <= prob p (UNIONS {B n | n >= SUC N})
                proof
                  limsup_events B IN prob_events p [branch] by MATCH_MP_TAC LIMSUP_EVENTS_IN_EVENTS, hyp;
                  UNIONS {B n | n >= SUC N} IN prob_events p [branch2] by MATCH_MP_TAC TAIL_UNION_IN_EVENTS, hyp;
                  limsup_events B SUBSET UNIONS {B n | n >= SUC N} [branch3] by REWRITE_TAC [LIMSUP_SUBSET_TAIL];
                  limsup_events B IN prob_events p /\
                  UNIONS {B n | n >= SUC N} IN prob_events p /\
                  limsup_events B SUBSET UNIONS {B n | n >= SUC N} [sufficient9] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
                qed by MATCH_MP_TAC PROB_MONO, sufficient9;
                thus (((real_le :real->real->bool)
                  (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                   ((UNIONS :((A->bool)->bool)->A->bool)
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :(num->bool)->bool)
                       (\(n :num).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                          ((((>=) :num->num->bool) (n :num))
                           ((SUC :num->num) (N :num)))) ((B :num->A->bool) (n :num))))))))))
                 (((real_infsum :(num->bool)->(num->real)->real)
                   ((from :num->num->bool) ((SUC :num->num) (N :num))))
                  (\(i :num).
                   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                    ((B :num->A->bool) (i :num))))))
                proof
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(n :num).
                          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                            ((B :num->A->bool) (n :num)))
                           ((prob_events :(A)prob_space->(A->bool)->bool)
                            (p :(A)prob_space))))))
                       (((real_summable :(num->bool)->(num->real)->bool)
                         ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
                        (\(i :num).
                         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                          ((B :num->A->bool) (i :num)))))))
                     (((real_le :real->real->bool)
                       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                          (\(v :A->bool).
                           (((?) :(num->bool)->bool)
                            (\(n :num).
                             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                               ((((>=) :num->num->bool) (n :num))
                                ((SUC :num->num) (N :num))))
                              ((B :num->A->bool) (n :num))))))))))
                      (((real_infsum :(num->bool)->(num->real)->real)
                        ((from :num->num->bool) ((SUC :num->num) (N :num))))
                       (\(i :num).
                        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                         ((B :num->A->bool) (i :num))))))))
                   (((real_le :real->real->bool)
                     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :(num->bool)->bool)
                          (\(n :num).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                             ((((>=) :num->num->bool) (n :num))
                              ((SUC :num->num) (N :num)))) ((B :num->A->bool) (n :num))))))))))
                    (((real_infsum :(num->bool)->(num->real)->real)
                      ((from :num->num->bool) ((SUC :num->num) (N :num))))
                     (\(i :num).
                      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                       ((B :num->A->bool) (i :num))))))) [sufficient8] by ASM_REWRITE_TAC [], hyp;
                qed by MP_TAC
                  (ISPECL
                     [parse_term "p:A prob_space";
                     parse_term "B:num->A->bool";
                     parse_term "SUC N"] PROB_TAIL_SUBADDITIVE), hyp, sufficient8;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient7;
          end;
        qed by X_GEN_TAC (parse_term "N:num"), hyp, sufficient6;
        thus (((((--->) :(num->real)->real->(num)net->bool)
           (\(n :num).
            (((real_infsum :(num->bool)->(num->real)->real)
              ((from :num->num->bool) ((SUC :num->num) (n :num))))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) (i :num)))))))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         (sequentially :(num)net))
        proof
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(i :num).
              (((real_le :real->real->bool)
                ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
               (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                ((B :num->A->bool) (i :num)))))))
           (((real_summable :(num->bool)->(num->real)->bool)
             ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
            (\(i :num).
             (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
              ((B :num->A->bool) (i :num)))))) [first]
          proof
            thus forall i. &0 <= prob p (B i)
            proof
              let i be num;
              B i IN prob_events p [sufficient5] by ASM_REWRITE_TAC [], hyp;
            qed by MATCH_MP_TAC PROB_POSITIVE, sufficient5;
            thus (((real_summable :(num->bool)->(num->real)->bool)
              ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
             (\(i :num).
              (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
               ((B :num->A->bool) (i :num))))) by ASM_REWRITE_TAC [], hyp;
          end;
          ((((==>) :bool->bool->bool)
            (((((--->) :(num->real)->real->(num)net->bool)
               (\(n :num).
                (((real_infsum :(num->bool)->(num->real)->real)
                  ((from :num->num->bool) ((SUC :num->num) (n :num))))
                 (\(i :num).
                  (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                   ((B :num->A->bool) (i :num)))))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             (sequentially :(num)net)))
           (((((--->) :(num->real)->real->(num)net->bool)
              (\(n :num).
               (((real_infsum :(num->bool)->(num->real)->real)
                 ((from :num->num->bool) ((SUC :num->num) (n :num))))
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) (i :num)))))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (sequentially :(num)net))) [second] by SIMP_TAC [];
          ((((==>) :bool->bool->bool)
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  (((real_le :real->real->bool)
                    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                    ((B :num->A->bool) (i :num)))))))
               (((real_summable :(num->bool)->(num->real)->bool)
                 ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) (i :num)))))))
             (((((--->) :(num->real)->real->(num)net->bool)
                (\(n :num).
                 (((real_infsum :(num->bool)->(num->real)->real)
                   ((from :num->num->bool) ((SUC :num->num) (n :num))))
                  (\(i :num).
                   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                    ((B :num->A->bool) (i :num)))))))
               ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
              (sequentially :(num)net))))
           (((((--->) :(num->real)->real->(num)net->bool)
              (\(n :num).
               (((real_infsum :(num->bool)->(num->real)->real)
                 ((from :num->num->bool) ((SUC :num->num) (n :num))))
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) (i :num)))))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (sequentially :(num)net))) [sufficient4] by ANTS_TAC, hyp, first, second;
        qed by MP_TAC
          (CONV_RULE (DEPTH_CONV BETA_CONV)
             (ISPEC
                (parse_term "\\i:num. prob (p:A prob_space) ((B:num->A->bool) i)")
                TAIL_INFSUM_TENDS_TO_ZERO)), hyp, sufficient4;
      end;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              (((real_le :real->real->bool)
                (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                 ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
               (((real_infsum :(num->bool)->(num->real)->real)
                 ((from :num->num->bool) ((SUC :num->num) (n :num))))
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) (i :num)))))))))
           (((((--->) :(num->real)->real->(num)net->bool)
              (\(n :num).
               (((real_infsum :(num->bool)->(num->real)->real)
                 ((from :num->num->bool) ((SUC :num->num) (n :num))))
                (\(i :num).
                 (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
                  ((B :num->A->bool) (i :num)))))))
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            (sequentially :(num)net))))
         (((real_le :real->real->bool)
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
       (((real_le :real->real->bool)
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
    qed by MP_TAC
      (CONV_RULE (DEPTH_CONV BETA_CONV)
         (ISPECL
            [parse_term "prob (p:A prob_space) (limsup_events (B:num->A->bool))";
            parse_term
              "\\n:num. real_infsum (from (SUC n))\n           (\\i:num. prob (p:A prob_space) ((B:num->A->bool) i))"]
            REAL_LE_SEQUENTIALLY)), hyp, sufficient2;
  end;
qed by MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x <= &0 ==> x = &0")), sufficient;
|miz}));;

(* ===== Second Borel-Cantelli Lemma ===== *)


(* Mutual independence of a sequence of events *)
let indep_events_seq = new_definition
  `indep_events_seq (p:A prob_space) (B:num->A->bool) <=>
   (!n. B n IN prob_events p) /\
   (!S. FINITE S /\ ~(S = {}) ==>
        prob p (INTERS (IMAGE B S)) = product S (\i. prob p (B i)))`;;

(* Helper: INTERS over IMAGE of numseg can be split at SUC n *)
let INTERS_IMAGE_NUMSEG_SUC = Miz3_inline.prove
  (`!(f:num->A->bool) m n.
      m <= SUC n
      ==> INTERS(IMAGE f (m..SUC n)) = f(SUC n) INTER INTERS(IMAGE f (m..n))`,
   ("@binding:Probability/independence.ml:589:4:INTERS_IMAGE_NUMSEG_SUC:0", {miz|!(f:num->A->bool) m n. (m <= SUC n
==> INTERS (IMAGE f (m..SUC n)) =
    f (SUC n) INTER INTERS (IMAGE f (m..n)))
proof
  let f be num->A->bool;
  let m n be num;
  assume m <= SUC n [hyp];
  INTERS (IMAGE f (SUC n INSERT (m..n))) =
  f (SUC n) INTER INTERS (IMAGE f (m..n)) [sufficient] by ASM_REWRITE_TAC [IMAGE_CLAUSES; INTERS_INSERT];
qed by ASM_SIMP_TAC
  [NUMSEG_CLAUSES; ARITH_RULE `m <= SUC n ==> m <= SUC n`], hyp, sufficient;
|miz}));;

(* Helper: single complement intersected with originals *)
let INDEP_COMPL_SINGLE_INTER = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) m (idx:num->bool).
      indep_events_seq p B /\ FINITE idx /\ ~(idx = {}) /\ ~(m IN idx)
      ==> prob p ((prob_carrier p DIFF B m) INTER INTERS(IMAGE B idx)) =
          (&1 - prob p (B m)) * product idx (\j. prob p (B j))`,
   ("@binding:Probability/independence.ml:598:4:INDEP_COMPL_SINGLE_INTER:0", {miz|!(p:(A)prob_space) B m idx. (indep_events_seq p B /\ FINITE idx /\ ~(idx = {}) /\ ~(m IN idx)
==> prob p ((prob_carrier p DIFF B m) INTER INTERS (IMAGE B idx)) =
    (&1 - prob p (B m)) * product idx (\j. prob p (B j)))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  let m be num;
  let idx be num->bool;
  assume indep_events_seq p B /\ FINITE idx /\ ~(idx = {}) /\ ~(m IN idx) [hyp];
  indep_events_seq p B [part] by MESON_TAC, hyp;
  FINITE idx [part2] by MESON_TAC, hyp;
  ~(idx = {}) [part3] by MESON_TAC, hyp;
  ~(m IN idx) [part4] by MESON_TAC, hyp;
  now [sufficient]
    assume forall n. B n IN prob_events p [hyp2];
    assume forall S.
        FINITE S /\ ~(S = {})
        ==> prob p (INTERS (IMAGE B S)) = product S (\i. prob p (B i)) [hyp3];
    thus prob p ((prob_carrier p DIFF B m) INTER INTERS (IMAGE B idx)) =
    (&1 - prob p (B m)) * product idx (\j. prob p (B j))
    proof
      INTERS (IMAGE B idx) IN prob_events p [fact]
      proof
        IMAGE B idx SUBSET prob_events p /\
        COUNTABLE (IMAGE B idx) /\
        ~(IMAGE B idx = {}) [sufficient5]
        proof
          thus IMAGE B idx SUBSET prob_events p by (REWRITE_TAC [SUBSET; IN_IMAGE] THEN ASM_MESON_TAC []), part, part2, part3, part4, hyp2, hyp3;
          thus COUNTABLE (IMAGE B idx) /\ ~(IMAGE B idx = {}) by ASM_SIMP_TAC [FINITE_IMP_COUNTABLE; FINITE_IMAGE; IMAGE_EQ_EMPTY], part, part2, part3, part4, hyp2, hyp3;
        end;
      qed by MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS, sufficient5;
      (prob_carrier p DIFF B m) INTER INTERS (IMAGE B idx) =
      INTERS (IMAGE B idx) DIFF B m [first]
      proof
        INTERS (IMAGE B idx) SUBSET prob_carrier p [first2] by ASM_MESON_TAC [PROB_EVENT_SUBSET], part, part2, part3, part4, hyp2, hyp3, fact;
        INTERS (IMAGE B idx) SUBSET prob_carrier p
        ==> (prob_carrier p DIFF B m) INTER INTERS (IMAGE B idx) =
            INTERS (IMAGE B idx) DIFF B m [second] by SET_TAC [], part, part2, part3, part4, hyp2, hyp3, fact;
      qed by SUBGOAL_THEN
        `INTERS(IMAGE (B:num->A->bool) idx) SUBSET prob_carrier (p:A prob_space)`
        MP_TAC, part, part2, part3, part4, hyp2, hyp3, fact, first2, second;
      prob p (INTERS (IMAGE B idx) DIFF B m) =
      (&1 - prob p (B m)) * product idx (\j. prob p (B j)) [second2]
      proof
        INTERS (IMAGE B idx) INTER B m = INTERS (IMAGE B (m INSERT idx)) [first3] by (REWRITE_TAC [IMAGE_CLAUSES; INTERS_INSERT] THEN SET_TAC []), part, part2, part3, part4, hyp2, hyp3, fact;
        product idx (\i. prob p (B i)) -
        prob p (INTERS (IMAGE B (m INSERT idx))) =
        (&1 - prob p (B m)) * product idx (\j. prob p (B j)) [second3]
        proof
          prob p (INTERS (IMAGE B idx)) = product idx (\j. prob p (B j)) [first4]
          proof
            FINITE idx /\ ~(idx = {})
            ==> prob p (INTERS (IMAGE B idx)) = product idx (\i. prob p (B i)) [fact2] by SPEC `idx:num->bool`, hyp3;
            (FINITE idx /\ ~(idx = {})
             ==> prob p (INTERS (IMAGE B idx)) = product idx (\i. prob p (B i)))
            ==> prob p (INTERS (IMAGE B idx)) = product idx (\j. prob p (B j)) [sufficient3] by part, part2, part3, part4, hyp2, fact from ASM_REWRITE_TAC [];
          qed by MATCH_MP_TAC, sufficient3, fact2;
          product idx (\i. prob p (B i)) -
          prob p (INTERS (IMAGE B (m INSERT idx))) =
          (&1 - prob p (B m)) * product idx (\j. prob p (B j)) [second4]
          proof
            prob p (INTERS (IMAGE B (m INSERT idx))) =
            product (m INSERT idx) (\j. prob p (B j)) [first5]
            proof
              FINITE (m INSERT idx) /\ ~(m INSERT idx = {})
              ==> prob p (INTERS (IMAGE B (m INSERT idx))) =
                  product (m INSERT idx) (\i. prob p (B i)) [fact3] by SPEC `m INSERT (idx:num->bool)`, hyp3;
              (FINITE (m INSERT idx) /\ ~(m INSERT idx = {})
               ==> prob p (INTERS (IMAGE B (m INSERT idx))) =
                   product (m INSERT idx) (\i. prob p (B i)))
              ==> prob p (INTERS (IMAGE B (m INSERT idx))) =
                  product (m INSERT idx) (\j. prob p (B j)) [sufficient4] by ASM_SIMP_TAC [FINITE_INSERT; NOT_INSERT_EMPTY], part, part2, part3, part4, hyp2, fact;
            qed by MATCH_MP_TAC, sufficient4, fact3;
            product idx (\i. prob p (B i)) -
            product (m INSERT idx) (\j. prob p (B j)) =
            (&1 - prob p (B m)) * product idx (\j. prob p (B j)) [second5] by (ASM_SIMP_TAC [PRODUCT_CLAUSES] THEN REWRITE_TAC [REAL_SUB_RDISTRIB; REAL_MUL_LID]), part, part2, part3, part4, hyp2, hyp3, fact;
          qed by SUBGOAL_THEN
            `prob p (INTERS(IMAGE (B:num->A->bool) (m INSERT idx))) =
                product (m INSERT idx) (\j. prob p (B j))`
            SUBST1_TAC, part, part2, part3, part4, hyp2, hyp3, fact, first5, second5;
        qed by SUBGOAL_THEN
          `prob p (INTERS(IMAGE (B:num->A->bool) idx)) =
              product idx (\j. prob p (B j))`
          SUBST1_TAC, part, part2, part3, part4, hyp2, hyp3, fact, first4, second4;
        product idx (\i. prob p (B i)) -
        prob p (INTERS (IMAGE B idx) INTER B m) =
        (&1 - prob p (B m)) * product idx (\j. prob p (B j)) [sufficient2] by SUBGOAL_THEN
          `INTERS(IMAGE (B:num->A->bool) idx) INTER B m =
              INTERS(IMAGE B (m INSERT idx))`
          SUBST1_TAC, part, part2, part3, part4, hyp2, hyp3, fact, first3, second3;
      qed by ASM_SIMP_TAC [PROB_DIFF], part, part2, part3, part4, hyp2, hyp3, fact, sufficient2;
    qed by SUBGOAL_THEN
      `(prob_carrier p DIFF B m) INTER INTERS(IMAGE (B:num->A->bool) idx) =
          INTERS(IMAGE B idx) DIFF B m`
      SUBST1_TAC, part, part2, part3, part4, hyp2, hyp3, fact, first, second2;
  end;
qed by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq])), part, part2, part3, part4, sufficient;
|miz}));;

(* Simultaneous induction: main + helper with extra original events *)
let INDEP_COMPL_INTERS_NUMSEG_BOTH = Miz3_inline.prove
  (`!n.
     (!p:A prob_space (B:num->A->bool) m.
        indep_events_seq p B /\ m <= n
        ==> prob p (INTERS(IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
            product(m..n) (\i. &1 - prob p (B i))) /\
     (!p:A prob_space (B:num->A->bool) m (extra:num->bool).
        indep_events_seq p B /\ m <= n /\
        FINITE extra /\ ~(extra = {}) /\ (!j. j IN extra ==> n < j)
        ==> prob p (INTERS(IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                     INTERS(IMAGE B extra)) =
            product(m..n) (\i. &1 - prob p (B i)) *
            product extra (\j. prob p (B j)))`,
   ("@binding:Probability/independence.ml:650:4:INDEP_COMPL_INTERS_NUMSEG_BOTH:0", {miz|!n.
    (!(p :(A)prob_space) B m.
         indep_events_seq (p :(A)prob_space) B /\ m <= n
         ==> prob (p :(A)prob_space)
             (INTERS
             (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
             (m..n))) =
             product (m..n)
             (\i.
                  real_sub (real_of_num 1)
                  (prob (p :(A)prob_space) (B i)))) /\
    (!(p :(A)prob_space) B m extra.
         indep_events_seq (p :(A)prob_space) B /\
         m <= n /\
         FINITE extra /\
         ~(extra = {}) /\
         (!j. j IN extra ==> n < j)
         ==> prob (p :(A)prob_space)
             (INTERS
              (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
              (m..n)) INTER
              INTERS (IMAGE B extra)) =
             real_mul
             (product (m..n)
             (\i.
                  real_sub (real_of_num 1)
                  (prob (p :(A)prob_space) (B i))))
             (product extra (\j. prob (p :(A)prob_space) (B j)))) [1]
proof
  !m (p :(A)prob_space) B.
      m <= 0
      ==> indep_events_seq (p :(A)prob_space) B
      ==> prob (p :(A)prob_space)
          (INTERS
          (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i) (m..0))) =
          product (m..0)
          (\i.
               real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))) [2]
  proof
    let m be num;
    let p be (A)prob_space;
    let B be num->A->bool;
    assume m <= 0 [3];
    assume indep_events_seq p B [4];
    m = 0 [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),4,3;
    0 <= 0
    ==> prob p (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (0..0))) =
    product (0..0) (\i. real_sub (real_of_num 1) (prob p (B i))) [6]
    proof
      assume 0 <= 0 [7];
      (!S.
           FINITE S /\ ~(S = {})
           ==> prob p (INTERS (IMAGE B S)) =
               product S (\i. prob p (B i)))
      ==> (!n. B n IN prob_events p)
      ==> prob p (prob_carrier p DIFF B 0) =
          real_sub (real_of_num 1) (prob p (B 0)) [8]
      proof
        assume !S.
                   FINITE S /\ ~(S = {})
                   ==> prob p (INTERS (IMAGE B S)) =
                       product S (\i. prob p (B i)) [9];
        assume !n. B n IN prob_events p [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [PROB_COMPL]),4,7,10,9;
      prob p (prob_carrier p DIFF B 0) =
      real_sub (real_of_num 1) (prob p (B 0)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq]))),4,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [NUMSEG_SING; IMAGE_CLAUSES; INTERS_1; PRODUCT_SING_NUMSEG; PRODUCT_SING]),4,7,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "m = 0") SUBST_ALL_TAC),4,3,5,6;
  !(p :(A)prob_space) B m.
      indep_events_seq (p :(A)prob_space) B /\ m <= 0
      ==> prob (p :(A)prob_space)
          (INTERS
          (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i) (m..0))) =
          product (m..0)
          (\i.
               real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !m extra (p :(A)prob_space) B.
      (!j. j IN extra ==> 0 < j)
      ==> ~(extra = {})
      ==> FINITE extra
      ==> m <= 0
      ==> indep_events_seq (p :(A)prob_space) B
      ==> prob (p :(A)prob_space)
          (INTERS
           (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
           (m..0)) INTER
           INTERS (IMAGE B extra)) =
          real_mul
          (product (m..0)
          (\i.
               real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))))
          (product extra (\j. prob (p :(A)prob_space) (B j))) [13]
  proof
    let m be num;
    let extra be num->bool;
    let p be (A)prob_space;
    let B be num->A->bool;
    assume !j. j IN extra ==> 0 < j [14];
    assume ~(extra = {}) [15];
    assume FINITE extra [16];
    assume m <= 0 [17];
    assume indep_events_seq p B [18];
    m = 0 [19]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),18,17,16,15,14;
    (!j. j IN extra ==> 0 < j)
    ==> ~(extra = {})
    ==> FINITE extra
    ==> 0 <= 0
    ==> prob p
    (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (0..0)) INTER
    INTERS (IMAGE B extra)) =
    real_mul (product (0..0) (\i. real_sub (real_of_num 1) (prob p (B i))))
    (product extra (\j. prob p (B j))) [20]
    proof
      assume !j. j IN extra ==> 0 < j [21];
      assume ~(extra = {}) [22];
      assume FINITE extra [23];
      assume 0 <= 0 [24];
      0 IN extra ==> F [25]
      proof
        assume 0 IN extra [26];
        ~(0 < 0) [27]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),18,24,23,22,26;
        (0 IN extra ==> 0 < 0) ==> F [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),18,24,23,22,26,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "0")))),18,24,23,22,21,26,28;
      ~(0 IN extra) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),18,24,23,22,21,25;
      ~(0 IN extra) ==> ~(0 IN extra) [30]
      proof
        assume ~(0 IN extra) [31];
      qed by ACCEPT_TAC,31;
      indep_events_seq p B /\
      FINITE extra /\
      ~(extra = {}) /\
      ~(0 IN extra) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),18,24,23,22,21,29;
      prob p ((prob_carrier p DIFF B 0) INTER INTERS (IMAGE B extra)) =
      real_mul (real_sub (real_of_num 1) (prob p (B 0)))
      (product extra (\j. prob p (B j))) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDEP_COMPL_SINGLE_INTER),18,24,23,22,21,32;
      prob p ((prob_carrier p DIFF B 0) INTER INTERS (IMAGE B extra)) =
      real_mul
      (product {0} (\i. real_sub (real_of_num 1) (prob p (B i))))
      (product extra (\j. prob p (B j))) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRODUCT_SING_NUMSEG; PRODUCT_SING]),18,24,23,22,21,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMSEG_SING; IMAGE_CLAUSES; INTERS_1]),18,24,23,22,21,34;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m = 0") SUBST_ALL_TAC),18,17,16,15,14,19,20;
  !(p :(A)prob_space) B m extra.
      indep_events_seq (p :(A)prob_space) B /\
      m <= 0 /\
      FINITE extra /\
      ~(extra = {}) /\
      (!j. j IN extra ==> 0 < j)
      ==> prob (p :(A)prob_space)
          (INTERS
           (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
           (m..0)) INTER
           INTERS (IMAGE B extra)) =
          real_mul
          (product (m..0)
          (\i.
               real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))))
          (product extra (\j. prob (p :(A)prob_space) (B j))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),13;
  (!(p :(A)prob_space) B m.
       indep_events_seq (p :(A)prob_space) B /\ m <= 0
       ==> prob (p :(A)prob_space)
           (INTERS
           (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
           (m..0))) =
           product (m..0)
           (\i.
                real_sub (real_of_num 1)
                (prob (p :(A)prob_space) (B i)))) /\
  (!(p :(A)prob_space) B m extra.
       indep_events_seq (p :(A)prob_space) B /\
       m <= 0 /\
       FINITE extra /\
       ~(extra = {}) /\
       (!j. j IN extra ==> 0 < j)
       ==> prob (p :(A)prob_space)
           (INTERS
            (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
            (m..0)) INTER
            INTERS (IMAGE B extra)) =
           real_mul
           (product (m..0)
           (\i.
                real_sub (real_of_num 1)
                (prob (p :(A)prob_space) (B i))))
           (product extra (\j. prob (p :(A)prob_space) (B j)))) [36]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),12,35;
  !n.
      (!(p :(A)prob_space) B m.
           indep_events_seq (p :(A)prob_space) B /\ m <= n
           ==> prob (p :(A)prob_space)
               (INTERS
               (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
               (m..n))) =
               product (m..n)
               (\i.
                    real_sub (real_of_num 1)
                    (prob (p :(A)prob_space) (B i)))) /\
      (!(p :(A)prob_space) B m extra.
           indep_events_seq (p :(A)prob_space) B /\
           m <= n /\
           FINITE extra /\
           ~(extra = {}) /\
           (!j. j IN extra ==> n < j)
           ==> prob (p :(A)prob_space)
               (INTERS
                (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                (m..n)) INTER
                INTERS (IMAGE B extra)) =
               real_mul
               (product (m..n)
               (\i.
                    real_sub (real_of_num 1)
                    (prob (p :(A)prob_space) (B i))))
               (product extra (\j. prob (p :(A)prob_space) (B j))))
      ==> (!(p :(A)prob_space) B m.
               indep_events_seq (p :(A)prob_space) B /\ m <= SUC n
               ==> prob (p :(A)prob_space)
                   (INTERS
                   (IMAGE
                    (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                   (m..SUC n))) =
                   product (m..SUC n)
                   (\i.
                        real_sub (real_of_num 1)
                        (prob (p :(A)prob_space) (B i)))) /\
          (!(p :(A)prob_space) B m extra.
               indep_events_seq (p :(A)prob_space) B /\
               m <= SUC n /\
               FINITE extra /\
               ~(extra = {}) /\
               (!j. j IN extra ==> SUC n < j)
               ==> prob (p :(A)prob_space)
                   (INTERS
                    (IMAGE
                     (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                    (m..SUC n)) INTER
                    INTERS (IMAGE B extra)) =
                   real_mul
                   (product (m..SUC n)
                   (\i.
                        real_sub (real_of_num 1)
                        (prob (p :(A)prob_space) (B i))))
                   (product extra (\j. prob (p :(A)prob_space) (B j)))) [37]
  proof
    let n be num;
    assume (!(p :(A)prob_space) B m.
                indep_events_seq (p :(A)prob_space) B /\ m <= n
                ==> prob (p :(A)prob_space)
                    (INTERS
                    (IMAGE
                     (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                    (m..n))) =
                    product (m..n)
                    (\i.
                         real_sub (real_of_num 1)
                         (prob (p :(A)prob_space) (B i)))) /\
           (!(p :(A)prob_space) B m extra.
                indep_events_seq (p :(A)prob_space) B /\
                m <= n /\
                FINITE extra /\
                ~(extra = {}) /\
                (!j. j IN extra ==> n < j)
                ==> prob (p :(A)prob_space)
                    (INTERS
                     (IMAGE
                      (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                     (m..n)) INTER
                     INTERS (IMAGE B extra)) =
                    real_mul
                    (product (m..n)
                    (\i.
                         real_sub (real_of_num 1)
                         (prob (p :(A)prob_space) (B i))))
                    (product extra (\j. prob (p :(A)prob_space) (B j)))) [38];
    (!(p :(A)prob_space) B m extra.
    indep_events_seq (p :(A)prob_space) B /\
    m <= n /\
    FINITE extra /\
    ~(extra = {}) /\
    (!j. j IN extra ==> n < j)
    ==> prob (p :(A)prob_space)
    (INTERS
    (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i) (m..n)) INTER
    INTERS (IMAGE B extra)) =
    real_mul
    (product (m..n)
    (\i. real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))))
    (product extra (\j. prob (p :(A)prob_space) (B j))))
    ==> (!(p :(A)prob_space) B m.
    indep_events_seq (p :(A)prob_space) B /\ m <= n
    ==> prob (p :(A)prob_space)
       (INTERS
       (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i) (m..n))) =
       product (m..n)
       (\i. real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))))
    ==> (!(p :(A)prob_space) B m.
    indep_events_seq (p :(A)prob_space) B /\ m <= SUC n
    ==> prob (p :(A)prob_space)
       (INTERS
       (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
       (m..SUC n))) =
       product (m..SUC n)
       (\i. real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i)))) /\
    (!(p :(A)prob_space) B m extra.
    indep_events_seq (p :(A)prob_space) B /\
    m <= SUC n /\
    FINITE extra /\
    ~(extra = {}) /\
    (!j. j IN extra ==> SUC n < j)
    ==> prob (p :(A)prob_space)
       (INTERS
        (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
        (m..SUC n)) INTER
        INTERS (IMAGE B extra)) =
       real_mul
       (product (m..SUC n)
       (\i. real_sub (real_of_num 1) (prob (p :(A)prob_space) (B i))))
       (product extra (\j. prob (p :(A)prob_space) (B j)))) [39]
    proof
      assume !(p :(A)prob_space) B m extra.
                 indep_events_seq (p :(A)prob_space) B /\
                 m <= n /\
                 FINITE extra /\
                 ~(extra = {}) /\
                 (!j. j IN extra ==> n < j)
                 ==> prob (p :(A)prob_space)
                     (INTERS
                      (IMAGE
                       (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                      (m..n)) INTER
                      INTERS (IMAGE B extra)) =
                     real_mul
                     (product (m..n)
                     (\i.
                          real_sub (real_of_num 1)
                          (prob (p :(A)prob_space) (B i))))
                     (product extra
                     (\j. prob (p :(A)prob_space) (B j))) [40];
      assume !(p :(A)prob_space) B m.
                 indep_events_seq (p :(A)prob_space) B /\ m <= n
                 ==> prob (p :(A)prob_space)
                     (INTERS
                     (IMAGE
                      (\i. prob_carrier (p :(A)prob_space) DIFF B i)
                     (m..n))) =
                     product (m..n)
                     (\i.
                          real_sub (real_of_num 1)
                          (prob (p :(A)prob_space) (B i))) [41];
      !m (p :(A)prob_space) B.
          m <= SUC n
          ==> indep_events_seq (p :(A)prob_space) B
          ==> prob (p :(A)prob_space)
              (INTERS
              (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
              (m..SUC n))) =
              product (m..SUC n)
              (\i.
                   real_sub (real_of_num 1)
                   (prob (p :(A)prob_space) (B i))) [42]
      proof
        let m be num;
        let p be (A)prob_space;
        let B be num->A->bool;
        assume m <= SUC n [43];
        assume indep_events_seq p B [44];
        m = SUC n
        ==> prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n))) =
            product (m..SUC n)
            (\i. real_sub (real_of_num 1) (prob p (B i))) [45]
        proof
          assume m = SUC n [46];
          (!S.
               FINITE S /\ ~(S = {})
               ==> prob p (INTERS (IMAGE B S)) =
                   product S (\i. prob p (B i)))
          ==> (!n. B n IN prob_events p)
          ==> prob p (prob_carrier p DIFF B (SUC n)) =
              real_sub (real_of_num 1) (prob p (B (SUC n))) [47]
          proof
            assume !S.
                       FINITE S /\ ~(S = {})
                       ==> prob p (INTERS (IMAGE B S)) =
                           product S (\i. prob p (B i)) [48];
            assume !n. B n IN prob_events p [49];
          qed
            by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_COMPL]),41,40,44,43,46,49,48;
          prob p (prob_carrier p DIFF B (SUC n)) =
          real_sub (real_of_num 1) (prob p (B (SUC n))) [50]
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq]))),41,40,44,43,46,47;
        qed
          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [NUMSEG_SING; IMAGE_CLAUSES; INTERS_1; PRODUCT_SING_NUMSEG; PRODUCT_SING]),41,40,44,43,46,50;
        ~(m = SUC n)
        ==> prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n))) =
            product (m..SUC n)
            (\i. real_sub (real_of_num 1) (prob p (B i))) [51]
        proof
          assume ~(m = SUC n) [52];
          m <= n [53]
            by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""] (ASM_ARITH_TAC),41,40,44,43,52;
          m <= n
          ==> prob p
              (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n))) =
              product (m..SUC n)
              (\i. real_sub (real_of_num 1) (prob p (B i))) [54]
          proof
            assume m <= n [55];
            (!S.
                 FINITE S /\ ~(S = {})
                 ==> prob p (INTERS (IMAGE B S)) =
                     product S (\i. prob p (B i)))
            ==> (!n. B n IN prob_events p)
            ==> prob p
                (INTERS
                (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n))) =
                product (m..SUC n)
                (\i. real_sub (real_of_num 1) (prob p (B i))) [56]
            proof
              assume !S.
                         FINITE S /\ ~(S = {})
                         ==> prob p (INTERS (IMAGE B S)) =
                             product S (\i. prob p (B i)) [57];
              assume !n. B n IN prob_events p [58];
              !D_n.
                  INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) =
                  D_n
                  ==> prob p
                      ((prob_carrier p DIFF B (SUC n)) INTER D_n) =
                      product (m..SUC n)
                      (\i. real_sub (real_of_num 1) (prob p (B i))) [59]
              proof
                let D_n be A->bool;
                assume INTERS
                       (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) =
                       D_n [60];
                !x.
                    (?x'.
                         x = prob_carrier p DIFF B x' /\
                         m <= x' /\
                         x' <= n)
                    ==> x IN prob_events p [61]
                  by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_COMPL_IN_EVENTS]),41,40,44,43,52,55,58,57,60;
                IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
                prob_events p [62]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_NUMSEG]),41,40,44,43,52,55,58,57,60,61;
                COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
                ~(IMAGE (\i. prob_carrier p DIFF B i) (m..n) = {}) [63] by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [FINITE_IMAGE;
  FINITE_NUMSEG;
  IMAGE_EQ_EMPTY;
  FINITE_IMP_COUNTABLE;
  NUMSEG_EMPTY;
  NOT_LT;
  LE_REFL]),41,40,44,43,52,55,58,57,60;
                IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
                prob_events p /\
                COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
                ~(IMAGE (\i. prob_carrier p DIFF B i) (m..n) = {}) [64]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),41,40,44,43,52,55,58,57,60,62,63;
                INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) IN
                prob_events p [65]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS),41,40,44,43,52,55,58,57,60,64;
                D_n IN prob_events p [66]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,44,43,52,55,58,57,60,65;
                D_n IN prob_events p
                ==> prob p ((prob_carrier p DIFF B (SUC n)) INTER D_n) =
                    product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [67]
                proof
                  assume D_n IN prob_events p [68];
                  D_n SUBSET prob_carrier p [69]
                    by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_EVENT_SUBSET]),41,40,44,43,52,55,58,57,60,68;
                  D_n SUBSET prob_carrier p
                  ==> prob p
                      ((prob_carrier p DIFF B (SUC n)) INTER D_n) =
                      product (m..SUC n)
                      (\i. real_sub (real_of_num 1) (prob p (B i))) [70]
                  proof
                    assume D_n SUBSET prob_carrier p [71];
                    (prob_carrier p DIFF B (SUC n)) INTER D_n =
                    D_n DIFF B (SUC n) [72]
                      by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),41,40,44,43,52,55,58,57,60,68,71;
                    (indep_events_seq p B /\ m <= n
                     ==> prob p
                         (INTERS
                         (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
                         product (m..n)
                         (\i. real_sub (real_of_num 1) (prob p (B i))))
                    ==> prob p
                        (INTERS
                        (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
                        product (m..n)
                        (\i. real_sub (real_of_num 1) (prob p (B i))) [73]
                      by MIZ3_HOL_CONTEXT ["IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),40,44,43,52,55,58,57,60,68,71;
                    prob p
                    (INTERS
                    (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
                    product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [74] by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "IH1"
  ((o) MP_TAC
     (SPECL
        [parse_term "p:A prob_space";
        parse_term "B:num->A->bool";
        parse_term "m:num"]))),41,40,44,43,52,55,58,57,60,68,71,73;
                    prob p D_n =
                    product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [75]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,44,43,52,55,58,57,60,68,71,74;
                    INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                    B (SUC n) =
                    INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                    INTERS (IMAGE B {SUC n}) [76]
                      by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IMAGE_CLAUSES; INTERS_1]),41,40,44,43,52,55,58,57,60,68,71;
                    D_n INTER B (SUC n) =
                    INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                    INTERS (IMAGE B {SUC n}) [77]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,44,43,52,55,58,57,60,68,71,76;
                    !j. j = SUC n ==> n < j [78]
                    proof
                      let j be num;
                      assume j = SUC n [79];
                    qed
                      by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),41,44,43,52,55,58,57,60,68,71,79;
                    prob p (D_n INTER INTERS (IMAGE B {SUC n})) =
                    real_mul
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (product {SUC n} (\j. prob p (B j)))
                    ==> prob p (D_n INTER INTERS (IMAGE B {SUC n})) =
                        real_mul
                        (product (m..n)
                        (\i. real_sub (real_of_num 1) (prob p (B i))))
                        (prob p (B (SUC n))) [80]
                      by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (DISCH_THEN (fun th -> REWRITE_TAC [th; PRODUCT_SING])),41,44,43,52,55,58,57,60,68,71;
                    ((!j. j = SUC n ==> n < j)
                     ==> prob p (D_n INTER INTERS (IMAGE B {SUC n})) =
                         real_mul
                         (product (m..n)
                         (\i. real_sub (real_of_num 1) (prob p (B i))))
                         (product {SUC n} (\j. prob p (B j))))
                    ==> prob p (D_n INTER INTERS (IMAGE B {SUC n})) =
                        real_mul
                        (product (m..n)
                        (\i. real_sub (real_of_num 1) (prob p (B i))))
                        (prob p (B (SUC n))) [81]
                      by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),41,44,43,52,55,58,57,60,68,71,78,80;
                    (indep_events_seq p B /\
                     m <= n /\
                     FINITE {SUC n} /\
                     ~({SUC n} = {}) /\
                     (!j. j IN {SUC n} ==> n < j)
                     ==> prob p
                         (INTERS
                          (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                          INTERS (IMAGE B {SUC n})) =
                         real_mul
                         (product (m..n)
                         (\i. real_sub (real_of_num 1) (prob p (B i))))
                         (product {SUC n} (\j. prob p (B j))))
                    ==> prob p
                        (INTERS
                         (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                         INTERS (IMAGE B {SUC n})) =
                        real_mul
                        (product (m..n)
                        (\i. real_sub (real_of_num 1) (prob p (B i))))
                        (prob p (B (SUC n))) [82]
                      by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_SING; NOT_INSERT_EMPTY; IN_SING]),41,44,43,52,55,58,57,60,68,71,81;
                    prob p
                    (INTERS
                     (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                     INTERS (IMAGE B {SUC n})) =
                    real_mul
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (prob p (B (SUC n))) [83] by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "IH2"
  ((o) MP_TAC
     (SPECL
        [parse_term "p:A prob_space";
        parse_term "B:num->A->bool";
        parse_term "m:num";
        parse_term "{SUC n}"]))),41,40,44,43,52,55,58,57,60,68,71,82;
                    prob p (D_n INTER B (SUC n)) =
                    real_mul
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (prob p (B (SUC n))) [84] by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "D_n INTER (B:num->A->bool)(SUC n) =\n          INTERS(IMAGE (\\i. prob_carrier (p:A prob_space) DIFF B i) (m..n)) INTER\n          INTERS(IMAGE B {SUC n})")
  SUBST1_TAC),41,40,44,43,52,55,58,57,60,68,71,77,83;
                    real_sub
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (real_mul
                     (product (m..n)
                     (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (prob p (B (SUC n)))) =
                    real_mul
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (real_sub (real_of_num 1) (prob p (B (SUC n)))) [85]
                      by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),41,40,44,43,52,55,58,57,60,68,71,43;
                    real_sub
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (real_mul
                     (product (m..n)
                     (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (prob p (B (SUC n)))) =
                    product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [86]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRODUCT_CLAUSES_NUMSEG]),41,40,44,43,52,55,58,57,60,68,71,43,85;
                    real_sub
                    (product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (prob p (D_n INTER B (SUC n))) =
                    product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [87] by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) (D_n INTER B(SUC n)) =\n         product(m..n) (\\i. &1 - prob p (B i)) * prob p (B(SUC n))")
  SUBST1_TAC),41,40,44,43,52,55,58,57,60,68,71,84,86;
                    real_sub (prob p D_n)
                    (prob p (D_n INTER B (SUC n))) =
                    product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [88] by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) D_n =\n         product(m..n) (\\i. &1 - prob p (B i))")
  SUBST1_TAC),41,40,44,43,52,55,58,57,60,68,71,75,87;
                    prob p (D_n DIFF B (SUC n)) =
                    product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))) [89]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PROB_DIFF]),41,40,44,43,52,55,58,57,60,68,71,88;
                  qed by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(prob_carrier (p:A prob_space) DIFF B(SUC n)) INTER D_n =\n         D_n DIFF B(SUC n)")
  SUBST1_TAC),41,40,44,43,52,55,58,57,60,68,71,72,89;
                qed by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "D_n SUBSET prob_carrier (p:A prob_space)")
  ASSUME_TAC),41,40,44,43,52,55,58,57,60,68,69,70;
              qed
                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "D_n IN prob_events (p:A prob_space)") ASSUME_TAC),41,40,44,43,52,55,58,57,60,66,67;
              prob p
              ((prob_carrier p DIFF B (SUC n)) INTER
               INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
              product (m..SUC n)
              (\i. real_sub (real_of_num 1) (prob p (B i))) [90]
                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "D_n = INTERS(IMAGE (\\i. prob_carrier (p:A prob_space) DIFF B i) (m..n))")),41,40,44,43,52,55,58,57,59;
            qed
              by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERS_IMAGE_NUMSEG_SUC]),41,40,44,43,52,55,58,57,90;
          qed
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq]))),41,40,44,43,52,55,56;
        qed
          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m <= n:num") ASSUME_TAC),41,40,44,43,52,53,54;
      qed
        by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = SUC n")),41,40,44,43,45,51;
      !(p :(A)prob_space) B m.
          indep_events_seq (p :(A)prob_space) B /\ m <= SUC n
          ==> prob (p :(A)prob_space)
              (INTERS
              (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
              (m..SUC n))) =
              product (m..SUC n)
              (\i.
                   real_sub (real_of_num 1)
                   (prob (p :(A)prob_space) (B i))) [91]
        by MIZ3_HOL_BRANCHES ["IH1"; "IH2"] 1 (REPEAT STRIP_TAC),41,40,42;
      !m extra (p :(A)prob_space) B.
          (!j. j IN extra ==> SUC n < j)
          ==> ~(extra = {})
          ==> FINITE extra
          ==> m <= SUC n
          ==> indep_events_seq (p :(A)prob_space) B
          ==> prob (p :(A)prob_space)
              (INTERS
               (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
               (m..SUC n)) INTER
               INTERS (IMAGE B extra)) =
              real_mul
              (product (m..SUC n)
              (\i.
                   real_sub (real_of_num 1)
                   (prob (p :(A)prob_space) (B i))))
              (product extra (\j. prob (p :(A)prob_space) (B j))) [92]
      proof
        let m be num;
        let extra be num->bool;
        let p be (A)prob_space;
        let B be num->A->bool;
        assume !j. j IN extra ==> SUC n < j [93];
        assume ~(extra = {}) [94];
        assume FINITE extra [95];
        assume m <= SUC n [96];
        assume indep_events_seq p B [97];
        m = SUC n
        ==> prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n)) INTER
             INTERS (IMAGE B extra)) =
            real_mul
            (product (m..SUC n)
            (\i. real_sub (real_of_num 1) (prob p (B i))))
            (product extra (\j. prob p (B j))) [98]
        proof
          assume m = SUC n [99];
          SUC n IN extra ==> F [100]
          proof
            assume SUC n IN extra [101];
            ~(SUC n < SUC n) [102]
              by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] (ARITH_TAC),41,40,97,96,95,94,99,101;
            (SUC n IN extra ==> SUC n < SUC n) ==> F [103]
              by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,97,96,95,94,99,101,102;
          qed
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC n")))),41,40,97,96,95,94,93,99,101,103;
          ~(SUC n IN extra) [104]
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),41,40,97,96,95,94,93,99,100;
          ~(SUC n IN extra) ==> ~(SUC n IN extra) [105]
          proof
            assume ~(SUC n IN extra) [106];
          qed by ACCEPT_TAC,106;
          indep_events_seq p B /\
          FINITE extra /\
          ~(extra = {}) /\
          ~(SUC n IN extra) [107]
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,97,96,95,94,93,99,104;
          prob p
          ((prob_carrier p DIFF B (SUC n)) INTER
           INTERS (IMAGE B extra)) =
          real_mul (real_sub (real_of_num 1) (prob p (B (SUC n))))
          (product extra (\j. prob p (B j))) [108]
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDEP_COMPL_SINGLE_INTER),41,40,97,96,95,94,93,99,107;
        qed
          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [NUMSEG_SING; IMAGE_CLAUSES; INTERS_1; PRODUCT_SING_NUMSEG; PRODUCT_SING]),41,40,97,96,95,94,93,99,108;
        ~(m = SUC n)
        ==> prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n)) INTER
             INTERS (IMAGE B extra)) =
            real_mul
            (product (m..SUC n)
            (\i. real_sub (real_of_num 1) (prob p (B i))))
            (product extra (\j. prob p (B j))) [109]
        proof
          assume ~(m = SUC n) [110];
          m <= n [111]
            by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),41,40,97,96,95,94,93,110;
          m <= n
          ==> prob p
              (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n)) INTER
               INTERS (IMAGE B extra)) =
              real_mul
              (product (m..SUC n)
              (\i. real_sub (real_of_num 1) (prob p (B i))))
              (product extra (\j. prob p (B j))) [112]
          proof
            assume m <= n [113];
            (!S.
                 FINITE S /\ ~(S = {})
                 ==> prob p (INTERS (IMAGE B S)) =
                     product S (\i. prob p (B i)))
            ==> (!n. B n IN prob_events p)
            ==> prob p
                (INTERS
                 (IMAGE (\i. prob_carrier p DIFF B i) (m..SUC n)) INTER
                 INTERS (IMAGE B extra)) =
                real_mul
                (product (m..SUC n)
                (\i. real_sub (real_of_num 1) (prob p (B i))))
                (product extra (\j. prob p (B j))) [114]
            proof
              assume !S.
                         FINITE S /\ ~(S = {})
                         ==> prob p (INTERS (IMAGE B S)) =
                             product S (\i. prob p (B i)) [115];
              assume !n. B n IN prob_events p [116];
              !D_n.
                  INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) =
                  D_n
                  ==> prob p
                      (((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                       INTERS (IMAGE B extra)) =
                      real_mul
                      (product (m..SUC n)
                      (\i. real_sub (real_of_num 1) (prob p (B i))))
                      (product extra (\j. prob p (B j))) [117]
              proof
                let D_n be A->bool;
                assume INTERS
                       (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) =
                       D_n [118];
                !x.
                    (?x'.
                         x = prob_carrier p DIFF B x' /\
                         m <= x' /\
                         x' <= n)
                    ==> x IN prob_events p [119]
                  by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_COMPL_IN_EVENTS]),41,40,97,96,95,94,93,110,113,116,115,118;
                IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
                prob_events p [120]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE; IN_NUMSEG]),41,40,97,96,95,94,93,110,113,116,115,118,119;
                COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
                ~(IMAGE (\i. prob_carrier p DIFF B i) (m..n) = {}) [121] by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [FINITE_IMAGE;
  FINITE_NUMSEG;
  IMAGE_EQ_EMPTY;
  FINITE_IMP_COUNTABLE;
  NUMSEG_EMPTY;
  NOT_LT;
  LE_REFL]),41,40,97,96,95,94,93,110,113,116,115,118;
                IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
                prob_events p /\
                COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
                ~(IMAGE (\i. prob_carrier p DIFF B i) (m..n) = {}) [122]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),41,40,97,96,95,94,93,110,113,116,115,118,120,121;
                INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) IN
                prob_events p [123]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS),41,40,97,96,95,94,93,110,113,116,115,118,122;
                D_n IN prob_events p [124]
                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,97,96,95,94,93,110,113,116,115,118,123;
                D_n IN prob_events p
                ==> prob p
                    (((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                     INTERS (IMAGE B extra)) =
                    real_mul
                    (product (m..SUC n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
                    (product extra (\j. prob p (B j))) [125]
                proof
                  assume D_n IN prob_events p [126];
                  D_n SUBSET prob_carrier p [127]
                    by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_EVENT_SUBSET]),41,40,97,96,95,94,93,110,113,116,115,118,126;
                  D_n SUBSET prob_carrier p
                  ==> prob p
                      (((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                       INTERS (IMAGE B extra)) =
                      real_mul
                      (product (m..SUC n)
                      (\i. real_sub (real_of_num 1) (prob p (B i))))
                      (product extra (\j. prob p (B j))) [128]
                  proof
                    assume D_n SUBSET prob_carrier p [129];
                    !x.
                        (?x'. x = B x' /\ x' IN extra)
                        ==> x IN prob_events p [130]
                      by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),41,40,97,96,95,94,93,110,113,116,115,118,126,129;
                    IMAGE B extra SUBSET prob_events p [131]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,130;
                    COUNTABLE (IMAGE B extra) /\ ~(IMAGE B extra = {}) [132]
                      by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [FINITE_IMP_COUNTABLE; FINITE_IMAGE; IMAGE_EQ_EMPTY]),41,40,97,96,95,94,93,110,113,116,115,118,126,129;
                    IMAGE B extra SUBSET prob_events p /\
                    COUNTABLE (IMAGE B extra) /\
                    ~(IMAGE B extra = {}) [133]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,131,132;
                    INTERS (IMAGE B extra) IN prob_events p [134]
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS),41,40,97,96,95,94,93,110,113,116,115,118,126,129,133;
                    INTERS (IMAGE B extra) IN prob_events p
                    ==> prob p
                        (((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                         INTERS (IMAGE B extra)) =
                        real_mul
                        (product (m..SUC n)
                        (\i. real_sub (real_of_num 1) (prob p (B i))))
                        (product extra (\j. prob p (B j))) [135]
                    proof
                      assume INTERS (IMAGE B extra) IN prob_events p [136];
                      !E.
                          D_n INTER INTERS (IMAGE B extra) = E
                          ==> prob p
                              (((prob_carrier p DIFF B (SUC n)) INTER
                                D_n) INTER
                               INTERS (IMAGE B extra)) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [137]
                      proof
                        let E be A->bool;
                        assume D_n INTER INTERS (IMAGE B extra) = E [138];
                        D_n INTER INTERS (IMAGE B extra) IN
                        prob_events p [139]
                          by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138;
                        E IN prob_events p [140]
                          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "E"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,139;
                        E IN prob_events p
                        ==> prob p
                            (((prob_carrier p DIFF B (SUC n)) INTER
                              D_n) INTER
                             INTERS (IMAGE B extra)) =
                            real_mul
                            (product (m..SUC n)
                            (\i.
                                 real_sub (real_of_num 1)
                                 (prob p (B i))))
                            (product extra (\j. prob p (B j))) [141]
                        proof
                          assume E IN prob_events p [142];
                          E SUBSET prob_carrier p [143]
                            by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PROB_EVENT_SUBSET]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142;
                          E SUBSET prob_carrier p
                          ==> prob p
                              (((prob_carrier p DIFF B (SUC n)) INTER
                                D_n) INTER
                               INTERS (IMAGE B extra)) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [144]
                          proof
                            assume E SUBSET prob_carrier p [145];
                            ((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                            INTERS (IMAGE B extra) =
                            D_n INTER INTERS (IMAGE B extra) DIFF
                            B (SUC n) [146]
                              by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145;
                            ((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                            INTERS (IMAGE B extra) =
                            E DIFF B (SUC n) [147]
                              by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "E"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,146;
                            ((prob_carrier p DIFF B (SUC n)) INTER D_n) INTER
                            INTERS (IMAGE B extra) =
                            E DIFF B (SUC n)
                            ==> prob p
                                (((prob_carrier p DIFF B (SUC n)) INTER
                                  D_n) INTER
                                 INTERS (IMAGE B extra)) =
                                real_mul
                                (product (m..SUC n)
                                (\i.
                                     real_sub (real_of_num 1)
                                     (prob p (B i))))
                                (product extra (\j. prob p (B j))) [148]
                            proof
                              assume ((prob_carrier p DIFF B (SUC n)) INTER
                                      D_n) INTER
                                     INTERS (IMAGE B extra) =
                                     E DIFF B (SUC n) [149];
                              !j. j IN extra ==> n < j [150]
                                by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "SUC n < j ==> n < j")]),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149;
                              prob p E =
                              real_mul
                              (product (m..n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j)))
                              ==> prob p E =
                                  real_mul
                                  (product (m..n)
                                  (\i.
                                       real_sub (real_of_num 1)
                                       (prob p (B i))))
                                  (product extra (\j. prob p (B j))) [151]
                                by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149;
                              ((!j. j IN extra ==> n < j)
                               ==> prob p E =
                                   real_mul
                                   (product (m..n)
                                   (\i.
                                        real_sub (real_of_num 1)
                                        (prob p (B i))))
                                   (product extra (\j. prob p (B j))))
                              ==> prob p E =
                                  real_mul
                                  (product (m..n)
                                  (\i.
                                       real_sub (real_of_num 1)
                                       (prob p (B i))))
                                  (product extra (\j. prob p (B j))) [152]
                                by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,150,151;
                              (indep_events_seq p B /\
                               m <= n /\
                               FINITE extra /\
                               ~(extra = {}) /\
                               (!j. j IN extra ==> n < j)
                               ==> prob p
                                   (INTERS
                                    (IMAGE
                                     (\i. prob_carrier p DIFF B i)
                                    (m..n)) INTER
                                    INTERS (IMAGE B extra)) =
                                   real_mul
                                   (product (m..n)
                                   (\i.
                                        real_sub (real_of_num 1)
                                        (prob p (B i))))
                                   (product extra (\j. prob p (B j))))
                              ==> prob p
                                  (INTERS
                                   (IMAGE (\i. prob_carrier p DIFF B i)
                                   (m..n)) INTER
                                   INTERS (IMAGE B extra)) =
                                  real_mul
                                  (product (m..n)
                                  (\i.
                                       real_sub (real_of_num 1)
                                       (prob p (B i))))
                                  (product extra (\j. prob p (B j))) [153]
                                by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,152;
                              prob p
                              (INTERS
                               (IMAGE (\i. prob_carrier p DIFF B i)
                               (m..n)) INTER
                               INTERS (IMAGE B extra)) =
                              real_mul
                              (product (m..n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [154]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "IH2"
  ((o) MP_TAC
     (SPECL
        [parse_term "p:A prob_space";
        parse_term "B:num->A->bool";
        parse_term "m:num";
        parse_term "extra:num->bool"]))),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,153;
                              prob p (D_n INTER INTERS (IMAGE B extra)) =
                              real_mul
                              (product (m..n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [155]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,154;
                              prob p E =
                              real_mul
                              (product (m..n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [156]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "E"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,155;
                              (INTERS
                               (IMAGE (\i. prob_carrier p DIFF B i)
                               (m..n)) INTER
                               INTERS (IMAGE B extra)) INTER
                              B (SUC n) =
                              INTERS
                              (IMAGE (\i. prob_carrier p DIFF B i)
                              (m..n)) INTER
                              B (SUC n) INTER
                              INTERS (IMAGE B extra) [157]
                                by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149;
                              (INTERS
                               (IMAGE (\i. prob_carrier p DIFF B i)
                               (m..n)) INTER
                               INTERS (IMAGE B extra)) INTER
                              B (SUC n) =
                              INTERS
                              (IMAGE (\i. prob_carrier p DIFF B i)
                              (m..n)) INTER
                              INTERS (IMAGE B (SUC n INSERT extra)) [158]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; INTERS_INSERT]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,157;
                              (D_n INTER INTERS (IMAGE B extra)) INTER
                              B (SUC n) =
                              INTERS
                              (IMAGE (\i. prob_carrier p DIFF B i)
                              (m..n)) INTER
                              INTERS (IMAGE B (SUC n INSERT extra)) [159]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "D_n"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,158;
                              E INTER B (SUC n) =
                              INTERS
                              (IMAGE (\i. prob_carrier p DIFF B i)
                              (m..n)) INTER
                              INTERS (IMAGE B (SUC n INSERT extra)) [160]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "E"),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,159;
                              E INTER B (SUC n) =
                              INTERS
                              (IMAGE (\i. prob_carrier p DIFF B i)
                              (m..n)) INTER
                              INTERS (IMAGE B (SUC n INSERT extra))
                              ==> prob p (E INTER B (SUC n)) =
                                  real_mul
                                  (product (m..n)
                                  (\i.
                                       real_sub (real_of_num 1)
                                       (prob p (B i))))
                                  (product (SUC n INSERT extra)
                                  (\j. prob p (B j))) [161]
                              proof
                                assume E INTER B (SUC n) =
                                       INTERS
                                       (IMAGE
                                        (\i. prob_carrier p DIFF B i)
                                       (m..n)) INTER
                                       INTERS
                                       (IMAGE B (SUC n INSERT extra)) [162];
                                !j. j = SUC n \/ j IN extra ==> n < j [163]
                                  by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "SUC n < j ==> n < j");
  ARITH_RULE (parse_term "n < SUC n")]),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162;
                                !j. j IN SUC n INSERT extra ==> n < j [164]
                                  by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT]),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162,163;
                                prob p
                                (D_n INTER
                                 INTERS (IMAGE B (SUC n INSERT extra))) =
                                real_mul
                                (product (m..n)
                                (\i.
                                     real_sub (real_of_num 1)
                                     (prob p (B i))))
                                (product (SUC n INSERT extra)
                                (\j. prob p (B j)))
                                ==> prob p
                                    (D_n INTER
                                     INTERS
                                     (IMAGE B (SUC n INSERT extra))) =
                                    real_mul
                                    (product (m..n)
                                    (\i.
                                         real_sub (real_of_num 1)
                                         (prob p (B i))))
                                    (product (SUC n INSERT extra)
                                    (\j. prob p (B j))) [165]
                                  by MIZ3_HOL_CONTEXT ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162;
                                ((!j.
                                      j IN SUC n INSERT extra ==> n < j)
                                 ==> prob p
                                     (D_n INTER
                                      INTERS
                                      (IMAGE B (SUC n INSERT extra))) =
                                     real_mul
                                     (product (m..n)
                                     (\i.
                                          real_sub (real_of_num 1)
                                          (prob p (B i))))
                                     (product (SUC n INSERT extra)
                                     (\j. prob p (B j))))
                                ==> prob p
                                    (D_n INTER
                                     INTERS
                                     (IMAGE B (SUC n INSERT extra))) =
                                    real_mul
                                    (product (m..n)
                                    (\i.
                                         real_sub (real_of_num 1)
                                         (prob p (B i))))
                                    (product (SUC n INSERT extra)
                                    (\j. prob p (B j))) [166]
                                  by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162,164,165;
                                (indep_events_seq p B /\
                                 m <= n /\
                                 FINITE (SUC n INSERT extra) /\
                                 ~(SUC n INSERT extra = {}) /\
                                 (!j.
                                      j IN SUC n INSERT extra ==> n < j)
                                 ==> prob p
                                     (INTERS
                                      (IMAGE
                                       (\i. prob_carrier p DIFF B i)
                                      (m..n)) INTER
                                      INTERS
                                      (IMAGE B (SUC n INSERT extra))) =
                                     real_mul
                                     (product (m..n)
                                     (\i.
                                          real_sub (real_of_num 1)
                                          (prob p (B i))))
                                     (product (SUC n INSERT extra)
                                     (\j. prob p (B j))))
                                ==> prob p
                                    (D_n INTER
                                     INTERS
                                     (IMAGE B (SUC n INSERT extra))) =
                                    real_mul
                                    (product (m..n)
                                    (\i.
                                         real_sub (real_of_num 1)
                                         (prob p (B i))))
                                    (product (SUC n INSERT extra)
                                    (\j. prob p (B j))) [167]
                                  by MIZ3_HOL_BRANCHES ["IH1"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_INSERT; NOT_INSERT_EMPTY]),41,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162,166;
                                prob p
                                (D_n INTER
                                 INTERS (IMAGE B (SUC n INSERT extra))) =
                                real_mul
                                (product (m..n)
                                (\i.
                                     real_sub (real_of_num 1)
                                     (prob p (B i))))
                                (product (SUC n INSERT extra)
                                (\j. prob p (B j))) [168]
                                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "IH2"
  ((o) MP_TAC
     (SPECL
        [parse_term "p:A prob_space";
        parse_term "B:num->A->bool";
        parse_term "m:num";
        parse_term "SUC n INSERT (extra:num->bool)"]))),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162,167;
                              qed
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,162,168;
                              prob p (E INTER B (SUC n)) =
                              real_mul
                              (product (m..n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product (SUC n INSERT extra)
                              (\j. prob p (B j))) [169]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "E INTER (B:num->A->bool)(SUC n) =\n          INTERS(IMAGE (\\i. prob_carrier (p:A prob_space) DIFF B i) (m..n)) INTER\n          INTERS(IMAGE B (SUC n INSERT extra))")
  ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,160,161;
                              ~(SUC n IN extra) [170]
                                by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(SUC n < SUC n)")]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149;
                              ~(SUC n IN extra)
                              ==> real_sub
                                  (real_mul
                                   (product (m..n)
                                   (\i.
                                        real_sub (real_of_num 1)
                                        (prob p (B i))))
                                  (product extra (\j. prob p (B j))))
                                  (real_mul
                                   (product (m..n)
                                   (\i.
                                        real_sub (real_of_num 1)
                                        (prob p (B i))))
                                  (product (SUC n INSERT extra)
                                  (\j. prob p (B j)))) =
                                  real_mul
                                  (product (m..SUC n)
                                  (\i.
                                       real_sub (real_of_num 1)
                                       (prob p (B i))))
                                  (product extra (\j. prob p (B j))) [171]
                              proof
                                assume ~(SUC n IN extra) [172];
                                real_sub
                                (real_mul
                                 (product (m..n)
                                 (\i.
                                      real_sub (real_of_num 1)
                                      (prob p (B i))))
                                (product extra (\j. prob p (B j))))
                                (real_mul
                                 (product (m..n)
                                 (\i.
                                      real_sub (real_of_num 1)
                                      (prob p (B i))))
                                (real_mul (prob p (B (SUC n)))
                                (product extra (\j. prob p (B j))))) =
                                real_mul
                                (real_mul
                                 (product (m..n)
                                 (\i.
                                      real_sub (real_of_num 1)
                                      (prob p (B i))))
                                (real_sub (real_of_num 1)
                                (prob p (B (SUC n)))))
                                (product extra (\j. prob p (B j))) [173]
                                  by MIZ3_HOL_CONTEXT ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,172,96;
                                real_sub
                                (real_mul
                                 (product (m..n)
                                 (\i.
                                      real_sub (real_of_num 1)
                                      (prob p (B i))))
                                (product extra (\j. prob p (B j))))
                                (real_mul
                                 (product (m..n)
                                 (\i.
                                      real_sub (real_of_num 1)
                                      (prob p (B i))))
                                (real_mul (prob p (B (SUC n)))
                                (product extra (\j. prob p (B j))))) =
                                real_mul
                                (product (m..SUC n)
                                (\i.
                                     real_sub (real_of_num 1)
                                     (prob p (B i))))
                                (product extra (\j. prob p (B j))) [174]
                                  by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRODUCT_CLAUSES_NUMSEG]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,172,96,173;
                              qed
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PRODUCT_CLAUSES]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,172,174;
                              real_sub
                              (real_mul
                               (product (m..n)
                               (\i.
                                    real_sub (real_of_num 1)
                                    (prob p (B i))))
                              (product extra (\j. prob p (B j))))
                              (real_mul
                               (product (m..n)
                               (\i.
                                    real_sub (real_of_num 1)
                                    (prob p (B i))))
                              (product (SUC n INSERT extra)
                              (\j. prob p (B j)))) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [175]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(SUC n IN extra)") ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,170,171;
                              real_sub
                              (real_mul
                               (product (m..n)
                               (\i.
                                    real_sub (real_of_num 1)
                                    (prob p (B i))))
                              (product extra (\j. prob p (B j))))
                              (prob p (E INTER B (SUC n))) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [176]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) (E INTER B(SUC n)) =\n         product(m..n) (\\i. &1 - prob p (B i)) *\n         product (SUC n INSERT extra) (\\j. prob p (B j))")
  SUBST1_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,169,175;
                              real_sub (prob p E)
                              (prob p (E INTER B (SUC n))) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [177]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) E =\n         product(m..n) (\\i. &1 - prob p (B i)) *\n         product extra (\\j. prob p (B j))")
  SUBST1_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,156,176;
                              prob p (E DIFF B (SUC n)) =
                              real_mul
                              (product (m..SUC n)
                              (\i.
                                   real_sub (real_of_num 1)
                                   (prob p (B i))))
                              (product extra (\j. prob p (B j))) [178]
                                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [PROB_DIFF]),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,177;
                            qed
                              by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,149,178;
                          qed
                            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "((prob_carrier (p:A prob_space) DIFF B(SUC n)) INTER D_n) INTER\n          INTERS(IMAGE (B:num->A->bool) extra) =\n         E DIFF B(SUC n)")
  ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,145,147,148;
                        qed
                          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "E SUBSET prob_carrier (p:A prob_space)") ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,142,143,144;
                      qed
                        by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "E IN prob_events (p:A prob_space)") ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,138,140,141;
                    qed
                      by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "E = D_n INTER INTERS(IMAGE (B:num->A->bool) extra)")),41,40,97,96,95,94,93,110,113,116,115,118,126,129,136,137;
                  qed by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "INTERS(IMAGE (B:num->A->bool) extra) IN prob_events p")
  ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,129,134,135;
                qed by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "D_n SUBSET prob_carrier (p:A prob_space)")
  ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,126,127,128;
              qed
                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "D_n IN prob_events (p:A prob_space)") ASSUME_TAC),41,40,97,96,95,94,93,110,113,116,115,118,124,125;
              prob p
              (((prob_carrier p DIFF B (SUC n)) INTER
                INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) INTER
               INTERS (IMAGE B extra)) =
              real_mul
              (product (m..SUC n)
              (\i. real_sub (real_of_num 1) (prob p (B i))))
              (product extra (\j. prob p (B j))) [179]
                by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "D_n = INTERS(IMAGE (\\i. prob_carrier (p:A prob_space) DIFF B i) (m..n))")),41,40,97,96,95,94,93,110,113,116,115,117;
            qed
              by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERS_IMAGE_NUMSEG_SUC]),41,40,97,96,95,94,93,110,113,116,115,179;
          qed
            by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq]))),41,40,97,96,95,94,93,110,113,114;
        qed
          by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m <= n:num") ASSUME_TAC),41,40,97,96,95,94,93,110,111,112;
      qed
        by MIZ3_HOL_BRANCHES ["IH1"; "IH2"; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = SUC n")),41,40,97,96,95,94,93,98,109;
      !(p :(A)prob_space) B m extra.
          indep_events_seq (p :(A)prob_space) B /\
          m <= SUC n /\
          FINITE extra /\
          ~(extra = {}) /\
          (!j. j IN extra ==> SUC n < j)
          ==> prob (p :(A)prob_space)
              (INTERS
               (IMAGE (\i. prob_carrier (p :(A)prob_space) DIFF B i)
               (m..SUC n)) INTER
               INTERS (IMAGE B extra)) =
              real_mul
              (product (m..SUC n)
              (\i.
                   real_sub (real_of_num 1)
                   (prob (p :(A)prob_space) (B i))))
              (product extra (\j. prob (p :(A)prob_space) (B j))) [180]
        by MIZ3_HOL_BRANCHES ["IH1"; "IH2"] 1 (REPEAT STRIP_TAC),41,40,92;
    qed by MIZ3_HOL_BRANCHES ["IH1"; "IH2"] 2 (CONJ_TAC),41,40,91,180;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN2 (LABEL_TAC "IH1") (LABEL_TAC "IH2"))),38,39;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),36,37;
|miz}));;


let INDEP_COMPL_INTERS_NUMSEG = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) m n.
      indep_events_seq p B /\ m <= n
      ==> prob p (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
          product(m..n) (\i. &1 - prob p (B i))`,
   ("@binding:Probability/independence.ml:862:4:INDEP_COMPL_INTERS_NUMSEG:0", {miz|!(p:(A)prob_space) B m n. (indep_events_seq p B /\ m <= n
==> prob p (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
    product (m..n) (\i. &1 - prob p (B i))) by MESON_TAC [INDEP_COMPL_INTERS_NUMSEG_BOTH];
|miz}));;

(* Product of (1 - f(i)) bounded by exp(-sum f) for 0 <= f <= 1 *)
let PRODUCT_ONE_MINUS_LE_EXP_NEG = Miz3_inline.prove
  (`!f m n. (!i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1)
            ==> product(m..n) (\i. &1 - f i) <= exp(--(sum(m..n) f))`,
   ("@binding:Probability/independence.ml:870:4:PRODUCT_ONE_MINUS_LE_EXP_NEG:0", {miz|forall f m n.
    (forall i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1)
    ==> product (m..n) (\i. &1 - f i) <= exp (--sum (m..n) f)
proof
  let f be num->real;
  let m n be num;
  assume forall i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1 [hyp];
  product (m..n) (\i. &1 - f i) <= product (m..n) (\i. exp (--f i)) [fact]
  proof
    forall i.
        m <= i /\ i <= n
        ==> &0 <= (\i. &1 - f i) i /\
            (\i. &1 - f i) i <= (\i. exp (--f i)) i [sufficient2]
    proof
      let i be num;
      assume m <= i /\ i <= n [hyp2];
      m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1 [fact3] by SPEC `i:num`, hyp;
      &0 <= f i /\ f i <= &1 ==> &0 <= &1 - f i /\ &1 - f i <= exp (--f i) [sufficient4]
      proof
        assume &0 <= f i /\ f i <= &1 [hyp3];
        thus &0 <= &1 - f i by ASM_REAL_ARITH_TAC, hyp3;
        thus &1 - f i <= exp (--f i) by (MP_TAC (SPEC `--((f:num->real) i)` REAL_EXP_LE_X) THEN REAL_ARITH_TAC), hyp2, hyp3;
      end;
      (m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1)
      ==> &0 <= (\i. &1 - f i) i /\ (\i. &1 - f i) i <= (\i. exp (--f i)) i [sufficient3] by ASM_REWRITE_TAC [], hyp2, sufficient4;
    qed by MATCH_MP_TAC, sufficient3, fact3;
  qed by MATCH_MP_TAC PRODUCT_LE_NUMSEG, sufficient2;
  product (m..n) (\i. exp (--f i)) = exp (--sum (m..n) f) [fact2]
  proof
    (FINITE (m..n)
     ==> exp (sum (m..n) (\i. --f i)) = product (m..n) (\x. exp (--f x)))
    ==> product (m..n) (\i. exp (--f i)) = exp (--sum (m..n) f) [sufficient] by (REWRITE_TAC [FINITE_NUMSEG; SUM_NEG] THEN DISCH_THEN (fun th -> REWRITE_TAC [GSYM th])), hyp, fact;
  qed by MP_TAC
    (CONV_RULE (DEPTH_CONV BETA_CONV)
       (ISPECL
          [`\i:num. --((f:num->real) i)`;
          `(m:num)..(n:num)`] REAL_EXP_SUM)), hyp, fact, sufficient;
qed by ASM_REAL_ARITH_TAC, fact, fact2;
|miz}));;

(* Nonneg partial sums of non-summable series are unbounded *)
let NONNEG_PARTIAL_SUMS_UNBOUNDED = Miz3_inline.prove
  (`!f. (!i. &0 <= f i) /\ ~real_summable (from 0) f
       ==> !M. ?N. M <= sum(0..N) f`,
   ("@binding:Probability/independence.ml:899:4:NONNEG_PARTIAL_SUMS_UNBOUNDED:0", {miz|!(f:num->real).
    (!(i:num).
         (real_le:real->real->bool) ((real_of_num:num->real) 0)
         ((f:num->real) (i:num))) /\
    ~(real_summable:(num->bool)->(num->real)->bool)
     ((from:num->num->bool) 0)
     (f:num->real)
    ==> (!(M:real).
             ?(N:num).
                 (real_le:real->real->bool) (M:real)
                 ((sum:(num->bool)->(num->real)->real) (0..(N:num))
                 (f:num->real))) [1]
proof
  let f be num->real;
  ~(real_summable:(num->bool)->(num->real)->bool)
   ((from:num->num->bool) 0)
   (f:num->real)
  ==> (!(i:num).
           (real_le:real->real->bool) ((real_of_num:num->real) 0)
           ((f:num->real) (i:num)))
  ==> (!(M:real).
           ?(N:num).
               (real_le:real->real->bool) (M:real)
               ((sum:(num->bool)->(num->real)->real) (0..(N:num))
               (f:num->real))) [2]
  proof
    assume ~(real_summable:(num->bool)->(num->real)->bool)
            ((from:num->num->bool) 0)
            (f:num->real) [3];
    assume !i. real_le (real_of_num 0) (f i) [4];
    !M. ?N. real_le M (sum (0..N) f) [5]
    proof
      let M be real;
      (?N. real_le M (sum (0..N) f)) ==> (?N. real_le M (sum (0..N) f)) [6]
      proof
        assume ?N. real_le M (sum (0..N) f) [7];
      qed by ACCEPT_TAC,7;
      ~(?N. real_le M (sum (0..N) f))
      ==> (?N. real_le M (sum (0..N) f)) [8]
      proof
        assume ~(?N. real_le M (sum (0..N) f)) [9];
        (!N. real_lt (sum (0..N) f) M)
        ==> (?N. real_le M (sum (0..N) f)) [10]
        proof
          assume !N. real_lt (sum (0..N) f) M [11];
          !x. real_le (real_abs (sum (0..x) f)) (real_abs M) [12]
          proof
            let x be num;
            !p. 0 <= p /\ p <= x ==> real_le (real_of_num 0) (f p) [13]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,11;
            real_le (real_of_num 0) (sum (0..x) f) [14]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_POS_LE_NUMSEG),4,11,13;
            real_lt (sum (0..x) f) M [15]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,11;
            real_le (real_of_num 0) (sum (0..x) f) /\
            real_lt (sum (0..x) f) M [16]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,11,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x < M ==> abs x <= abs M"))),4,11,16;
          ?B. !x. real_le (real_abs (sum (0..x) f)) B [17]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "abs M")),4,11,12;
          real_bounded (IMAGE (\n. sum (0..n) f) (:num)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_bounded; FORALL_IN_IMAGE; IN_UNIV]),4,11,17;
          !n.
              real_le ((\n. sum (0..n) f) n)
              ((\n. sum (0..n) f) (SUC n)) [19]
          proof
            let n be num;
            real_le (real_of_num 0) (f (SUC n)) [20]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,11;
            real_le (sum (0..n) f)
            (real_add (sum (0..n) f) (f (SUC n))) [21]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x ==> a <= a + x"))),4,11,20;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUM_CLAUSES_NUMSEG; LE_0])),4,11,21;
          (!n.
               real_le ((\n. sum (0..n) f) n)
               ((\n. sum (0..n) f) (SUC n))) \/
          (!n.
               real_le ((\n. sum (0..n) f) (SUC n))
               ((\n. sum (0..n) f) n)) [22]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ1_TAC)),4,11,19;
          real_bounded (IMAGE (\n. sum (0..n) f) (:num)) /\
          ((!n.
                real_le ((\n. sum (0..n) f) n)
                ((\n. sum (0..n) f) (SUC n))) \/
           (!n.
                real_le ((\n. sum (0..n) f) (SUC n))
                ((\n. sum (0..n) f) n))) [23]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC)),4,11,18,22;
          (?l. ((\n. sum (0..n) f) ---> l) sequentially)
          ==> ~(?l. ((\n. sum (0..n) f) ---> l) sequentially)
          ==> (?N. real_le M (sum (0..N) f)) [24]
            by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,11;
          (real_bounded (IMAGE (\n. sum (0..n) f) (:num)) /\
           ((!n.
                 real_le ((\n. sum (0..n) f) n)
                 ((\n. sum (0..n) f) (SUC n))) \/
            (!n.
                 real_le ((\n. sum (0..n) f) (SUC n))
                 ((\n. sum (0..n) f) n)))
           ==> (?l. ((\n. sum (0..n) f) ---> l) sequentially))
          ==> ~(?l. ((\n. sum (0..n) f) ---> l) sequentially)
          ==> (?N. real_le M (sum (0..N) f)) [25]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC)),4,11,23,24;
          ~(?l. ((\n. sum (0..n) f) ---> l) sequentially)
          ==> (?N. real_le M (sum (0..N) f)) [26] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC (parse_term "\\n:num. sum(0..n) (f:num->real)")
     CONVERGENT_REAL_BOUNDED_MONOTONE)),4,11,25;
          ~(real_summable:(num->bool)->(num->real)->bool)
           ((from:num->num->bool) 0)
           (f:num->real)
          ==> (?(N:num).
                   (real_le:real->real->bool) (M:real)
                   ((sum:(num->bool)->(num->real)->real) (0..(N:num))
                   (f:num->real))) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_summable; real_sums; FROM_INTER_NUMSEG]),4,11,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~real_summable (from 0) (f:num->real)")),4,3,11,27;
        (!N. ~real_le M (sum (0..N) f))
        ==> (?N. real_le M (sum (0..N) f)) [28]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NOT_LE]),4,3,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),4,3,9,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?N:num. M <= sum(0..N) (f:num->real)")),4,3,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "M:real")),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* Helper: product(m..n)(1-f) -> 0 when sum f diverges and 0<=f<=1 *)
let PRODUCT_ONE_MINUS_TENDS_TO_ZERO = Miz3_inline.prove
  (`!f m. (!i. &0 <= f i /\ f i <= &1) /\
          ~real_summable (from 0) f
          ==> ((\n. product(m..n) (\i. &1 - f i)) ---> &0) sequentially`,
   ("@binding:Probability/independence.ml:930:4:PRODUCT_ONE_MINUS_TENDS_TO_ZERO:0", {miz|!f m. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((/\) :bool->bool->bool)
        (((real_le :real->real->bool)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         ((f :num->real) (i :num))))
       (((real_le :real->real->bool) ((f :num->real) (i :num)))
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
   (((~) :bool->bool)
    (((real_summable :(num->bool)->(num->real)->bool)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (f :num->real)))))
 (((((--->) :(num->real)->real->(num)net->bool)
    (\(n :num).
     (((product :(num->bool)->(num->real)->real)
       ((((..) :num->num->num->bool) (m :num)) (n :num)))
      (\(i :num).
       (((real_sub :real->real->real)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((f :num->real) (i :num)))))))
   ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
  (sequentially :(num)net))))
proof
  let f be num->real;
  let m be num;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((/\) :bool->bool->bool)
        (((real_le :real->real->bool)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         ((f :num->real) (i :num))))
       (((real_le :real->real->bool) ((f :num->real) (i :num)))
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
   (((~) :bool->bool)
    (((real_summable :(num->bool)->(num->real)->bool)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (f :num->real)))) [hyp];
  forall e.
      &0 < e
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs (product (m..n) (\i. &1 - f i) - &0) < e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp2];
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(i :num).
        (((real_le :real->real->bool)
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
         ((f :num->real) (i :num))))))
     (((~) :bool->bool)
      (((real_summable :(num->bool)->(num->real)->bool)
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
       (f :num->real)))) [first] by ASM_MESON_TAC [], hyp, hyp2;
    (forall M. exists N. M <= sum (0..N) f)
    ==> (exists N.
             forall n.
                 N <= n ==> abs (product (m..n) (\i. &1 - f i) - &0) < e) [second]
    proof
      (exists N. --log e + sum (0..m) f + &1 <= sum (0..N) f)
      ==> (exists N.
               forall n.
                   N <= n ==> abs (product (m..n) (\i. &1 - f i) - &0) < e) [sufficient3]
      proof
        assume exists N. --log e + sum (0..m) f + &1 <= sum (0..N) f [given];
        consider N0 such that --log e + sum (0..m) f + &1 <= sum (0..N0) f [given_fact] by MESON_TAC, given;
        take N0 + m;
        let n be num;
        assume N0 + m <= n [hyp3];
        m <= n [fact]
        proof
          N0 + m <= n ==> m <= n [sufficient18] by ARITH_TAC, hyp, hyp2, given_fact;
        qed by MATCH_MP_TAC, sufficient18, hyp3;
        N0 <= n [fact2]
        proof
          N0 + m <= n ==> N0 <= n [sufficient17] by ARITH_TAC, hyp, hyp2, given_fact, fact;
        qed by MATCH_MP_TAC, sufficient17, hyp3;
        &0 <= product (m..n) (\i. &1 - f i) [fact3]
        proof
          forall x. m <= x /\ x <= n ==> &0 <= (\i. &1 - f i) x [sufficient16] by (BETA_TAC THEN ASM_MESON_TAC [REAL_ARITH `x <= &1 ==> &0 <= &1 - x`]), hyp, hyp2, given_fact, hyp3, fact, fact2;
        qed by MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG, sufficient16;
        exists y. product (m..n) (\i. &1 - f i) <= y /\ y < e [sufficient6]
        proof
          take exp (--sum (m..n) f);
          thus product (m..n) (\i. &1 - f i) <= exp (--sum (m..n) f)
          proof
            forall i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1 [sufficient15]
            proof
              let i be num;
              assume m <= i /\ i <= n [hyp5];
            qed by ASM_REWRITE_TAC [], hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, hyp5;
          qed by MATCH_MP_TAC PRODUCT_ONE_MINUS_LE_EXP_NEG, sufficient15;
          thus exp (--sum (m..n) f) < e
          proof
            --log e < sum (m..n) f [fact4]
            proof
              sum (0..N0) f <= sum (0..n) f [fact5]
              proof
                0..N0 SUBSET 0..n /\ (forall x. x IN (0..n) DIFF (0..N0) ==> &0 <= f x) [sufficient12]
                proof
                  thus 0..N0 SUBSET 0..n
                  proof
                    N0 <= n ==> (forall x. 0 <= x /\ x <= N0 ==> 0 <= x /\ x <= n) [sufficient14] by ARITH_TAC, hyp, hyp2, given_fact, hyp3, fact, fact3;
                    forall x. 0 <= x /\ x <= N0 ==> 0 <= x /\ x <= n [sufficient13] by MATCH_MP_TAC, sufficient14, fact2;
                  qed by REWRITE_TAC [SUBSET; IN_NUMSEG], sufficient13;
                  thus forall x. x IN (0..n) DIFF (0..N0) ==> &0 <= f x by (REWRITE_TAC [IN_DIFF; IN_NUMSEG] THEN ASM_MESON_TAC []), hyp, hyp2, given_fact, hyp3, fact, fact2, fact3;
                end;
                FINITE (0..n) /\
                0..N0 SUBSET 0..n /\
                (forall x. x IN (0..n) DIFF (0..N0) ==> &0 <= f x) [sufficient11] by REWRITE_TAC [FINITE_NUMSEG], sufficient12;
              qed by MATCH_MP_TAC SUM_SUBSET_SIMPLE, sufficient11;
              sum (0..n) f <= sum (0..m) f + sum (m..n) f [fact6]
              proof
                0 <= m + 1 /\ m <= n [first3]
                proof
                  m <= n ==> 0 <= m + 1 /\ m <= n [sufficient8] by ARITH_TAC, hyp, hyp2, given_fact, hyp3, fact2, fact3, fact5;
                qed by MATCH_MP_TAC, sufficient8, fact;
                sum (0..m) f + sum (m + 1..n) f = sum (0..n) f
                ==> sum (0..n) f <= sum (0..m) f + sum (m..n) f [second3]
                proof
                  assume sum (0..m) f + sum (m + 1..n) f = sum (0..n) f [hyp4];
                  sum (m + 1..n) f <= sum (m..n) f [fact7]
                  proof
                    m + 1..n SUBSET m..n /\
                    (forall x. x IN (m..n) DIFF (m + 1..n) ==> &0 <= f x) [sufficient10]
                    proof
                      thus m + 1..n SUBSET m..n by (REWRITE_TAC [SUBSET; IN_NUMSEG] THEN ARITH_TAC), hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, hyp4;
                      thus forall x. x IN (m..n) DIFF (m + 1..n) ==> &0 <= f x by (REWRITE_TAC [IN_DIFF; IN_NUMSEG] THEN ASM_MESON_TAC []), hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, hyp4;
                    end;
                    FINITE (m..n) /\
                    m + 1..n SUBSET m..n /\
                    (forall x. x IN (m..n) DIFF (m + 1..n) ==> &0 <= f x) [sufficient9] by REWRITE_TAC [FINITE_NUMSEG], sufficient10;
                  qed by MATCH_MP_TAC SUM_SUBSET_SIMPLE, sufficient9;
                qed by ASM_REAL_ARITH_TAC, hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, hyp4, fact7;
                (0 <= m + 1 /\ m <= n
                 ==> sum (0..m) f + sum (m + 1..n) f = sum (0..n) f)
                ==> sum (0..n) f <= sum (0..m) f + sum (m..n) f [sufficient7] by ANTS_TAC, hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, first3, second3;
              qed by MP_TAC
                (ISPECL
                   [`f:num->real`;
                   `0`;
                   `m:num`;
                   `n:num`] SUM_COMBINE_R), hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, sufficient7;
            qed by ASM_REAL_ARITH_TAC, hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact5, fact6;
            exp (--sum (m..n) f) < exp (log e) [first2] by (REWRITE_TAC [REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact4;
            exp (--sum (m..n) f) < exp (log e) ==> exp (--sum (m..n) f) < e [second2] by hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact4 from ASM_SIMP_TAC [EXP_LOG];
          qed by SUBGOAL_THEN `exp(--sum(m..n) (f:num->real)) < exp(log e)`
            MP_TAC, hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, fact4, first2, second2;
        end;
        product (m..n) (\i. &1 - f i) < e [sufficient5] by MATCH_MP_TAC REAL_LET_TRANS, sufficient6;
        (if &0 <= product (m..n) (\i. &1 - f i)
         then product (m..n) (\i. &1 - f i)
         else --product (m..n) (\i. &1 - f i)) <
        e [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, given_fact, hyp3, fact, fact2, fact3, sufficient5;
      qed by REWRITE_TAC [REAL_SUB_RZERO; real_abs], sufficient4;
    qed by DISCH_THEN
      ((o) MP_TAC (SPEC `-- log e + sum(0..m) (f:num->real) + &1`)), hyp, hyp2, sufficient3;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(i :num).
            (((real_le :real->real->bool)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             ((f :num->real) (i :num))))))
         (((~) :bool->bool)
          (((real_summable :(num->bool)->(num->real)->bool)
            ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
           (f :num->real)))))
       (((!) :(real->bool)->bool)
        (\(M :real).
         (((?) :(num->bool)->bool)
          (\(N :num).
           (((real_le :real->real->bool) (M :real))
            (((sum :(num->bool)->(num->real)->real)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) (_0 :num))) (N :num))) (f :num->real)))))))))
     (((?) :(num->bool)->bool)
      (\(N :num).
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((<=) :num->num->bool) (N :num)) (n :num)))
          (((real_lt :real->real->bool)
            ((real_abs :real->real)
             (((real_sub :real->real->real)
               (((product :(num->bool)->(num->real)->real)
                 ((((..) :num->num->num->bool) (m :num)) (n :num)))
                (\(i :num).
                 (((real_sub :real->real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((f :num->real) (i :num))))))
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
           (e :real)))))))) [sufficient2] by ANTS_TAC, hyp, hyp2, first, second;
  qed by MP_TAC (SPEC `f:num->real` NONNEG_PARTIAL_SUMS_UNBOUNDED), hyp, hyp2, sufficient2;
qed by REWRITE_TAC [REALLIM_SEQUENTIALLY], sufficient;
|miz}));;

(* Helper: tail union has prob 1 under Second BC hypotheses *)
let TAIL_UNION_PROB_ONE = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool) m.
      indep_events_seq p B /\
      ~real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS {B n | n >= m}) = &1`,
   ("@binding:Probability/independence.ml:995:4:TAIL_UNION_PROB_ONE:0", {miz|!(p:(A)prob_space) (B:num->A->bool) (m:num).
    (indep_events_seq:(A)prob_space->(num->A->bool)->bool)
    (p:(A)prob_space)
    (B:num->A->bool) /\
    ~(real_summable:(num->bool)->(num->real)->bool)
     ((from:num->num->bool) 0)
     (\(i:num).
          (prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
          ((B:num->A->bool) (i:num)))
    ==> (prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
        ((UNIONS:((A->bool)->bool)->A->bool)
        {(B:num->A->bool) (n:num) | (n:num) >= (m:num)}) =
        ((real_of_num:num->real) 1) [1]
proof
  !(p:(A)prob_space) (m:num) (B:num->A->bool).
      ~(real_summable:(num->bool)->(num->real)->bool)
       ((from:num->num->bool) 0)
       (\(i:num).
            (prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
            ((B:num->A->bool) (i:num)))
      ==> (indep_events_seq:(A)prob_space->(num->A->bool)->bool)
          (p:(A)prob_space)
          (B:num->A->bool)
      ==> (prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
          ((UNIONS:((A->bool)->bool)->A->bool)
          {(B:num->A->bool) (n:num) | (n:num) >= (m:num)}) =
          ((real_of_num:num->real) 1) [2]
  proof
    let p be (A)prob_space;
    let m be num;
    let B be num->A->bool;
    assume ~(real_summable:(num->bool)->(num->real)->bool)
            ((from:num->num->bool) 0)
            (\(i:num).
                 (prob:(A)prob_space->(A->bool)->real)
                 (p:(A)prob_space)
                 ((B:num->A->bool) (i:num))) [3];
    assume indep_events_seq p B [4];
    (!S.
    FINITE S /\ ~(S = {})
    ==> prob p (INTERS (IMAGE B S)) = product S (\i. prob p (B i)))
    ==> (!n. B n IN prob_events p)
    ==> prob p (UNIONS {B n | n >= m}) = (real_of_num 1) [5]
    proof
      assume !S.
                 FINITE S /\ ~(S = {})
                 ==> prob p (INTERS (IMAGE B S)) =
                     product S (\i. prob p (B i)) [6];
      assume !n. B n IN prob_events p [7];
      UNIONS {B n | n >= m} IN prob_events p [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC TAIL_UNION_IN_EVENTS),4,3,7,6,7;
      UNIONS {B n | n >= m} IN prob_events p
      ==> prob p (UNIONS {B n | n >= m}) = (real_of_num 1) [9]
      proof
        assume UNIONS {B n | n >= m} IN prob_events p [10];
        UNIONS {B n | n >= m} IN prob_events p [11] by ACCEPT_TAC,10;
        prob_carrier p DIFF UNIONS {B n | n >= m} IN prob_events p [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),4,3,7,6,10,11;
        real_le (real_of_num 0)
        (prob p (prob_carrier p DIFF UNIONS {B n | n >= m})) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_POSITIVE),4,3,7,6,10,12;
        !n.
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (product (m..n)
            (\i. real_sub (real_of_num 1) (prob p (B i)))) [14]
        proof
          let n be num;
          m <= n
          ==> real_le
              (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
              (product (m..n)
              (\i. real_sub (real_of_num 1) (prob p (B i)))) [15]
          proof
            assume m <= n [16];
            UNIONS {B n | n >= m} IN prob_events p [17] by ACCEPT_TAC,10;
            prob_carrier p DIFF UNIONS {B n | n >= m} IN prob_events p [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),4,3,7,6,10,16,17;
            !x.
                x <= n
                ==> m <= x
                ==> prob_carrier p DIFF B x IN prob_events p [19]
            proof
              let x be num;
              assume x <= n [20];
              assume m <= x [21];
              B x IN prob_events p [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,6,10,16,21,20;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),4,3,7,6,10,16,21,20,22;
            !x.
                m <= x /\ x <= n
                ==> prob_carrier p DIFF B x IN prob_events p [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,7,6,10,16,19;
            IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
            prob_events p [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_NUMSEG]),4,3,7,6,10,16,23;
            FINITE (m..n) [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FINITE_NUMSEG]),4,3,7,6,10,16;
            FINITE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMAGE),4,3,7,6,10,16,25;
            COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_IMP_COUNTABLE),4,3,7,6,10,16,26;
            IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
            prob_events p /\
            COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,16,24,27;
            IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
            prob_events p /\
            COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
            m <= n [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,6,10,16,28;
            IMAGE (\i. prob_carrier p DIFF B i) (m..n) SUBSET
            prob_events p /\
            COUNTABLE (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) /\
            ~(IMAGE (\i. prob_carrier p DIFF B i) (m..n) = {}) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_EQ_EMPTY; NUMSEG_EMPTY; NOT_LT]),4,3,7,6,10,16,29;
            INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) IN
            prob_events p [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS),4,3,7,6,10,16,30;
            !x.
                x IN prob_carrier p /\
                ~(?t. (?n. m <= n /\ t = B n) /\ x IN t)
                ==> (!x'.
                         m <= x' /\ x' <= n
                         ==> x IN prob_carrier p /\ ~(x IN B x')) [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC [LE_TRANS]),4,3,7,6,10,16;
            prob_carrier p DIFF UNIONS {B n | n >= m} SUBSET
            INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SUBSET;
  IN_DIFF;
  IN_INTERS;
  FORALL_IN_IMAGE;
  IN_NUMSEG;
  IN_UNIONS;
  IN_ELIM_THM;
  GE]),4,3,7,6,10,16,32;
            prob_carrier p DIFF UNIONS {B n | n >= m} IN prob_events p /\
            INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) IN
            prob_events p /\
            prob_carrier p DIFF UNIONS {B n | n >= m} SUBSET
            INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,7,6,10,16,18,31,33;
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_MONO),4,3,7,6,10,16,34;
            real_le
            (product (m..n)
            (\i. real_sub (real_of_num 1) (prob p (B i))))
            (product (m..n)
            (\i. real_sub (real_of_num 1) (prob p (B i)))) [36]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,7,6,10,16;
            real_le
            (prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))))
            (product (m..n)
            (\i. real_sub (real_of_num 1) (prob p (B i)))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEP_COMPL_INTERS_NUMSEG]),4,3,7,6,10,16,36;
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n)))) /\
            real_le
            (prob p
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))))
            (product (m..n)
            (\i. real_sub (real_of_num 1) (prob p (B i)))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,16,35,37;
            ?y.
                real_le
                (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
                y /\
                real_le y
                (product (m..n)
                (\i. real_sub (real_of_num 1) (prob p (B i)))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "prob (p:A prob_space)\n          (INTERS (IMAGE (\\i. prob_carrier p DIFF B i) ((m:num)..n)))")),4,3,7,6,10,16,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,6,10,16,39;
          ~(m <= n)
          ==> real_le
              (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
              (product (m..n)
              (\i. real_sub (real_of_num 1) (prob p (B i)))) [40]
          proof
            assume ~(m <= n) [41];
            n < m [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,7,6,10,41;
            m..n = {} [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NUMSEG_EMPTY]),4,3,7,6,10,41,42;
            UNIONS {B n | n >= m} IN prob_events p [44] by ACCEPT_TAC,10;
            prob_carrier p DIFF UNIONS {B n | n >= m} IN prob_events p [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),4,3,7,6,10,41,44;
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (real_of_num 1) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_LE_1),4,3,7,6,10,41,45;
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (product {} (\i. real_sub (real_of_num 1) (prob p (B i)))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRODUCT_CLAUSES]),4,3,7,6,10,41,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(m:num)..n = {}") SUBST1_TAC),4,3,7,6,10,41,43,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m:num <= n")),4,3,7,6,10,15,40;
        !n.
            real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            ((\n.
                  product (m..n)
                  (\i. real_sub (real_of_num 1) (prob p (B i))))
            n) [48]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),4,3,7,6,10,14;
        !i.
            real_le (real_of_num 0) (prob p (B i)) /\
            real_le (prob p (B i)) (real_of_num 1) [49]
        proof
          let i be num;
          B i IN prob_events p [50]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,6,10;
          real_le (real_of_num 0) (prob p (B i)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_POSITIVE),4,3,7,6,10,50;
          real_le (prob p (B i)) (real_of_num 1) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_LE_1),4,3,7,6,10,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,51,52;
        (!(i:num).
             (real_le:real->real->bool) ((real_of_num:num->real) 0)
             ((prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
             ((B:num->A->bool) (i:num))) /\
             (real_le:real->real->bool)
             ((prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
             ((B:num->A->bool) (i:num)))
             ((real_of_num:num->real) 1)) /\
        ~(real_summable:(num->bool)->(num->real)->bool)
         ((from:num->num->bool) 0)
         (\(i:num).
              (prob:(A)prob_space->(A->bool)->real) (p:(A)prob_space)
              ((B:num->A->bool) (i:num))) [53]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,49,3;
        ((\n.
              product (m..n)
              (\i. real_sub (real_of_num 1) (prob p (B i)))) --->
         (real_of_num 0))
        sequentially [54]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRODUCT_ONE_MINUS_TENDS_TO_ZERO),4,3,7,6,10,53;
        (!n.
             real_le
             (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
             ((\n.
                   product (m..n)
                   (\i. real_sub (real_of_num 1) (prob p (B i))))
             n)) /\
        ((\n.
              product (m..n)
              (\i. real_sub (real_of_num 1) (prob p (B i)))) --->
         (real_of_num 0))
        sequentially [55]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC)),4,3,7,6,10,48,54;
        real_le (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
        (real_of_num 0)
        ==> real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (real_of_num 0) [56]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,7,6,10;
        ((!n.
              real_le
              (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
              ((\n.
                    product (m..n)
                    (\i. real_sub (real_of_num 1) (prob p (B i))))
              n)) /\
         ((\n.
               product (m..n)
               (\i. real_sub (real_of_num 1) (prob p (B i)))) --->
          (real_of_num 0))
         sequentially
         ==> real_le
             (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
             (real_of_num 0))
        ==> real_le
            (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
            (real_of_num 0) [57]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC)),4,3,7,6,10,55,56;
        real_le (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
        (real_of_num 0) [58] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "prob (p:A prob_space)\n        (prob_carrier p DIFF UNIONS {(B:num->A->bool) n | n >= m})";
     parse_term
       "\\n:num. product(m..n)\n        (\\i:num. &1 - prob (p:A prob_space) ((B:num->A->bool) i))"]
     REAL_LE_SEQUENTIALLY)),4,3,7,6,10,57;
        real_le (real_of_num 0)
        (prob p (prob_carrier p DIFF UNIONS {B n | n >= m})) /\
        real_le (prob p (prob_carrier p DIFF UNIONS {B n | n >= m}))
        (real_of_num 0) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,10,13,58;
        prob p (prob_carrier p DIFF UNIONS {B n | n >= m}) =
        (real_of_num 0) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ x <= &0 ==> x = &0"))),4,3,7,6,10,59;
        prob p (prob_carrier p DIFF UNIONS {B n | n >= m}) =
        (real_of_num 0)
        ==> prob p (UNIONS {B n | n >= m}) = (real_of_num 1) [61]
        proof
          assume prob p (prob_carrier p DIFF UNIONS {B n | n >= m}) =
                 (real_of_num 0) [62];
          real_sub (real_of_num 1) (prob p (UNIONS {B n | n >= m})) =
          (real_of_num 0)
          ==> prob p (UNIONS {B n | n >= m}) = (real_of_num 1) [63]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ARITH (parse_term "&1 - x = &0 <=> x = &1")]),4,3,7,6,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (MP_TAC th) (ASM_SIMP_TAC [PROB_COMPL]))),4,3,7,6,10,62,63;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space)\n       (prob_carrier p DIFF UNIONS {(B:num->A->bool) n | n >= m}) = &0")
  ASSUME_TAC),4,3,7,6,10,60,61;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(B:num->A->bool) n | n >= m} IN prob_events (p:A prob_space)")
  ASSUME_TAC),4,3,7,6,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq]))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Second Borel-Cantelli Lemma *)
let SECOND_BOREL_CANTELLI = Miz3_inline.prove
  (`!p:A prob_space (B:num->A->bool).
      indep_events_seq p B /\
      ~real_summable (from 0) (\i. prob p (B i))
      ==> prob p (limsup_events B) = &1`,
   ("@binding:Probability/independence.ml:1072:4:SECOND_BOREL_CANTELLI:0", {miz|!p B. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((indep_events_seq :(A)prob_space->(num->A->bool)->bool)
      (p :(A)prob_space)) (B :num->A->bool)))
   (((~) :bool->bool)
    (((real_summable :(num->bool)->(num->real)->bool)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))))))
 ((((=) :real->real->bool)
   (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
    ((limsup_events :(num->A->bool)->A->bool) (B :num->A->bool))))
  ((real_of_num :num->real)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
proof
  let p be (A)prob_space;
  let B be num->A->bool;
  assume ((((/\) :bool->bool->bool)
    (((indep_events_seq :(A)prob_space->(num->A->bool)->bool)
      (p :(A)prob_space)) (B :num->A->bool)))
   (((~) :bool->bool)
    (((real_summable :(num->bool)->(num->real)->bool)
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
     (\(i :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((B :num->A->bool) (i :num))))))) [hyp];
  indep_events_seq p B [part] by MESON_TAC, hyp;
  (((~) :bool->bool)
   (((real_summable :(num->bool)->(num->real)->bool)
     ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))
    (\(i :num).
     (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
      ((B :num->A->bool) (i :num)))))) [part2] by MESON_TAC, hyp;
  now [sufficient]
    assume forall n. B n IN prob_events p [hyp2];
    assume forall S.
        FINITE S /\ ~(S = {})
        ==> prob p (INTERS (IMAGE B S)) = product S (\i. prob p (B i)) [hyp3];
    thus prob p (limsup_events B) = &1
    proof
      (forall n. UNIONS {B n' | n' >= n} IN prob_events p) /\
      (forall n. UNIONS {B n' | n' >= SUC n} SUBSET UNIONS {B n' | n' >= n}) [first]
      proof
        thus forall n. UNIONS {B n' | n' >= n} IN prob_events p
        proof
          let n be num;
        qed by MATCH_MP_TAC TAIL_UNION_IN_EVENTS, hyp2;
        thus forall n. UNIONS {B n' | n' >= SUC n} SUBSET UNIONS {B n' | n' >= n} by REWRITE_TAC [TAIL_UNION_DECREASING];
      end;
      ((\n. prob p (UNIONS {B n' | n' >= n})) --->
       prob p (INTERS {UNIONS {B n' | n' >= n} | n IN (:num)}))
      sequentially
      ==> prob p (limsup_events B) = &1 [second]
      proof
        (\m. prob p (UNIONS {B n | n >= m})) = (\m. &1) [first2]
        proof
          forall x. prob p (UNIONS {B n | n >= x}) = &1 [sufficient4]
          proof
            let x be num;
          qed by MATCH_MP_TAC TAIL_UNION_PROB_ONE, hyp;
        qed by REWRITE_TAC [FUN_EQ_THM], sufficient4;
        ((\m. &1) ---> prob p (limsup_events B)) sequentially
        ==> prob p (limsup_events B) = &1 [second2]
        proof
          assume ((\m. &1) ---> prob p (limsup_events B)) sequentially [hyp4];
          (~trivial_limit sequentially /\
           ((\m. &1) ---> &1) sequentially /\
           ((\m. &1) ---> prob p (limsup_events B)) sequentially
           ==> &1 = prob p (limsup_events B))
          ==> prob p (limsup_events B) = &1 [sufficient5] by (ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST] THEN DISCH_THEN ((o) ACCEPT_TAC GSYM)), part, part2, hyp2, hyp3, hyp4;
        qed by MP_TAC
          (ISPECL
             [`sequentially`;
             `\m:num. &1`;
             `&1`;
             `prob (p:A prob_space) (limsup_events (B:num->A->bool))`]
             REALLIM_UNIQUE), part, part2, hyp2, hyp3, hyp4, sufficient5;
        ((\n. prob p (UNIONS {B n' | n' >= n})) ---> prob p (limsup_events B))
        sequentially
        ==> prob p (limsup_events B) = &1 [sufficient3] by SUBGOAL_THEN
          `(\m:num. prob (p:A prob_space) (UNIONS {(B:num->A->bool) n | n >= m})) =
              (\m. &1)`
          SUBST1_TAC, part, part2, hyp2, hyp3, first2, second2;
      qed by REWRITE_TAC [GSYM limsup_events], sufficient3;
      ((forall n. UNIONS {B n' | n' >= n} IN prob_events p) /\
       (forall n. UNIONS {B n' | n' >= SUC n} SUBSET UNIONS {B n' | n' >= n})
       ==> ((\n. prob p (UNIONS {B n' | n' >= n})) --->
            prob p (INTERS {UNIONS {B n' | n' >= n} | n IN (:num)}))
           sequentially)
      ==> prob p (limsup_events B) = &1 [sufficient2] by ANTS_TAC, part, part2, hyp2, hyp3, first, second;
    qed by MP_TAC
      (CONV_RULE (DEPTH_CONV BETA_CONV)
         (ISPECL
            [`p:A prob_space`;
            `\m:num. UNIONS {(B:num->A->bool) n | n >= m}`]
            PROB_CONTINUITY_FROM_ABOVE)), part, part2, hyp2, hyp3, sufficient2;
  end;
qed by FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [indep_events_seq])), part, part2, sufficient;
|miz}));;


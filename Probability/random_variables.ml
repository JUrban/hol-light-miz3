(* ========================================================================= *)
(* Random variables: definitions, measurability, and probability             *)
(* infrastructure (indexed families, Boole's inequality, continuity).        *)
(*                                                                           *)
(* Follows Williams "Probability with Martingales" Chapter 3.                *)
(* ========================================================================= *)

needs "Probability/measure.ml";;

(* ------------------------------------------------------------------------- *)
(* Chapter 3: Random Variables                                               *)
(* ------------------------------------------------------------------------- *)

let random_variable = new_definition
  `random_variable (p:(A)prob_space) (X:A->real) <=>
   (!a. {x | x IN prob_carrier p /\ X x <= a} IN prob_events p)`;;

let RANDOM_VARIABLE_CONST = Miz3_inline.prove
  (`!p:A prob_space c. random_variable p (\x. c)`,
   ("@binding:Probability/random_variables.ml:18:4:RANDOM_VARIABLE_CONST:0", {miz|!(p :(A)prob_space) c. random_variable (p :(A)prob_space) (\x. c) [1]
proof
  let p be (A)prob_space;
  let c be real;
  !a. {x | x IN prob_carrier p /\ real_le c a} IN prob_events p [2]
  proof
    let a be real;
    real_le c a ==> {x | x IN prob_carrier p /\ real_le c a} IN prob_events p [3]
    proof
      assume real_le c a [4];
      !x. (x IN prob_carrier p /\ real_le c a) = (x IN prob_carrier p) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      {x | x IN prob_carrier p /\ real_le c a} = prob_carrier p [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),4,5;
      prob_carrier p IN prob_events p [7]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PROB_CARRIER_IN_EVENTS]),4;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "{x:A | x IN prob_carrier p /\\ c:real <= a} = prob_carrier p")
  SUBST1_TAC),4,6,7;
    ~real_le c a ==> {x | x IN prob_carrier p /\ real_le c a} IN prob_events p [8]
    proof
      assume ~real_le c a [9];
      !x. ~(x IN prob_carrier p /\ real_le c a) [10]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),9;
      {x | x IN prob_carrier p /\ real_le c a} = {} [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; NOT_EXISTS_THM]),9,10;
      {} IN prob_events p [12]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [PROB_EMPTY_IN_EVENTS]),9;
    qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "{x:A | x IN prob_carrier p /\\ c:real <= a} = {}")
  SUBST1_TAC),9,11,12;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "c:real <= a")),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [random_variable]),2;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Indicator functions                                                       *)
(* ------------------------------------------------------------------------- *)

let indicator_fn = new_definition
  `indicator_fn (a:A->bool) (x:A) = if x IN a then &1 else &0`;;


(* ------------------------------------------------------------------------- *)
(* Borel-preimage characterization of random variables.                      *)
(*                                                                           *)
(* A function X is a random variable (defined via the half-lines             *)
(* {X <= a} being events) iff the preimage X^-1(B) of EVERY Borel set B of   *)
(* the real line is an event.  This is Williams "Probability with            *)
(* Martingales" 3.1-3.2: the half-lines generate the Borel sigma-algebra,    *)
(* so the two notions coincide.  We use borel_in euclideanreal (from         *)
(* borel.ml) for the Borel sets of the reals.                                *)
(* ------------------------------------------------------------------------- *)

(* The < half-line preimage as a countable union of <= half-lines.           *)
let RV_PREIMAGE_LT_EQ_UNIONS = Miz3_inline.prove
 (`!p (X:A->real) a.
     {x | x IN prob_carrier p /\ X x < a} =
     UNIONS {{x | x IN prob_carrier p /\ X x <= a - inv(&n + &1)} | n IN (:num)}`,
  ("@binding:Probability/random_variables.ml:55:4:RV_PREIMAGE_LT_EQ_UNIONS:0", {miz|!(p:(A)prob_space) X a. ({x | x IN prob_carrier p /\ X x < a} =
UNIONS
{{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)})
proof
  let p be (A)prob_space;
  let X be A->real;
  let a be real;
  now [sufficient2]
    let y be A;
    thus y IN prob_carrier p /\ X y < a <=>
    (exists n. y IN prob_carrier p /\ X y <= a - inv (&n + &1))
    proof
      now [forward]
        assume y IN prob_carrier p /\ X y < a [hyp];
        thus exists n. y IN prob_carrier p /\ X y <= a - inv (&n + &1)
        proof
          now [sufficient5]
            let n be num;
            assume ~(n = 0) [hyp2];
            assume &0 < inv (&n) [hyp3];
            assume inv (&n) < a - X y [hyp4];
            thus exists n. X y <= a - inv (&n + &1)
            proof
              inv (&n + &1) <= inv (&n) [first]
              proof
                &0 < &n /\ &n <= &n + &1 [sufficient7] by (REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE; REAL_OF_NUM_ADD] THEN ASM_ARITH_TAC), hyp, hyp2, hyp3, hyp4;
              qed by MATCH_MP_TAC REAL_LE_INV2, sufficient7;
              inv (&n + &1) <= inv (&n) ==> X y <= a - inv (&n + &1) [second] by ASM_REAL_ARITH_TAC, hyp4;
              X y <= a - inv (&n + &1) [sufficient6] by SUBGOAL_THEN `inv(&n + &1) <= inv(&n)` MP_TAC, hyp, hyp2, hyp3, hyp4, first, second;
            qed by EXISTS_TAC `n:num`, hyp, hyp2, hyp3, hyp4, sufficient6;
          end;
          (exists n. ~(n = 0) /\ &0 < inv (&n) /\ inv (&n) < a - X y)
          ==> (exists n. X y <= a - inv (&n + &1)) [sufficient4] by DISCH_THEN (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC), hyp, sufficient5;
          (&0 < a - X y <=>
           (exists n. ~(n = 0) /\ &0 < inv (&n) /\ inv (&n) < a - X y))
          ==> (exists n. y IN prob_carrier p /\ X y <= a - inv (&n + &1)) [sufficient3] by ASM_REWRITE_TAC [REAL_SUB_LT], hyp, sufficient4;
        qed by MP_TAC (SPEC `a - X(y:A):real` REAL_ARCH_INV), hyp, sufficient3;
      end;
      (exists n. y IN prob_carrier p /\ X y <= a - inv (&n + &1))
      ==> y IN prob_carrier p /\ X y < a [backward]
      proof
        now [sufficient8]
          let n be num;
          assume y IN prob_carrier p [hyp5];
          assume X y <= a - inv (&n + &1) [hyp6];
          thus y IN prob_carrier p /\ X y < a
          proof
            &0 < inv (&n + &1) [first2] by (REWRITE_TAC [REAL_LT_INV_EQ] THEN REAL_ARITH_TAC), hyp5, hyp6;
            &0 < inv (&n + &1) ==> X y < a [second2] by ASM_REAL_ARITH_TAC, hyp6;
            X y < a [sufficient9] by SUBGOAL_THEN `&0 < inv(&n + &1)` MP_TAC, hyp5, hyp6, first2, second2;
          qed by ASM_REWRITE_TAC [], hyp5, hyp6, sufficient9;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC), sufficient8;
    qed by EQ_TAC, forward, backward;
  end;
  forall x.
      x IN prob_carrier p /\ X x < a <=>
      (exists n. x IN prob_carrier p /\ X x <= a - inv (&n + &1)) [sufficient] by X_GEN_TAC `y:A`, sufficient2;
qed by REWRITE_TAC [UNIONS_GSPEC; EXTENSION; IN_ELIM_THM; IN_UNIV], sufficient;
|miz}));;

(* Half-line and interval preimages are events, for a random variable.       *)
let RV_PREIMAGE_LE = Miz3_inline.prove
 (`!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x <= a} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:79:4:RV_PREIMAGE_LE:0", {miz|!(p:(A)prob_space) X a. (random_variable p X
==> {x | x IN prob_carrier p /\ X x <= a} IN prob_events p) by SIMP_TAC [random_variable];
|miz}));;

let RV_PREIMAGE_LT = Miz3_inline.prove
 (`!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x < a} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:85:4:RV_PREIMAGE_LT:0", {miz|!(p:(A)prob_space) X a. (random_variable p X
==> {x | x IN prob_carrier p /\ X x < a} IN prob_events p)
proof
  let p be (A)prob_space;
  let X be A->real;
  let a be real;
  assume random_variable p X [hyp];
  {{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)} SUBSET
  prob_events p /\
  COUNTABLE
  {{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)} [sufficient2]
  proof
    thus {{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)} SUBSET
    prob_events p
    proof
      forall n.
          {x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} IN
          prob_events p [sufficient5]
      proof
        let n be num;
        forall a. {x | x IN prob_carrier p /\ X x <= a} IN prob_events p [fact] by REWRITE_RULE [random_variable], hyp;
        (forall a. {x | x IN prob_carrier p /\ X x <= a} IN prob_events p)
        ==> {x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} IN
            prob_events p [sufficient6] by (DISCH_THEN ((o) MP_TAC (SPEC `a - inv(&n + &1)`)) THEN REWRITE_TAC []);
      qed by MATCH_MP_TAC, sufficient6, fact;
    qed by REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_UNIV], sufficient5;
    thus COUNTABLE
    {{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)}
    proof
      COUNTABLE (:num) [sufficient4] by REWRITE_TAC [NUM_COUNTABLE];
      COUNTABLE
      (IMAGE (\n. {x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)})
      (:num)) [sufficient3] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient4;
    qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient3;
  end;
  UNIONS
  {{x | x IN prob_carrier p /\ X x <= a - inv (&n + &1)} | n IN (:num)} IN
  prob_events p [sufficient] by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient2;
qed by REWRITE_TAC [RV_PREIMAGE_LT_EQ_UNIONS], sufficient;
|miz}));;

let RV_PREIMAGE_GE = Miz3_inline.prove
 (`!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x >= a} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:97:4:RV_PREIMAGE_GE:0", {miz|!(p :(A)prob_space) X a.
    random_variable (p :(A)prob_space) X
    ==> {x | x IN prob_carrier (p :(A)prob_space) /\ real_ge (X x) a} IN
        prob_events (p :(A)prob_space) [1]
proof
  !X a (p :(A)prob_space).
      random_variable (p :(A)prob_space) X
      ==> {x | x IN prob_carrier (p :(A)prob_space) /\ real_ge (X x) a} IN
          prob_events (p :(A)prob_space) [2]
  proof
    let X be A->real;
    let a be real;
    let p be (A)prob_space;
    assume random_variable p X [3];
    !y.
    (y IN prob_carrier p /\ real_ge (X y) a) =
    (y IN prob_carrier p /\ ~(y IN prob_carrier p /\ real_lt (X y) a)) [4]
    proof
      let y be A;
      y IN prob_carrier p
      ==> (y IN prob_carrier p /\ real_ge (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_lt (X y) a)) [5]
      proof
        assume y IN prob_carrier p [6];
        real_ge (X y) a = ~real_lt (X y) a [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,7;
      ~(y IN prob_carrier p)
      ==> (y IN prob_carrier p /\ real_ge (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_lt (X y) a)) [8]
      proof
        assume ~(y IN prob_carrier p) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN prob_carrier p")),3,5,8;
    !x.
    (x IN prob_carrier p /\ real_ge (X x) a) =
    (x IN prob_carrier p /\ ~(x IN prob_carrier p /\ real_lt (X x) a)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:A")),3,4;
    {x | x IN prob_carrier p /\ real_ge (X x) a} =
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_lt (X x) a} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_DIFF; IN_ELIM_THM]),3,10;
    {x | x IN prob_carrier p /\ real_lt (X x) a} IN prob_events p [12]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RV_PREIMAGE_LT]),3;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_lt (X x) a} IN
    prob_events p [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ X x >= a} =\n     prob_carrier p DIFF {x | x IN prob_carrier p /\\ X x < a}")
  SUBST1_TAC),3,11,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RV_PREIMAGE_GT = Miz3_inline.prove
 (`!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x > a} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:112:4:RV_PREIMAGE_GT:0", {miz|!(p :(A)prob_space) X a.
    random_variable (p :(A)prob_space) X
    ==> {x | x IN prob_carrier (p :(A)prob_space) /\ real_gt (X x) a} IN
        prob_events (p :(A)prob_space) [1]
proof
  !X a (p :(A)prob_space).
      random_variable (p :(A)prob_space) X
      ==> {x | x IN prob_carrier (p :(A)prob_space) /\ real_gt (X x) a} IN
          prob_events (p :(A)prob_space) [2]
  proof
    let X be A->real;
    let a be real;
    let p be (A)prob_space;
    assume random_variable p X [3];
    !y.
    (y IN prob_carrier p /\ real_gt (X y) a) =
    (y IN prob_carrier p /\ ~(y IN prob_carrier p /\ real_le (X y) a)) [4]
    proof
      let y be A;
      y IN prob_carrier p
      ==> (y IN prob_carrier p /\ real_gt (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_le (X y) a)) [5]
      proof
        assume y IN prob_carrier p [6];
        real_gt (X y) a = ~real_le (X y) a [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,7;
      ~(y IN prob_carrier p)
      ==> (y IN prob_carrier p /\ real_gt (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_le (X y) a)) [8]
      proof
        assume ~(y IN prob_carrier p) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN prob_carrier p")),3,5,8;
    !x.
    (x IN prob_carrier p /\ real_gt (X x) a) =
    (x IN prob_carrier p /\ ~(x IN prob_carrier p /\ real_le (X x) a)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:A")),3,4;
    {x | x IN prob_carrier p /\ real_gt (X x) a} =
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_le (X x) a} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_DIFF; IN_ELIM_THM]),3,10;
    {x | x IN prob_carrier p /\ real_le (X x) a} IN prob_events p [12]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RV_PREIMAGE_LE]),3;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_le (X x) a} IN
    prob_events p [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ X x > a} =\n     prob_carrier p DIFF {x | x IN prob_carrier p /\\ X x <= a}")
  SUBST1_TAC),3,11,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RV_PREIMAGE_REAL_INTERVAL = Miz3_inline.prove
 (`!p (X:A->real) a b.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x IN real_interval(a,b)} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:127:4:RV_PREIMAGE_REAL_INTERVAL:0", {miz|!(p :(A)prob_space) X a b.
    random_variable (p :(A)prob_space) X
    ==> {x | x IN prob_carrier (p :(A)prob_space) /\
             X x IN open_real_interval (a,b)} IN
        prob_events (p :(A)prob_space) [1]
proof
  !X a b (p :(A)prob_space).
      random_variable (p :(A)prob_space) X
      ==> {x | x IN prob_carrier (p :(A)prob_space) /\
               X x IN open_real_interval (a,b)} IN
          prob_events (p :(A)prob_space) [2]
  proof
    let X be A->real;
    let a b be real;
    let p be (A)prob_space;
    assume random_variable p X [3];
    !y.
    (y IN prob_carrier p /\ real_lt a (X y) /\ real_lt (X y) b) =
    ((y IN prob_carrier p /\ real_gt (X y) a) /\
    y IN prob_carrier p /\
    real_lt (X y) b) [4]
    proof
      let y be A;
      y IN prob_carrier p
      ==> (y IN prob_carrier p /\ real_lt a (X y) /\ real_lt (X y) b) =
          ((y IN prob_carrier p /\ real_gt (X y) a) /\
           y IN prob_carrier p /\
           real_lt (X y) b) [5]
      proof
        assume y IN prob_carrier p [6];
        (real_lt a (X y) /\ real_lt (X y) b) =
        (real_gt (X y) a /\ real_lt (X y) b) [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,6,7;
      ~(y IN prob_carrier p)
      ==> (y IN prob_carrier p /\ real_lt a (X y) /\ real_lt (X y) b) =
          ((y IN prob_carrier p /\ real_gt (X y) a) /\
           y IN prob_carrier p /\
           real_lt (X y) b) [8]
      proof
        assume ~(y IN prob_carrier p) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),3,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN prob_carrier p")),3,5,8;
    !x.
    (x IN prob_carrier p /\ real_lt a (X x) /\ real_lt (X x) b) =
    ((x IN prob_carrier p /\ real_gt (X x) a) /\
    x IN prob_carrier p /\
    real_lt (X x) b) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:A")),3,4;
    {x | x IN prob_carrier p /\ X x IN open_real_interval (a,b)} =
    {x | x IN prob_carrier p /\ real_gt (X x) a} INTER
    {x | x IN prob_carrier p /\ real_lt (X x) b} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL]),3,10;
    {x | x IN prob_carrier p /\ real_gt (X x) a} IN prob_events p /\
    {x | x IN prob_carrier p /\ real_lt (X x) b} IN prob_events p [12]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RV_PREIMAGE_GT; RV_PREIMAGE_LT]),3;
    {x | x IN prob_carrier p /\ real_gt (X x) a} INTER
    {x | x IN prob_carrier p /\ real_lt (X x) b} IN
    prob_events p [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),3,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ X x IN real_interval(a,b)} =\n     {x | x IN prob_carrier p /\\ X x > a} INTER\n     {x | x IN prob_carrier p /\\ X x < b}")
  SUBST1_TAC),3,11,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Every real-open set is a countable union of open intervals (real line).   *)
let REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL = Miz3_inline.prove
 (`!s:real->bool.
       real_open s
       ==> ?D. COUNTABLE D /\
               (!i. i IN D ==> i SUBSET s /\ ?a b. i = real_interval(a,b)) /\
               UNIONS D = s`,
  ("@binding:Probability/random_variables.ml:144:4:REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL:0", {miz|!s. (real_open s
==> (exists D.
         COUNTABLE D /\
         (forall i.
              i IN D
              ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))) /\
         UNIONS D = s))
proof
  let s be real->bool;
  open (IMAGE lift s)
  ==> (exists D.
           COUNTABLE D /\
           (forall i.
                i IN D
                ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))) /\
           UNIONS D = s) [sufficient]
  proof
    assume open (IMAGE lift s) [hyp];
    exists D.
        COUNTABLE D /\
        (forall i.
             i IN D
             ==> i SUBSET IMAGE lift s /\ (exists a b. i = interval (a,b))) /\
        UNIONS D = IMAGE lift s [fact] by MATCH_MP OPEN_COUNTABLE_UNION_OPEN_INTERVALS, hyp;
    now [sufficient3]
      let D be (real^1->bool)->bool;
      assume COUNTABLE D [hyp2];
      assume forall i.
          i IN D
          ==> i SUBSET IMAGE lift s /\ (exists a b. i = interval (a,b)) [hyp3];
      assume UNIONS D = IMAGE lift s [hyp4];
      thus exists D.
          COUNTABLE D /\
          (forall i.
               i IN D ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))) /\
          UNIONS D = s
      proof
        take IMAGE (IMAGE drop) D;
        (forall i.
             i IN IMAGE (IMAGE drop) D
             ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))) /\
        UNIONS (IMAGE (IMAGE drop) D) = s [sufficient4]
        proof
          thus forall i.
              i IN IMAGE (IMAGE drop) D
              ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))
          proof
            now [sufficient7]
              let j be real^1->bool;
              thus j IN D
              ==> IMAGE drop j SUBSET s /\
                  (exists a b. IMAGE drop j = real_interval (a,b))
              proof
                assume j IN D [hyp5];
                j IN D ==> j SUBSET IMAGE lift s /\ (exists a b. j = interval (a,b)) [fact2] by SPEC `j:real^1->bool`, hyp3;
                now [sufficient10]
                  let a b be real^1;
                  assume interval (a,b) IN D [hyp6];
                  assume interval (a,b) SUBSET IMAGE lift s [hyp7];
                  thus IMAGE drop (interval (a,b)) SUBSET s /\
                  (exists a' b'. IMAGE drop (interval (a,b)) = real_interval (a',b'))
                  proof
                    real_interval (drop a,drop b) SUBSET s /\
                    (exists a' b'. real_interval (drop a,drop b) = real_interval (a',b')) [sufficient11]
                    proof
                      thus real_interval (drop a,drop b) SUBSET s
                      proof
                        IMAGE drop (interval (a,b)) SUBSET IMAGE drop (IMAGE lift s) [fact3] by MATCH_MP
                          (SET_RULE
                             `j SUBSET IMAGE lift s
                               ==> IMAGE drop j SUBSET IMAGE drop (IMAGE lift s)`), hyp7;
                        IMAGE drop (interval (a,b)) SUBSET IMAGE drop (IMAGE lift s)
                        ==> real_interval (drop a,drop b) SUBSET s [sufficient12] by REWRITE_TAC [IMAGE_DROP_INTERVAL; GSYM IMAGE_o; o_DEF; LIFT_DROP; IMAGE_ID];
                      qed by MATCH_MP_TAC, sufficient12, fact3;
                      thus exists a' b'. real_interval (drop a,drop b) = real_interval (a',b') by MESON_TAC [], hyp, hyp2, hyp4, hyp6, hyp7;
                    end;
                  qed by REWRITE_TAC [IMAGE_DROP_INTERVAL], sufficient11;
                end;
                j SUBSET IMAGE lift s /\ (exists a b. j = interval (a,b))
                ==> IMAGE drop j SUBSET s /\
                    (exists a b. IMAGE drop j = real_interval (a,b)) [sufficient9] by DISCH_THEN
                  (CONJUNCTS_THEN2 ASSUME_TAC
                     (X_CHOOSE_THEN `a:real^1`
                        (X_CHOOSE_THEN `b:real^1` SUBST_ALL_TAC))), hyp, hyp2, hyp4, hyp5, sufficient10;
                (j IN D ==> j SUBSET IMAGE lift s /\ (exists a b. j = interval (a,b)))
                ==> IMAGE drop j SUBSET s /\
                    (exists a b. IMAGE drop j = real_interval (a,b)) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp2, hyp4, hyp5, sufficient9;
              qed by MATCH_MP_TAC, sufficient8, fact2;
            end;
            forall x.
                x IN D
                ==> IMAGE drop x SUBSET s /\
                    (exists a b. IMAGE drop x = real_interval (a,b)) [sufficient6] by X_GEN_TAC `j:real^1->bool`, hyp, hyp2, hyp3, hyp4, sufficient7;
          qed by REWRITE_TAC [FORALL_IN_IMAGE], sufficient6;
          thus UNIONS (IMAGE (IMAGE drop) D) = s
          proof
            IMAGE drop (UNIONS D) = s [sufficient5] by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [GSYM IMAGE_o; o_DEF; LIFT_DROP; IMAGE_ID]), hyp, hyp2, hyp3, hyp4;
          qed by REWRITE_TAC [GSYM IMAGE_UNIONS], sufficient5;
        end;
      qed by ASM_SIMP_TAC [COUNTABLE_IMAGE], hyp, hyp2, hyp3, hyp4, sufficient4;
    end;
    (exists D.
         COUNTABLE D /\
         (forall i.
              i IN D
              ==> i SUBSET IMAGE lift s /\ (exists a b. i = interval (a,b))) /\
         UNIONS D = IMAGE lift s)
    ==> (exists D.
             COUNTABLE D /\
             (forall i.
                  i IN D
                  ==> i SUBSET s /\ (exists a b. i = real_interval (a,b))) /\
             UNIONS D = s) [sufficient2] by DISCH_THEN
      (X_CHOOSE_THEN `D:(real^1->bool)->bool` STRIP_ASSUME_TAC), hyp, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact;
qed by REWRITE_TAC [REAL_OPEN], sufficient;
|miz}));;

(* The open base case: preimage of any real-open set is an event.            *)
let RV_PREIMAGE_REAL_OPEN = Miz3_inline.prove
 (`!p (X:A->real) t.
     random_variable p X /\ real_open t
     ==> {x | x IN prob_carrier p /\ X x IN t} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:170:4:RV_PREIMAGE_REAL_OPEN:0", {miz|!(p:(A)prob_space) X t. (random_variable p X /\ real_open t
==> {x | x IN prob_carrier p /\ X x IN t} IN prob_events p)
proof
  let p be (A)prob_space;
  let X be A->real;
  let t be real->bool;
  assume random_variable p X /\ real_open t [hyp];
  random_variable p X [part] by MESON_TAC, hyp;
  real_open t [part2] by MESON_TAC, hyp;
  exists D.
      COUNTABLE D /\
      (forall i.
           i IN D ==> i SUBSET t /\ (exists a b. i = real_interval (a,b))) /\
      UNIONS D = t [fact] by MATCH_MP REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL, part2;
  now [sufficient2]
    let D be (real->bool)->bool;
    assume COUNTABLE D [hyp2];
    assume forall i.
        i IN D ==> i SUBSET t /\ (exists a b. i = real_interval (a,b)) [hyp3];
    assume UNIONS D = t [hyp4];
    thus {x | x IN prob_carrier p /\ X x IN t} IN prob_events p
    proof
      {x | x IN prob_carrier p /\ X x IN UNIONS D} =
      UNIONS (IMAGE (\i. {x | x IN prob_carrier p /\ X x IN i}) D) [first] by (REWRITE_TAC [UNIONS_IMAGE; UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN SET_TAC []), part, part2, hyp2, hyp3;
      UNIONS (IMAGE (\i. {x | x IN prob_carrier p /\ X x IN i}) D) IN
      prob_events p [second]
      proof
        now [sufficient7]
          let i be real->bool;
          thus i IN D ==> {x | x IN prob_carrier p /\ X x IN i} IN prob_events p
          proof
            assume i IN D [hyp5];
            i IN D ==> i SUBSET t /\ (exists a b. i = real_interval (a,b)) [fact2] by SPEC `i:real->bool`, hyp3;
            now [sufficient11]
              let a b be real;
              thus {x | x IN prob_carrier p /\ X x IN real_interval (a,b)} IN
              prob_events p by ASM_SIMP_TAC [RV_PREIMAGE_REAL_INTERVAL], part;
            end;
            (exists a b. i = real_interval (a,b))
            ==> {x | x IN prob_carrier p /\ X x IN i} IN prob_events p [sufficient10] by DISCH_THEN
              (X_CHOOSE_THEN `a:real`
                 (X_CHOOSE_THEN `b:real` SUBST1_TAC)), part, part2, hyp2, hyp5, sufficient11;
            i SUBSET t /\ (exists a b. i = real_interval (a,b))
            ==> {x | x IN prob_carrier p /\ X x IN i} IN prob_events p [sufficient9] by DISCH_THEN ((o) MP_TAC CONJUNCT2), part, part2, hyp2, hyp5, sufficient10;
            (i IN D ==> i SUBSET t /\ (exists a b. i = real_interval (a,b)))
            ==> {x | x IN prob_carrier p /\ X x IN i} IN prob_events p [sufficient8] by ASM_REWRITE_TAC [], part, part2, hyp2, hyp5, sufficient9;
          qed by MATCH_MP_TAC, sufficient8, fact2;
        end;
        forall x.
            x IN D
            ==> {x' | x' IN prob_carrier p /\ X x' IN x} IN prob_events p [sufficient6] by X_GEN_TAC `i:real->bool`, part, part2, hyp2, hyp3, sufficient7;
        IMAGE (\i. {x | x IN prob_carrier p /\ X x IN i}) D SUBSET
        prob_events p [sufficient5] by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient6;
        IMAGE (\i. {x | x IN prob_carrier p /\ X x IN i}) D SUBSET
        prob_events p /\
        COUNTABLE (IMAGE (\i. {x | x IN prob_carrier p /\ X x IN i}) D) [sufficient4] by ASM_SIMP_TAC [COUNTABLE_IMAGE], part, part2, hyp2, hyp3, sufficient5;
      qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient4;
      {x | x IN prob_carrier p /\ X x IN UNIONS D} IN prob_events p [sufficient3] by SUBGOAL_THEN
        `{x:A | x IN prob_carrier p /\ X x IN UNIONS D} =
           UNIONS (IMAGE (\i:real->bool. {x:A | x IN prob_carrier p /\ X x IN i}) D)`
        SUBST1_TAC, part, part2, hyp2, hyp3, first, second;
    qed by FIRST_X_ASSUM ((o) SUBST1_TAC SYM), part, part2, hyp2, hyp3, hyp4, sufficient3;
  end;
  (exists D.
       COUNTABLE D /\
       (forall i.
            i IN D
            ==> i SUBSET t /\ (exists a b. i = real_interval (a,b))) /\
       UNIONS D = t)
  ==> {x | x IN prob_carrier p /\ X x IN t} IN prob_events p [sufficient] by DISCH_THEN
    (X_CHOOSE_THEN `D:(real->bool)->bool` STRIP_ASSUME_TAC), part, part2, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* Main characterization: random variable iff all Borel preimages are events.*)
let RANDOM_VARIABLE_PREIMAGE_BOREL_IN = Miz3_inline.prove
 (`!p (X:A->real).
     random_variable p X <=>
     !b. borel_in euclideanreal b
         ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:195:4:RANDOM_VARIABLE_PREIMAGE_BOREL_IN:0", {miz|!(p:(A)prob_space) X. (random_variable p X <=>
(forall b.
     borel_in euclideanreal b
     ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p))
proof
  let p be (A)prob_space;
  let X be A->real;
  now [forward]
    assume random_variable p X [hyp];
    thus forall b.
        borel_in euclideanreal b
        ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p
    proof
      forall s.
          open_in euclideanreal s
          ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p [branch]
      proof
        forall s.
            real_open s
            ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p [sufficient2]
        proof
          let s be real->bool;
          assume real_open s [hyp2];
          random_variable p X /\ real_open s [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2;
        qed by MATCH_MP_TAC RV_PREIMAGE_REAL_OPEN, sufficient3;
      qed by REWRITE_TAC [GSYM REAL_OPEN_IN], sufficient2;
      forall s.
          {x | x IN prob_carrier p /\ X x IN s} IN prob_events p
          ==> {x | x IN prob_carrier p /\
                   X x IN topspace euclideanreal DIFF s} IN
              prob_events p [branch2]
      proof
        forall s.
            {x | x IN prob_carrier p /\ X x IN s} IN prob_events p
            ==> {x | x IN prob_carrier p /\ X x IN (:real) DIFF s} IN
                prob_events p [sufficient4]
        proof
          let s be real->bool;
          assume {x | x IN prob_carrier p /\ X x IN s} IN prob_events p [hyp3];
          {x | x IN prob_carrier p /\ X x IN (:real) DIFF s} =
          prob_carrier p DIFF {x | x IN prob_carrier p /\ X x IN s} [first] by (REWRITE_TAC [EXTENSION; IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN SET_TAC []), hyp, hyp3;
          prob_carrier p DIFF {x | x IN prob_carrier p /\ X x IN s} IN
          prob_events p [second] by MATCH_MP_TAC PROB_COMPL_IN_EVENTS, hyp3;
        qed by SUBGOAL_THEN
          `{x:A | x IN prob_carrier p /\ X x IN (:real) DIFF s} =
               prob_carrier p DIFF {x | x IN prob_carrier p /\ X x IN s}`
          SUBST1_TAC, hyp, hyp3, first, second;
      qed by REWRITE_TAC [TOPSPACE_EUCLIDEANREAL], sufficient4;
      forall u.
          COUNTABLE u /\
          (forall s.
               s IN u
               ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p)
          ==> {x | x IN prob_carrier p /\ X x IN UNIONS u} IN prob_events p [branch3]
      proof
        let u be (real->bool)->bool;
        assume COUNTABLE u /\
        (forall s.
             s IN u ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p) [hyp4];
        {x | x IN prob_carrier p /\ X x IN UNIONS u} =
        UNIONS (IMAGE (\s. {x | x IN prob_carrier p /\ X x IN s}) u) [first2] by (REWRITE_TAC [UNIONS_IMAGE; UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN SET_TAC []), hyp, hyp4;
        UNIONS (IMAGE (\s. {x | x IN prob_carrier p /\ X x IN s}) u) IN
        prob_events p [second2]
        proof
          IMAGE (\s. {x | x IN prob_carrier p /\ X x IN s}) u SUBSET
          prob_events p [sufficient6] by (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC []), hyp, hyp4;
          IMAGE (\s. {x | x IN prob_carrier p /\ X x IN s}) u SUBSET
          prob_events p /\
          COUNTABLE (IMAGE (\s. {x | x IN prob_carrier p /\ X x IN s}) u) [sufficient5] by ASM_SIMP_TAC [COUNTABLE_IMAGE], hyp, hyp4, sufficient6;
        qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient5;
      qed by SUBGOAL_THEN
        `{x:A | x IN prob_carrier p /\ X x IN UNIONS u} =
             UNIONS (IMAGE (\s:real->bool. {x:A | x IN prob_carrier p /\ X x IN s}) u)`
        SUBST1_TAC, hyp, hyp4, first2, second2;
      (forall s.
           open_in euclideanreal s
           ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p) /\
      (forall s.
           {x | x IN prob_carrier p /\ X x IN s} IN prob_events p
           ==> {x | x IN prob_carrier p /\
                    X x IN topspace euclideanreal DIFF s} IN
               prob_events p) /\
      (forall u.
           COUNTABLE u /\
           (forall s.
                s IN u
                ==> {x | x IN prob_carrier p /\ X x IN s} IN prob_events p)
           ==> {x | x IN prob_carrier p /\ X x IN UNIONS u} IN prob_events p) [sufficient] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
    qed by MATCH_MP_TAC borel_in_INDUCT, sufficient;
  end;
  now [backward]
    assume forall b.
        borel_in euclideanreal b
        ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p [hyp5];
    thus random_variable p X
    proof
      forall a. {x | x IN prob_carrier p /\ X x <= a} IN prob_events p [sufficient7]
      proof
        let a be real;
        borel_in euclideanreal {y | y <= a}
        ==> {x | x IN prob_carrier p /\ X x IN {y | y <= a}} IN prob_events p [fact] by SPEC `{y:real | y <= a}`, hyp5;
        borel_in euclideanreal {y | y <= a} [first3]
        proof
          closed_in euclideanreal {y | y <= a} [sufficient9] by REWRITE_TAC [GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_LE];
        qed by MATCH_MP_TAC CLOSED_IMP_BOREL_IN, sufficient9;
        {x | x IN prob_carrier p /\ X x IN {y | y <= a}} IN prob_events p
        ==> {x | x IN prob_carrier p /\ X x <= a} IN prob_events p [second3] by REWRITE_TAC [IN_ELIM_THM];
        (borel_in euclideanreal {y | y <= a}
         ==> {x | x IN prob_carrier p /\ X x IN {y | y <= a}} IN prob_events p)
        ==> {x | x IN prob_carrier p /\ X x <= a} IN prob_events p [sufficient8] by ANTS_TAC, first3, second3;
      qed by MATCH_MP_TAC, sufficient8, fact;
    qed by REWRITE_TAC [random_variable], sufficient7;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

(* Payoff: a Borel-measurable function of a random variable is a random       *)
(* variable (Williams "Probability with Martingales" 3.8).  This is the        *)
(* natural general form: the preimage of a Borel set under g is itself Borel   *)
(* (directly from the definition of borel_measurable_map), and the preimage    *)
(* of THAT under X is an event by RANDOM_VARIABLE_PREIMAGE_BOREL_IN.            *)
let RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE = Miz3_inline.prove
 (`!p (X:A->real) g.
     random_variable p X /\
     borel_measurable_map (euclideanreal,euclideanreal) g
     ==> random_variable p (\x. g(X x))`,
  ("@binding:Probability/random_variables.ml:234:4:RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE:0", {miz|!(p:(A)prob_space) X g. (random_variable p X /\
borel_measurable_map (euclideanreal,euclideanreal) g
==> random_variable p (\x. g (X x)))
proof
  let p be (A)prob_space;
  let X be A->real;
  let g be real->real;
  assume random_variable p X /\
  borel_measurable_map (euclideanreal,euclideanreal) g [hyp];
  random_variable p X [part] by MESON_TAC, hyp;
  borel_measurable_map (euclideanreal,euclideanreal) g [part2] by MESON_TAC, hyp;
  forall b.
      borel_in euclideanreal b
      ==> {x | x IN prob_carrier p /\ g (X x) IN b} IN prob_events p [sufficient]
  proof
    let b be real->bool;
    assume borel_in euclideanreal b [hyp2];
    (forall x. x IN (:real) ==> g x IN (:real)) /\
    (forall u.
         borel_in euclideanreal u
         ==> borel_in euclideanreal {x | x IN (:real) /\ g x IN u})
    ==> {x | x IN prob_carrier p /\ g (X x) IN b} IN prob_events p [sufficient3]
    proof
      assume (forall x. x IN (:real) ==> g x IN (:real)) /\
      (forall u.
           borel_in euclideanreal u
           ==> borel_in euclideanreal {x | x IN (:real) /\ g x IN u}) [hyp3];
      forall x. x IN (:real) ==> g x IN (:real) [part3] by MESON_TAC, hyp3;
      forall u.
          borel_in euclideanreal u
          ==> borel_in euclideanreal {x | x IN (:real) /\ g x IN u} [part4] by MESON_TAC, hyp3;
      borel_in euclideanreal b
      ==> borel_in euclideanreal {x | x IN (:real) /\ g x IN b} [fact] by SPEC `b:real->bool`, part4;
      borel_in euclideanreal {x | x IN (:real) /\ g x IN b}
      ==> {x | x IN prob_carrier p /\ g (X x) IN b} IN prob_events p [sufficient5]
      proof
        assume borel_in euclideanreal {x | x IN (:real) /\ g x IN b} [hyp4];
        {x | x IN prob_carrier p /\ g (X x) IN b} =
        {x | x IN prob_carrier p /\ X x IN {y | y IN (:real) /\ g y IN b}} [first] by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_UNIV];
        {x | x IN prob_carrier p /\ X x IN {y | y IN (:real) /\ g y IN b}} IN
        prob_events p [second]
        proof
          (forall b.
               borel_in euclideanreal b
               ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p)
          ==> {x | x IN prob_carrier p /\ X x IN {y | y IN (:real) /\ g y IN b}} IN
              prob_events p [sufficient7] by DISCH_THEN MATCH_MP_TAC, hyp2, part3, hyp4, hyp4;
          random_variable p X
          ==> {x | x IN prob_carrier p /\ X x IN {y | y IN (:real) /\ g y IN b}} IN
              prob_events p [sufficient6] by REWRITE_TAC [RANDOM_VARIABLE_PREIMAGE_BOREL_IN], sufficient7;
        qed by MATCH_MP_TAC, sufficient6, part;
      qed by SUBGOAL_THEN
        `{x:A | x IN prob_carrier p /\ (g:real->real) (X x) IN b} =
           {x:A | x IN prob_carrier p /\ X x IN {y:real | y IN (:real) /\ g y IN b}}`
        SUBST1_TAC, part, hyp2, part3, hyp4, first, second;
      (borel_in euclideanreal b
       ==> borel_in euclideanreal {x | x IN (:real) /\ g x IN b})
      ==> {x | x IN prob_carrier p /\ g (X x) IN b} IN prob_events p [sufficient4] by ASM_REWRITE_TAC [], part, hyp2, part3, sufficient5;
    qed by MATCH_MP_TAC, sufficient4, fact;
    (forall x.
         x IN topspace euclideanreal ==> g x IN topspace euclideanreal) /\
    (forall u.
         borel_in euclideanreal u
         ==> borel_in euclideanreal
             {x | x IN topspace euclideanreal /\ g x IN u})
    ==> {x | x IN prob_carrier p /\ g (X x) IN b} IN prob_events p [sufficient2] by REWRITE_TAC [TOPSPACE_EUCLIDEANREAL], sufficient3;
  qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [borel_measurable_map])), part, part2, hyp2, sufficient2;
qed by REWRITE_TAC [RANDOM_VARIABLE_PREIMAGE_BOREL_IN], sufficient;
|miz}));;

(* A continuous function of a random variable is a random variable -- now an   *)
(* immediate corollary, since continuous maps are Borel measurable.            *)
let RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE = Miz3_inline.prove
 (`!p (X:A->real) g.
     random_variable p X /\ continuous_map (euclideanreal,euclideanreal) g
     ==> random_variable p (\x. g(X x))`,
  ("@binding:Probability/random_variables.ml:257:4:RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE:0", {miz|!(p:(A)prob_space) X g. (random_variable p X /\ continuous_map (euclideanreal,euclideanreal) g
==> random_variable p (\x. g (X x)))
proof
  let p be (A)prob_space;
  let X be A->real;
  let g be real->real;
  assume random_variable p X /\ continuous_map (euclideanreal,euclideanreal) g [hyp];
  random_variable p X /\
  borel_measurable_map (euclideanreal,euclideanreal) g [sufficient] by ASM_SIMP_TAC [CONTINUOUS_IMP_BOREL_MEASURABLE_MAP], hyp;
qed by MATCH_MP_TAC RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Closure under pointwise sequential limits.                                *)
(*                                                                           *)
(* If X n is a random variable for each n and X n x -> L x pointwise on the  *)
(* carrier, then L is a random variable.  The level set {L > a} is expressed *)
(* through countable set operations on the {X n >= a + 1/(j+1)} events       *)
(* (Williams "Probability with Martingales" 3.x).                            *)
(* ------------------------------------------------------------------------- *)

(* Characterization by open rays: it suffices that every {X > a} is an event. *)
(* (Named _SUFFICIENT to distinguish from the forward RV_PREIMAGE_GT.)        *)
let RANDOM_VARIABLE_GT_SUFFICIENT = Miz3_inline.prove
 (`!p (X:A->real).
     (!a. {x | x IN prob_carrier p /\ X x > a} IN prob_events p)
     ==> random_variable p X`,
  ("@binding:Probability/random_variables.ml:276:4:RANDOM_VARIABLE_GT_SUFFICIENT:0", {miz|!p X.
    (!a.
         {(x :A) | (x :A) IN prob_carrier p /\ real_gt (X (x :A)) a} IN
         prob_events p)
    ==> random_variable p X [1]
proof
  let p be (A)prob_space;
  let X be A->real;
  assume !a.
             {x | x IN prob_carrier p /\ real_gt (X x) a} IN
             prob_events p [2];
  !a. {x | x IN prob_carrier p /\ real_le (X x) a} IN prob_events p [3]
  proof
    let a be real;
    !y.
    (y IN prob_carrier p /\ real_le (X y) a) =
    (y IN prob_carrier p /\ ~(y IN prob_carrier p /\ real_gt (X y) a)) [4]
    proof
      let y be A;
      y IN prob_carrier p
      ==> (y IN prob_carrier p /\ real_le (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_gt (X y) a)) [5]
      proof
        assume y IN prob_carrier p [6];
        real_le (X y) a = ~real_gt (X y) a [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,6;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,6,7;
      ~(y IN prob_carrier p)
      ==> (y IN prob_carrier p /\ real_le (X y) a) =
          (y IN prob_carrier p /\
           ~(y IN prob_carrier p /\ real_gt (X y) a)) [8]
      proof
        assume ~(y IN prob_carrier p) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(y:A) IN prob_carrier p")),2,5,8;
    !x.
    (x IN prob_carrier p /\ real_le (X x) a) =
    (x IN prob_carrier p /\ ~(x IN prob_carrier p /\ real_gt (X x) a)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:A")),2,4;
    {x | x IN prob_carrier p /\ real_le (X x) a} =
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_gt (X x) a} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_DIFF; IN_ELIM_THM]),2,10;
    {x | x IN prob_carrier p /\ real_gt (X x) a} IN prob_events p [12]
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC []),2;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ real_gt (X x) a} IN
    prob_events p [13]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC PROB_COMPL_IN_EVENTS),2,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ X x <= a} =\n     prob_carrier p DIFF {x | x IN prob_carrier p /\\ X x > a}")
  SUBST1_TAC),2,11,13;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [random_variable]),2,3;
|miz}));;

(* The level set of a pointwise limit, via countable unions/intersections.    *)
let RV_LIMIT_GT_EQ = Miz3_inline.prove
 (`!p (X:num->A->real) L a.
     (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
     ==> {x | x IN prob_carrier p /\ L x > a} =
         UNIONS {INTERS {{x | x IN prob_carrier p /\ X n x >= a + inv(&j + &1)}
                         | n IN from N} | j,N | T}`,
  ("@binding:Probability/random_variables.ml:291:4:RV_LIMIT_GT_EQ:0", {miz|!(p:(A)prob_space) (X:num->A->real) (L:A->real) (a:real).
    (!(x:A).
         (x:A) IN
         (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space)
         ==> ((\(n:num). (X:num->A->real) (n:num) (x:A)) --->
              (L:A->real) (x:A))
             (sequentially:(num)net))
    ==> {(x:A) | (x:A) IN
                 (prob_carrier:(A)prob_space->A->bool)
                 (p:(A)prob_space) /\
                 (real_gt:real->real->bool) ((L:A->real) (x:A))
                 (a:real)} =
        (UNIONS:((A->bool)->bool)->A->bool)
        {(INTERS:((A->bool)->bool)->A->bool)
         {{(x:A) | (x:A) IN
                   (prob_carrier:(A)prob_space->A->bool)
                   (p:(A)prob_space) /\
                   (real_ge:real->real->bool)
                   ((X:num->A->real) (n:num) (x:A))
                   ((real_add:real->real->real) (a:real)
                   ((real_inv:real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real) (j:num))
                   ((real_of_num:num->real) 1))))} | (n:num) IN
                                                     (from:num->num->bool)
                                                     (N:num)} | (j:num),
        (N:num) | (T:bool)} [1]
proof
  !(L:A->real) (p:(A)prob_space) (X:num->A->real) (a:real).
      (!(x:A).
           (x:A) IN
           (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space)
           ==> ((\(n:num). (X:num->A->real) (n:num) (x:A)) --->
                (L:A->real) (x:A))
               (sequentially:(num)net))
      ==> {(x:A) | (x:A) IN
                   (prob_carrier:(A)prob_space->A->bool)
                   (p:(A)prob_space) /\
                   (real_gt:real->real->bool) ((L:A->real) (x:A))
                   (a:real)} =
          (UNIONS:((A->bool)->bool)->A->bool)
          {(INTERS:((A->bool)->bool)->A->bool)
           {{(x:A) | (x:A) IN
                     (prob_carrier:(A)prob_space->A->bool)
                     (p:(A)prob_space) /\
                     (real_ge:real->real->bool)
                     ((X:num->A->real) (n:num) (x:A))
                     ((real_add:real->real->real) (a:real)
                     ((real_inv:real->real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real) (j:num))
                     ((real_of_num:num->real) 1))))} | (n:num) IN
                                                       (from:num->num->bool)
                                                       (N:num)} | (j:num),
          (N:num) | (T:bool)} [2]
  proof
    let L be A->real;
    let p be (A)prob_space;
    let X be num->A->real;
    let a be real;
    assume !x.
               x IN prob_carrier p
               ==> ((\n. X n x) ---> L x) sequentially [3];
    !(y:A).
    ((y:A) IN
    {(x:A) | (x:A) IN
        (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) /\
        (real_gt:real->real->bool) ((L:A->real) (x:A)) (a:real)}) =
    ((y:A) IN
    (UNIONS:((A->bool)->bool)->A->bool)
    {(INTERS:((A->bool)->bool)->A->bool)
    {{(x:A) | (x:A) IN
          (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) /\
          (real_ge:real->real->bool) ((X:num->A->real) (n:num) (x:A))
          ((real_add:real->real->real) (a:real)
          ((real_inv:real->real)
          ((real_add:real->real->real)
           ((real_of_num:num->real) (j:num))
          ((real_of_num:num->real) 1))))} | (n:num) IN
                                            (from:num->num->bool)
                                            (N:num)} | (j:num),(N:num) | 
    (T:bool)}) [4]
    proof
      let y be A;
      real_gt (L y) a
      ==> y IN prob_carrier p
      ==> (?j N.
               !n.
                   N <= n
                   ==> y IN prob_carrier p /\
                       real_ge (X n y)
                       (real_add a
                       (real_inv
                       (real_add (real_of_num j) (real_of_num 1))))) [5]
      proof
        assume real_gt (L y) a [6];
        assume y IN prob_carrier p [7];
        (!e.
             real_lt (real_of_num 0) e
             ==> (?N.
                      !n.
                          N <= n
                          ==> real_lt
                              (real_abs (real_sub (X n y) (L y)))
                              e))
        ==> (?j N.
                 !n.
                     N <= n
                     ==> y IN prob_carrier p /\
                         real_ge (X n y)
                         (real_add a
                         (real_inv
                         (real_add (real_of_num j) (real_of_num 1))))) [8]
        proof
          assume !e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n.
                                  N <= n
                                  ==> real_lt
                                      (real_abs
                                      (real_sub (X n y) (L y)))
                                      e) [9];
          real_lt (real_of_num 0) (real_sub (L y) a) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""; "lim"] (ASM_REAL_ARITH_TAC),3,7,6,9;
          ?j.
              ~(j = 0) /\
              real_lt (real_of_num 0) (real_inv (real_of_num j)) /\
              real_lt (real_inv (real_of_num j)) (real_sub (L y) a) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"] 1 (REWRITE_TAC [GSYM REAL_ARCH_INV]),3,7,6,9,10;
          !j.
              real_lt (real_inv (real_of_num j)) (real_sub (L y) a)
              ==> real_lt (real_of_num 0) (real_inv (real_of_num j))
              ==> ~(j = 0)
              ==> (?j N.
                       !n.
                           N <= n
                           ==> y IN prob_carrier p /\
                               real_ge (X n y)
                               (real_add a
                               (real_inv
                               (real_add (real_of_num j)
                               (real_of_num 1))))) [12]
          proof
            let j be num;
            assume real_lt (real_inv (real_of_num j))
                   (real_sub (L y) a) [13];
            assume real_lt (real_of_num 0) (real_inv (real_of_num j)) [14];
            assume ~(j = 0) [15];
            0 < j /\ j <= j + 1 [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; "lim"; ""; ""; ""] (ASM_ARITH_TAC),3,7,6,9,15,14,13;
            real_lt (real_of_num 0) (real_of_num j) /\
            real_le (real_of_num j)
            (real_add (real_of_num j) (real_of_num 1)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE; REAL_OF_NUM_ADD]),3,7,6,9,15,14,13,16;
            real_le
            (real_inv (real_add (real_of_num j) (real_of_num 1)))
            (real_inv (real_of_num j)) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),3,7,6,9,15,14,13,17;
            real_le
            (real_inv (real_add (real_of_num j) (real_of_num 1)))
            (real_inv (real_of_num j))
            ==> real_lt (real_of_num 0)
                (real_sub (L y)
                (real_add a
                (real_inv (real_add (real_of_num j) (real_of_num 1))))) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; "lim"; ""; ""; ""] (ASM_REAL_ARITH_TAC),3,7,6,9,15,14,13;
            real_lt (real_of_num 0)
            (real_sub (L y)
            (real_add a
            (real_inv (real_add (real_of_num j) (real_of_num 1))))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inv(&j + &1) <= inv(&j)") MP_TAC),3,7,6,9,15,14,13,18,19;
            real_lt (real_of_num 0)
            (real_sub (L y)
            (real_add a
            (real_inv (real_add (real_of_num j) (real_of_num 1)))))
            ==> (?j N.
                     !n.
                         N <= n
                         ==> y IN prob_carrier p /\
                             real_ge (X n y)
                             (real_add a
                             (real_inv
                             (real_add (real_of_num j) (real_of_num 1))))) [21]
            proof
              assume real_lt (real_of_num 0)
                     (real_sub (L y)
                     (real_add a
                     (real_inv
                     (real_add (real_of_num j) (real_of_num 1))))) [22];
              !N.
                  (!n.
                       N <= n
                       ==> real_lt (real_abs (real_sub (X n y) (L y)))
                           (real_sub (L y)
                           (real_add a
                           (real_inv
                           (real_add (real_of_num j) (real_of_num 1))))))
                  ==> (?j N.
                           !n.
                               N <= n
                               ==> real_ge (X n y)
                                   (real_add a
                                   (real_inv
                                   (real_add (real_of_num j)
                                   (real_of_num 1))))) [23]
              proof
                let N be num;
                assume !n.
                           N <= n
                           ==> real_lt
                               (real_abs (real_sub (X n y) (L y)))
                               (real_sub (L y)
                               (real_add a
                               (real_inv
                               (real_add (real_of_num j)
                               (real_of_num 1))))) [24];
                !n.
                    N <= n
                    ==> real_ge (X n y)
                        (real_add a
                        (real_inv
                        (real_add (real_of_num j) (real_of_num 1)))) [25]
                proof
                  let n be num;
                  N <= n
                  ==> real_ge (X n y)
                      (real_add a
                      (real_inv
                      (real_add (real_of_num j) (real_of_num 1)))) [26]
                  proof
                    assume N <= n [27];
                    real_lt (real_abs (real_sub (X n y) (L y)))
                    (real_sub (L y)
                    (real_add a
                    (real_inv
                    (real_add (real_of_num j) (real_of_num 1)))))
                    ==> real_ge (X n y)
                        (real_add a
                        (real_inv
                        (real_add (real_of_num j) (real_of_num 1)))) [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,7,6,15,14,13,22,27;
                    (N <= n
                     ==> real_lt (real_abs (real_sub (X n y) (L y)))
                         (real_sub (L y)
                         (real_add a
                         (real_inv
                         (real_add (real_of_num j) (real_of_num 1))))))
                    ==> real_ge (X n y)
                        (real_add a
                        (real_inv
                        (real_add (real_of_num j) (real_of_num 1)))) [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,15,14,13,22,27,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "ev"; ""] 1 (REMOVE_THEN "ev" ((o) MP_TAC (SPEC (parse_term "n:num")))),3,7,6,15,14,13,22,24,27,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "ev"] 1 (DISCH_TAC),3,7,6,15,14,13,22,24,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; "ev"] 1 (MAP_EVERY EXISTS_TAC [parse_term "j:num"; parse_term "N:num"]),3,7,6,15,14,13,22,24,25;
              (?N.
                   !n.
                       N <= n
                       ==> real_lt (real_abs (real_sub (X n y) (L y)))
                           (real_sub (L y)
                           (real_add a
                           (real_inv
                           (real_add (real_of_num j) (real_of_num 1))))))
              ==> (?j N.
                       !n.
                           N <= n
                           ==> real_ge (X n y)
                               (real_add a
                               (real_inv
                               (real_add (real_of_num j)
                               (real_of_num 1))))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") (LABEL_TAC "ev"))),3,7,6,15,14,13,22,23;
              (real_lt (real_of_num 0)
               (real_sub (L y)
               (real_add a
               (real_inv (real_add (real_of_num j) (real_of_num 1)))))
               ==> (?N.
                        !n.
                            N <= n
                            ==> real_lt
                                (real_abs (real_sub (X n y) (L y)))
                                (real_sub (L y)
                                (real_add a
                                (real_inv
                                (real_add (real_of_num j)
                                (real_of_num 1)))))))
              ==> (?j N.
                       !n.
                           N <= n
                           ==> y IN prob_carrier p /\
                               real_ge (X n y)
                               (real_add a
                               (real_inv
                               (real_add (real_of_num j)
                               (real_of_num 1))))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,6,15,14,13,22,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"; ""; ""; ""; ""] 1 (REMOVE_THEN "lim"
  ((o) MP_TAC (SPEC (parse_term "L(y:A) - (a + inv(&j + &1))")))),3,7,6,9,15,14,13,22,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < L(y:A) - (a + inv(&j + &1))") ASSUME_TAC),3,7,6,9,15,14,13,20,21;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; "lim"] 2 (SUBGOAL_THEN
  (parse_term "?j. ~(j = 0) /\\ &0 < inv(&j) /\\ inv(&j) < L(y:A) - a")
  STRIP_ASSUME_TAC),3,7,6,9,11,12;
        ((\n. X n y) ---> L y) sequentially
        ==> (?j N.
                 !n.
                     N <= n
                     ==> y IN prob_carrier p /\
                         real_ge (X n y)
                         (real_add a
                         (real_inv
                         (real_add (real_of_num j) (real_of_num 1))))) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REALLIM_SEQUENTIALLY]),3,7,6,8;
        (y IN prob_carrier p ==> ((\n. X n y) ---> L y) sequentially)
        ==> (?j N.
                 !n.
                     N <= n
                     ==> y IN prob_carrier p /\
                         real_ge (X n y)
                         (real_add a
                         (real_inv
                         (real_add (real_of_num j) (real_of_num 1))))) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),3,7,6,7,32;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (ISPEC (parse_term "y:A")))),3,7,6,33;
      y IN prob_carrier p /\ real_gt (L y) a
      ==> (?j N.
               !n.
                   N <= n
                   ==> y IN prob_carrier p /\
                       real_ge (X n y)
                       (real_add a
                       (real_inv
                       (real_add (real_of_num j) (real_of_num 1))))) [34]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),3,5;
      !N j.
          (!n.
               N <= n
               ==> y IN prob_carrier p /\
                   real_ge (X n y)
                   (real_add a
                   (real_inv
                   (real_add (real_of_num j) (real_of_num 1)))))
          ==> y IN prob_carrier p /\ real_gt (L y) a [35]
      proof
        let N j be num;
        assume !n.
                   N <= n
                   ==> y IN prob_carrier p /\
                       real_ge (X n y)
                       (real_add a
                       (real_inv
                       (real_add (real_of_num j) (real_of_num 1)))) [36];
        y IN prob_carrier p /\
        real_ge (X N y)
        (real_add a
        (real_inv (real_add (real_of_num j) (real_of_num 1))))
        ==> y IN prob_carrier p [37]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),3;
        (N <= N
         ==> y IN prob_carrier p /\
             real_ge (X N y)
             (real_add a
             (real_inv (real_add (real_of_num j) (real_of_num 1)))))
        ==> y IN prob_carrier p [38]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_REFL]),3,37;
        y IN prob_carrier p [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "N:num")))),3,36,38;
        y IN prob_carrier p ==> y IN prob_carrier p /\ real_gt (L y) a [40]
        proof
          assume y IN prob_carrier p [41];
          !n.
              N <= n
              ==> real_le
                  (real_add a
                  (real_inv (real_add (real_of_num j) (real_of_num 1))))
                  (X n y) [42]
          proof
            let n be num;
            N <= n
            ==> real_le
                (real_add a
                (real_inv (real_add (real_of_num j) (real_of_num 1))))
                (X n y) [43]
            proof
              assume N <= n [44];
              real_ge (X n y)
              (real_add a
              (real_inv (real_add (real_of_num j) (real_of_num 1))))
              ==> real_le
                  (real_add a
                  (real_inv (real_add (real_of_num j) (real_of_num 1))))
                  (X n y) [45]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,41,44;
              (N <= n
               ==> y IN prob_carrier p /\
                   real_ge (X n y)
                   (real_add a
                   (real_inv
                   (real_add (real_of_num j) (real_of_num 1)))))
              ==> real_le
                  (real_add a
                  (real_inv (real_add (real_of_num j) (real_of_num 1))))
                  (X n y) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,44,45;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),3,36,41,44,46;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),3,36,41,43;
          ?N.
              !n.
                  N <= n
                  ==> real_le
                      (real_add a
                      (real_inv
                      (real_add (real_of_num j) (real_of_num 1))))
                      (X n y) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N:num")),3,36,41,42;
          eventually
          (\x.
               real_le
               (real_add a
               (real_inv (real_add (real_of_num j) (real_of_num 1))))
               (X x y))
          sequentially [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_SEQUENTIALLY]),3,36,41,47;
          ((\n. X n y) ---> L y) sequentially /\
          ~trivial_limit sequentially /\
          eventually
          (\x.
               real_le
               (real_add a
               (real_inv (real_add (real_of_num j) (real_of_num 1))))
               ((\n. X n y) x))
          sequentially [49]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY])),3,36,41,48;
          ?f.
              (f ---> L y) sequentially /\
              ~trivial_limit sequentially /\
              eventually
              (\x.
                   real_le
                   (real_add a
                   (real_inv
                   (real_add (real_of_num j) (real_of_num 1))))
                   (f x))
              sequentially [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. (X:num->A->real) n y")),3,36,41,49;
          real_le
          (real_add a
          (real_inv (real_add (real_of_num j) (real_of_num 1))))
          (L y) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "sequentially") REALLIM_LBOUND)),3,36,41,50;
          real_lt (real_of_num 0)
          (real_add (real_of_num j) (real_of_num 1)) [52]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,36,41;
          real_lt (real_of_num 0)
          (real_inv (real_add (real_of_num j) (real_of_num 1))) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_LT_INV_EQ]),3,36,41,52;
          real_le
          (real_add a
          (real_inv (real_add (real_of_num j) (real_of_num 1))))
          (L y)
          ==> real_gt (L y) a [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "&0 < inv(&j + &1) ==> a + inv(&j + &1) <= L ==> L > a"))),3,36,41,53;
          real_gt (L y) a [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "a + inv(&j + &1) <= L(y:A)") MP_TAC),3,36,41,51,54;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,36,41,55;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "y:A IN prob_carrier p") ASSUME_TAC),3,36,39,40;
      (?j N.
           !n.
               N <= n
               ==> y IN prob_carrier p /\
                   real_ge (X n y)
                   (real_add a
                   (real_inv
                   (real_add (real_of_num j) (real_of_num 1)))))
      ==> y IN prob_carrier p /\ real_gt (L y) a [56] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "j:num")
     (X_CHOOSE_THEN (parse_term "N:num") ASSUME_TAC))),3,35;
      (y IN prob_carrier p /\ real_gt (L y) a) =
      (?j N.
           !n.
               N <= n
               ==> y IN prob_carrier p /\
                   real_ge (X n y)
                   (real_add a
                   (real_inv
                   (real_add (real_of_num j) (real_of_num 1))))) [57]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),3,34,56;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_ELIM_THM; UNIONS_GSPEC; INTERS_GSPEC; IN_FROM]),3,57;
    !(x:A).
    ((x:A) IN
    {(x:A) | (x:A) IN
        (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) /\
        (real_gt:real->real->bool) ((L:A->real) (x:A)) (a:real)}) =
    ((x:A) IN
    (UNIONS:((A->bool)->bool)->A->bool)
    {(INTERS:((A->bool)->bool)->A->bool)
    {{(x:A) | (x:A) IN
          (prob_carrier:(A)prob_space->A->bool) (p:(A)prob_space) /\
          (real_ge:real->real->bool) ((X:num->A->real) (n:num) (x:A))
          ((real_add:real->real->real) (a:real)
          ((real_inv:real->real)
          ((real_add:real->real->real)
           ((real_of_num:num->real) (j:num))
          ((real_of_num:num->real) 1))))} | (n:num) IN
                                            (from:num->num->bool)
                                            (N:num)} | (j:num),(N:num) | 
    (T:bool)}) [58]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:A")),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION]),3,58;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RANDOM_VARIABLE_LIMIT = Miz3_inline.prove
 (`!p (X:num->A->real) L.
     (!n. random_variable p (X n)) /\
     (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
     ==> random_variable p L`,
  ("@binding:Probability/random_variables.ml:339:4:RANDOM_VARIABLE_LIMIT:0", {miz|!(p:(A)prob_space) X L. ((forall n. random_variable p (X n)) /\
(forall x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
==> random_variable p L)
proof
  let p be (A)prob_space;
  let X be num->A->real;
  let L be A->real;
  assume (forall n. random_variable p (X n)) /\
  (forall x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially) [hyp];
  forall a. {x | x IN prob_carrier p /\ L x > a} IN prob_events p [sufficient]
  proof
    let a be real;
    ((((/\) :bool->bool->bool)
      ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :(num->bool)->bool)
           (\(j :num).
            (((?) :(num->bool)->bool)
             (\(N :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                (T :bool))
               ((INTERS :((A->bool)->bool)->A->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       ((from :num->num->bool) (N :num))))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(x :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((prob_carrier :(A)prob_space->A->bool)
                               (p :(A)prob_space))))
                            (((real_ge :real->real->bool)
                              (((X :num->A->real) (n :num)) (x :A)))
                             (((real_add :real->real->real) (a :real))
                              ((real_inv :real->real)
                               (((real_add :real->real->real)
                                 ((real_of_num :num->real) (j :num)))
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))
                          (x :A))))))))))))))))))))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))
     ((COUNTABLE :((A->bool)->bool)->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :(num->bool)->bool)
         (\(j :num).
          (((?) :(num->bool)->bool)
           (\(N :num).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
              (T :bool))
             ((INTERS :((A->bool)->bool)->A->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((IN) :num->(num->bool)->bool) (n :num))
                     ((from :num->num->bool) (N :num))))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(x :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A))
                            ((prob_carrier :(A)prob_space->A->bool)
                             (p :(A)prob_space))))
                          (((real_ge :real->real->bool)
                            (((X :num->A->real) (n :num)) (x :A)))
                           (((real_add :real->real->real) (a :real))
                            ((real_inv :real->real)
                             (((real_add :real->real->real)
                               ((real_of_num :num->real) (j :num)))
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))))
                        (x :A))))))))))))))))))))) [sufficient3]
    proof
      thus ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :(num->bool)->bool)
           (\(j :num).
            (((?) :(num->bool)->bool)
             (\(N :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                (T :bool))
               ((INTERS :((A->bool)->bool)->A->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       ((from :num->num->bool) (N :num))))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(x :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((prob_carrier :(A)prob_space->A->bool)
                               (p :(A)prob_space))))
                            (((real_ge :real->real->bool)
                              (((X :num->A->real) (n :num)) (x :A)))
                             (((real_add :real->real->real) (a :real))
                              ((real_inv :real->real)
                               (((real_add :real->real->real)
                                 ((real_of_num :num->real) (j :num)))
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))
                          (x :A))))))))))))))))))))
       ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space)))
      proof
        now [sufficient12]
          let N j be num;
          let x be A->bool;
          assume ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
           ((INTERS :((A->bool)->bool)->A->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(n :num).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                  ((((IN) :num->(num->bool)->bool) (n :num))
                   ((from :num->num->bool) (N :num))))
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(x :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          ((prob_carrier :(A)prob_space->A->bool)
                           (p :(A)prob_space))))
                        (((real_ge :real->real->bool)
                          (((X :num->A->real) (n :num)) (x :A)))
                         (((real_add :real->real->real) (a :real))
                          ((real_inv :real->real)
                           (((real_add :real->real->real)
                             ((real_of_num :num->real) (j :num)))
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                      (x :A))))))))))))) [hyp3];
          thus x IN prob_events p
          proof
            ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                    ((((IN) :num->(num->bool)->bool) (n :num))
                     ((from :num->num->bool) (N :num))))
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(x :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A))
                            ((prob_carrier :(A)prob_space->A->bool)
                             (p :(A)prob_space))))
                          (((real_ge :real->real->bool)
                            (((X :num->A->real) (n :num)) (x :A)))
                           (((real_add :real->real->real) (a :real))
                            ((real_inv :real->real)
                             (((real_add :real->real->real)
                               ((real_of_num :num->real) (j :num)))
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                        (x :A))))))))))))
             ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))) [branch]
            proof
              forall n.
                  N <= n
                  ==> {x | x IN prob_carrier p /\ X n x >= a + inv (&j + &1)} IN
                      prob_events p [sufficient15]
              proof
                let n be num;
                assume N <= n [hyp4];
                random_variable p (\x. X n x) [sufficient16] by (REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []), hyp, hyp3, hyp4;
              qed by MATCH_MP_TAC RV_PREIMAGE_GE, sufficient16;
            qed by REWRITE_TAC [SUBSET; FORALL_IN_GSPEC; IN_FROM], sufficient15;
            ((COUNTABLE :((A->bool)->bool)->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(n :num).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                   ((((IN) :num->(num->bool)->bool) (n :num))
                    ((from :num->num->bool) (N :num))))
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           ((prob_carrier :(A)prob_space->A->bool)
                            (p :(A)prob_space))))
                         (((real_ge :real->real->bool)
                           (((X :num->A->real) (n :num)) (x :A)))
                          (((real_add :real->real->real) (a :real))
                           ((real_inv :real->real)
                            (((real_add :real->real->real)
                              ((real_of_num :num->real) (j :num)))
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                       (x :A)))))))))))) [branch2]
            proof
              (((?) :(((A->bool)->bool)->bool)->bool)
               (\(t :(A->bool)->bool).
                ((((/\) :bool->bool->bool)
                  ((COUNTABLE :((A->bool)->bool)->bool) (t :(A->bool)->bool)))
                 ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :(num->bool)->bool)
                      (\(n :num).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                         ((((IN) :num->(num->bool)->bool) (n :num))
                          ((from :num->num->bool) (N :num))))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (x :A))
                                 ((prob_carrier :(A)prob_space->A->bool)
                                  (p :(A)prob_space))))
                               (((real_ge :real->real->bool)
                                 (((X :num->A->real) (n :num)) (x :A)))
                                (((real_add :real->real->real) (a :real))
                                 ((real_inv :real->real)
                                  (((real_add :real->real->real)
                                    ((real_of_num :num->real) (j :num)))
                                   ((real_of_num :num->real)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))))) (x :A))))))))))))
                  (t :(A->bool)->bool))))) [sufficient17]
              proof
                take IMAGE (\n. {x | x IN prob_carrier p /\ X n x >= a + inv (&j + &1)})
                (:num);
                thus COUNTABLE
                (IMAGE (\n. {x | x IN prob_carrier p /\ X n x >= a + inv (&j + &1)})
                (:num))
                proof
                  COUNTABLE (:num) [sufficient20] by REWRITE_TAC [NUM_COUNTABLE];
                qed by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient20;
                thus ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :(num->bool)->bool)
                     (\(n :num).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                        ((((IN) :num->(num->bool)->bool) (n :num))
                         ((from :num->num->bool) (N :num))))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (x :A))
                                ((prob_carrier :(A)prob_space->A->bool)
                                 (p :(A)prob_space))))
                              (((real_ge :real->real->bool)
                                (((X :num->A->real) (n :num)) (x :A)))
                               (((real_add :real->real->real) (a :real))
                                ((real_inv :real->real)
                                 (((real_add :real->real->real)
                                   ((real_of_num :num->real) (j :num)))
                                  ((real_of_num :num->real)
                                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                            (x :A))))))))))))
                 (((IMAGE :(num->A->bool)->(num->bool)->(A->bool)->bool)
                   (\(n :num).
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((prob_carrier :(A)prob_space->A->bool)
                              (p :(A)prob_space))))
                           (((real_ge :real->real->bool)
                             (((X :num->A->real) (n :num)) (x :A)))
                            (((real_add :real->real->real) (a :real))
                             ((real_inv :real->real)
                              (((real_add :real->real->real)
                                ((real_of_num :num->real) (j :num)))
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                         (x :A)))))))) (UNIV :num->bool)))
                proof
                  now [sufficient19]
                    let n be num;
                    let x' be A->bool;
                    assume ((((IN) :num->(num->bool)->bool) (n :num))
                     ((from :num->num->bool) (N :num))) [hyp5];
                    assume x' = {x | x IN prob_carrier p /\ X n x >= a + inv (&j + &1)} [hyp6];
                    thus exists x.
                        x' = {x' | x' IN prob_carrier p /\ X x x' >= a + inv (&j + &1)} by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp3, hyp5, hyp6;
                  end;
                  (((!) :((A->bool)->bool)->bool)
                   (\(x :A->bool).
                    ((((==>) :bool->bool->bool)
                      (((?) :(num->bool)->bool)
                       (\(n :num).
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (n :num))
                           ((from :num->num->bool) (N :num))))
                         ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(x :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   ((prob_carrier :(A)prob_space->A->bool)
                                    (p :(A)prob_space))))
                                 (((real_ge :real->real->bool)
                                   (((X :num->A->real) (n :num)) (x :A)))
                                  (((real_add :real->real->real) (a :real))
                                   ((real_inv :real->real)
                                    (((real_add :real->real->real)
                                      ((real_of_num :num->real) (j :num)))
                                     ((real_of_num :num->real)
                                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                               (x :A)))))))))))
                     (((?) :(num->bool)->bool)
                      (\(x' :num).
                       ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(x :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (x :A))
                                 ((prob_carrier :(A)prob_space->A->bool)
                                  (p :(A)prob_space))))
                               (((real_ge :real->real->bool)
                                 (((X :num->A->real) (x' :num)) (x :A)))
                                (((real_add :real->real->real) (a :real))
                                 ((real_inv :real->real)
                                  (((real_add :real->real->real)
                                    ((real_of_num :num->real) (j :num)))
                                   ((real_of_num :num->real)
                                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                             (x :A)))))))))))) [sufficient18] by REPEAT STRIP_TAC, hyp, hyp3, sufficient19;
                qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_IMAGE; IN_UNIV], sufficient18;
              end;
            qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient17;
            (((~) :bool->bool)
             ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      ((from :num->num->bool) (N :num))))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((prob_carrier :(A)prob_space->A->bool)
                              (p :(A)prob_space))))
                           (((real_ge :real->real->bool)
                             (((X :num->A->real) (n :num)) (x :A)))
                            (((real_add :real->real->real) (a :real))
                             ((real_inv :real->real)
                              (((real_add :real->real->real)
                                ((real_of_num :num->real) (j :num)))
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                         (x :A)))))))))))) (EMPTY :(A->bool)->bool))) [branch3]
            proof
              N <= N /\
              {x | x IN prob_carrier p /\ X N x >= a + inv (&j + &1)} =
              {x | x IN prob_carrier p /\ X N x >= a + inv (&j + &1)} [sufficient22] by REWRITE_TAC [LE_REFL];
              exists x n.
                  N <= n /\
                  x = {x | x IN prob_carrier p /\ X n x >= a + inv (&j + &1)} [sufficient21] by MAP_EVERY EXISTS_TAC
                [`{x:A | x IN prob_carrier p /\ (X:num->A->real) N x >= a + inv(&j + &1)}`;
                `N:num`], hyp, hyp3, sufficient22;
            qed by REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IN_FROM], sufficient21;
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       ((from :num->num->bool) (N :num))))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(x :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((prob_carrier :(A)prob_space->A->bool)
                               (p :(A)prob_space))))
                            (((real_ge :real->real->bool)
                              (((X :num->A->real) (n :num)) (x :A)))
                             (((real_add :real->real->real) (a :real))
                              ((real_inv :real->real)
                               (((real_add :real->real->real)
                                 ((real_of_num :num->real) (j :num)))
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                          (x :A))))))))))))
               ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))))
             ((((/\) :bool->bool->bool)
               ((COUNTABLE :((A->bool)->bool)->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       ((from :num->num->bool) (N :num))))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(x :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((prob_carrier :(A)prob_space->A->bool)
                               (p :(A)prob_space))))
                            (((real_ge :real->real->bool)
                              (((X :num->A->real) (n :num)) (x :A)))
                             (((real_add :real->real->real) (a :real))
                              ((real_inv :real->real)
                               (((real_add :real->real->real)
                                 ((real_of_num :num->real) (j :num)))
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                          (x :A)))))))))))))
              (((~) :bool->bool)
               ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :(num->bool)->bool)
                    (\(n :num).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                       ((((IN) :num->(num->bool)->bool) (n :num))
                        ((from :num->num->bool) (N :num))))
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(x :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               ((prob_carrier :(A)prob_space->A->bool)
                                (p :(A)prob_space))))
                             (((real_ge :real->real->bool)
                               (((X :num->A->real) (n :num)) (x :A)))
                              (((real_add :real->real->real) (a :real))
                               ((real_inv :real->real)
                                (((real_add :real->real->real)
                                  ((real_of_num :num->real) (j :num)))
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))))) (x :A))))))))))))
                (EMPTY :(A->bool)->bool))))) [sufficient14] by REPEAT CONJ_TAC, hyp, hyp3, branch, branch2, branch3;
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((INTERS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      ((from :num->num->bool) (N :num))))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((prob_carrier :(A)prob_space->A->bool)
                              (p :(A)prob_space))))
                           (((real_ge :real->real->bool)
                             (((X :num->A->real) (n :num)) (x :A)))
                            (((real_add :real->real->real) (a :real))
                             ((real_inv :real->real)
                              (((real_add :real->real->real)
                                ((real_of_num :num->real) (j :num)))
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                         (x :A)))))))))))))
             ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))) [sufficient13] by MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS, sufficient14;
          qed by ASM_REWRITE_TAC [], hyp, hyp3, sufficient13;
        end;
        (((!) :((A->bool)->bool)->bool)
         (\(x :A->bool).
          ((((==>) :bool->bool->bool)
            (((?) :(num->bool)->bool)
             (\(j :num).
              (((?) :(num->bool)->bool)
               (\(N :num).
                ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                 ((INTERS :((A->bool)->bool)->A->bool)
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :(num->bool)->bool)
                     (\(n :num).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((IN) :num->(num->bool)->bool) (n :num))
                         ((from :num->num->bool) (N :num))))
                       ((GSPEC :(A->bool)->A->bool)
                        (\(v :A).
                         (((?) :(A->bool)->bool)
                          (\(x :A).
                           ((((SETSPEC :A->bool->A->bool) (v :A))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (x :A))
                                ((prob_carrier :(A)prob_space->A->bool)
                                 (p :(A)prob_space))))
                              (((real_ge :real->real->bool)
                                (((X :num->A->real) (n :num)) (x :A)))
                               (((real_add :real->real->real) (a :real))
                                ((real_inv :real->real)
                                 (((real_add :real->real->real)
                                   ((real_of_num :num->real) (j :num)))
                                  ((real_of_num :num->real)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))))))
                            (x :A))))))))))))))))))
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (x :A->bool))
            ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space)))))) [sufficient11] by REPEAT STRIP_TAC, hyp, sufficient12;
      qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient11;
      thus ((COUNTABLE :((A->bool)->bool)->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :(num->bool)->bool)
          (\(j :num).
           (((?) :(num->bool)->bool)
            (\(N :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               (T :bool))
              ((INTERS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      ((from :num->num->bool) (N :num))))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((prob_carrier :(A)prob_space->A->bool)
                              (p :(A)prob_space))))
                           (((real_ge :real->real->bool)
                             (((X :num->A->real) (n :num)) (x :A)))
                            (((real_add :real->real->real) (a :real))
                             ((real_inv :real->real)
                              (((real_add :real->real->real)
                                ((real_of_num :num->real) (j :num)))
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))) (x :A))))))))))))))))))))
      proof
        (((?) :(((A->bool)->bool)->bool)->bool)
         (\(t :(A->bool)->bool).
          ((((/\) :bool->bool->bool)
            ((COUNTABLE :((A->bool)->bool)->bool) (t :(A->bool)->bool)))
           ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :(num->bool)->bool)
                (\(j :num).
                 (((?) :(num->bool)->bool)
                  (\(N :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                     (T :bool))
                    ((INTERS :((A->bool)->bool)->A->bool)
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :(num->bool)->bool)
                        (\(n :num).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((IN) :num->(num->bool)->bool) (n :num))
                            ((from :num->num->bool) (N :num))))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(x :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   ((prob_carrier :(A)prob_space->A->bool)
                                    (p :(A)prob_space))))
                                 (((real_ge :real->real->bool)
                                   (((X :num->A->real) (n :num)) (x :A)))
                                  (((real_add :real->real->real) (a :real))
                                   ((real_inv :real->real)
                                    (((real_add :real->real->real)
                                      ((real_of_num :num->real) (j :num)))
                                     ((real_of_num :num->real)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))
                               (x :A)))))))))))))))))))) (t :(A->bool)->bool))))) [sufficient4]
        proof
          take (((IMAGE :(num#num->A->bool)->(num#num->bool)->(A->bool)->bool)
            ((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
             (\(f :num#num->A->bool).
              (((!) :(num->bool)->bool)
               (\(j :num).
                (((!) :(num->bool)->bool)
                 (\(N :num).
                  (((GEQ :(A->bool)->(A->bool)->bool)
                    ((f :num#num->A->bool)
                     ((((,) :num->num->num#num) (j :num)) (N :num))))
                   ((INTERS :((A->bool)->bool)->A->bool)
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :(num->bool)->bool)
                       (\(n :num).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((IN) :num->(num->bool)->bool) (n :num))
                           ((from :num->num->bool) (N :num))))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(x :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (x :A))
                                  ((prob_carrier :(A)prob_space->A->bool)
                                   (p :(A)prob_space))))
                                (((real_ge :real->real->bool)
                                  (((X :num->A->real) (n :num)) (x :A)))
                                 (((real_add :real->real->real) (a :real))
                                  ((real_inv :real->real)
                                   (((real_add :real->real->real)
                                     ((real_of_num :num->real) (j :num)))
                                    ((real_of_num :num->real)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))))))
                              (x :A)))))))))))))))))))) (UNIV :num#num->bool));
          thus ((COUNTABLE :((A->bool)->bool)->bool)
           (((IMAGE :(num#num->A->bool)->(num#num->bool)->(A->bool)->bool)
             ((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
              (\(f :num#num->A->bool).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 (((!) :(num->bool)->bool)
                  (\(N :num).
                   (((GEQ :(A->bool)->(A->bool)->bool)
                     ((f :num#num->A->bool)
                      ((((,) :num->num->num#num) (j :num)) (N :num))))
                    ((INTERS :((A->bool)->bool)->A->bool)
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :(num->bool)->bool)
                        (\(n :num).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((IN) :num->(num->bool)->bool) (n :num))
                            ((from :num->num->bool) (N :num))))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(x :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   ((prob_carrier :(A)prob_space->A->bool)
                                    (p :(A)prob_space))))
                                 (((real_ge :real->real->bool)
                                   (((X :num->A->real) (n :num)) (x :A)))
                                  (((real_add :real->real->real) (a :real))
                                   ((real_inv :real->real)
                                    (((real_add :real->real->real)
                                      ((real_of_num :num->real) (j :num)))
                                     ((real_of_num :num->real)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))
                               (x :A)))))))))))))))))))) (UNIV :num#num->bool)))
          proof
            COUNTABLE (:num) /\ COUNTABLE (:num) [sufficient10] by REWRITE_TAC [NUM_COUNTABLE];
            COUNTABLE ((:num) CROSS (:num)) [sufficient9] by MATCH_MP_TAC COUNTABLE_CROSS, sufficient10;
            COUNTABLE (:num#num) [sufficient8] by REWRITE_TAC [GSYM CROSS_UNIV], sufficient9;
          qed by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient8;
          thus ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :(num->bool)->bool)
               (\(j :num).
                (((?) :(num->bool)->bool)
                 (\(N :num).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                    (T :bool))
                   ((INTERS :((A->bool)->bool)->A->bool)
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :(num->bool)->bool)
                       (\(n :num).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((IN) :num->(num->bool)->bool) (n :num))
                           ((from :num->num->bool) (N :num))))
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(x :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (x :A))
                                  ((prob_carrier :(A)prob_space->A->bool)
                                   (p :(A)prob_space))))
                                (((real_ge :real->real->bool)
                                  (((X :num->A->real) (n :num)) (x :A)))
                                 (((real_add :real->real->real) (a :real))
                                  ((real_inv :real->real)
                                   (((real_add :real->real->real)
                                     ((real_of_num :num->real) (j :num)))
                                    ((real_of_num :num->real)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))))))
                              (x :A))))))))))))))))))))
           (((IMAGE :(num#num->A->bool)->(num#num->bool)->(A->bool)->bool)
             ((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
              (\(f :num#num->A->bool).
               (((!) :(num->bool)->bool)
                (\(j :num).
                 (((!) :(num->bool)->bool)
                  (\(N :num).
                   (((GEQ :(A->bool)->(A->bool)->bool)
                     ((f :num#num->A->bool)
                      ((((,) :num->num->num#num) (j :num)) (N :num))))
                    ((INTERS :((A->bool)->bool)->A->bool)
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :(num->bool)->bool)
                        (\(n :num).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((IN) :num->(num->bool)->bool) (n :num))
                            ((from :num->num->bool) (N :num))))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(x :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   ((prob_carrier :(A)prob_space->A->bool)
                                    (p :(A)prob_space))))
                                 (((real_ge :real->real->bool)
                                   (((X :num->A->real) (n :num)) (x :A)))
                                  (((real_add :real->real->real) (a :real))
                                   ((real_inv :real->real)
                                    (((real_add :real->real->real)
                                      ((real_of_num :num->real) (j :num)))
                                     ((real_of_num :num->real)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))
                               (x :A)))))))))))))))))))) (UNIV :num#num->bool)))
          proof
            now [sufficient6]
              let N j be num;
              let x be A->bool;
              assume ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
               ((INTERS :((A->bool)->bool)->A->bool)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :(num->bool)->bool)
                   (\(n :num).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                      ((((IN) :num->(num->bool)->bool) (n :num))
                       ((from :num->num->bool) (N :num))))
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(x :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              ((prob_carrier :(A)prob_space->A->bool)
                               (p :(A)prob_space))))
                            (((real_ge :real->real->bool)
                              (((X :num->A->real) (n :num)) (x :A)))
                             (((real_add :real->real->real) (a :real))
                              ((real_inv :real->real)
                               (((real_add :real->real->real)
                                 ((real_of_num :num->real) (j :num)))
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                          (x :A))))))))))))) [hyp2];
              thus (((?) :(num#num->bool)->bool)
               (\(x' :num#num).
                ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                 (((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
                   (\(f :num#num->A->bool).
                    (((!) :(num->bool)->bool)
                     (\(j :num).
                      (((!) :(num->bool)->bool)
                       (\(N :num).
                        (((GEQ :(A->bool)->(A->bool)->bool)
                          ((f :num#num->A->bool)
                           ((((,) :num->num->num#num) (j :num)) (N :num))))
                         ((INTERS :((A->bool)->bool)->A->bool)
                          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                           (\(v :A->bool).
                            (((?) :(num->bool)->bool)
                             (\(n :num).
                              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                                 (v :A->bool))
                                ((((IN) :num->(num->bool)->bool) (n :num))
                                 ((from :num->num->bool) (N :num))))
                               ((GSPEC :(A->bool)->A->bool)
                                (\(v :A).
                                 (((?) :(A->bool)->bool)
                                  (\(x :A).
                                   ((((SETSPEC :A->bool->A->bool) (v :A))
                                     ((((/\) :bool->bool->bool)
                                       ((((IN) :A->(A->bool)->bool) (x :A))
                                        ((prob_carrier :(A)prob_space->A->bool)
                                         (p :(A)prob_space))))
                                      (((real_ge :real->real->bool)
                                        (((X :num->A->real) (n :num)) (x :A)))
                                       (((real_add :real->real->real) (a :real))
                                        ((real_inv :real->real)
                                         (((real_add :real->real->real)
                                           ((real_of_num :num->real) (j :num)))
                                          ((real_of_num :num->real)
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num) (_0 :num))))))))))
                                    (x :A))))))))))))))))))) (x' :num#num)))))
              proof
                (((?) :(num#num->bool)->bool)
                 (\(x :num#num).
                  ((((=) :(A->bool)->(A->bool)->bool)
                    ((INTERS :((A->bool)->bool)->A->bool)
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :(num->bool)->bool)
                        (\(n :num).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                           ((((IN) :num->(num->bool)->bool) (n :num))
                            ((from :num->num->bool) (N :num))))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(x :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x :A))
                                   ((prob_carrier :(A)prob_space->A->bool)
                                    (p :(A)prob_space))))
                                 (((real_ge :real->real->bool)
                                   (((X :num->A->real) (n :num)) (x :A)))
                                  (((real_add :real->real->real) (a :real))
                                   ((real_inv :real->real)
                                    (((real_add :real->real->real)
                                      ((real_of_num :num->real) (j :num)))
                                     ((real_of_num :num->real)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))))))) (x :A)))))))))))))
                   (((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
                     (\(f :num#num->A->bool).
                      (((!) :(num->bool)->bool)
                       (\(j :num).
                        (((!) :(num->bool)->bool)
                         (\(N :num).
                          (((GEQ :(A->bool)->(A->bool)->bool)
                            ((f :num#num->A->bool)
                             ((((,) :num->num->num#num) (j :num)) (N :num))))
                           ((INTERS :((A->bool)->bool)->A->bool)
                            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                             (\(v :A->bool).
                              (((?) :(num->bool)->bool)
                               (\(n :num).
                                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                                   (v :A->bool))
                                  ((((IN) :num->(num->bool)->bool) (n :num))
                                   ((from :num->num->bool) (N :num))))
                                 ((GSPEC :(A->bool)->A->bool)
                                  (\(v :A).
                                   (((?) :(A->bool)->bool)
                                    (\(x :A).
                                     ((((SETSPEC :A->bool->A->bool) (v :A))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :A->(A->bool)->bool) (x :A))
                                          ((prob_carrier :(A)prob_space->A->bool)
                                           (p :(A)prob_space))))
                                        (((real_ge :real->real->bool)
                                          (((X :num->A->real) (n :num)) (x :A)))
                                         (((real_add :real->real->real) (a :real))
                                          ((real_inv :real->real)
                                           (((real_add :real->real->real)
                                             ((real_of_num :num->real) (j :num)))
                                            ((real_of_num :num->real)
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num) (_0 :num))))))))))
                                      (x :A))))))))))))))))))) (x :num#num))))) [sufficient7]
                proof
                  take j,N;
                qed by REWRITE_TAC [];
              qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient7;
            end;
            (((!) :((A->bool)->bool)->bool)
             (\(x :A->bool).
              ((((==>) :bool->bool->bool)
                (((?) :(num->bool)->bool)
                 (\(j :num).
                  (((?) :(num->bool)->bool)
                   (\(N :num).
                    ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                     ((INTERS :((A->bool)->bool)->A->bool)
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :(num->bool)->bool)
                         (\(n :num).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((IN) :num->(num->bool)->bool) (n :num))
                             ((from :num->num->bool) (N :num))))
                           ((GSPEC :(A->bool)->A->bool)
                            (\(v :A).
                             (((?) :(A->bool)->bool)
                              (\(x :A).
                               ((((SETSPEC :A->bool->A->bool) (v :A))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (x :A))
                                    ((prob_carrier :(A)prob_space->A->bool)
                                     (p :(A)prob_space))))
                                  (((real_ge :real->real->bool)
                                    (((X :num->A->real) (n :num)) (x :A)))
                                   (((real_add :real->real->real) (a :real))
                                    ((real_inv :real->real)
                                     (((real_add :real->real->real)
                                       ((real_of_num :num->real) (j :num)))
                                      ((real_of_num :num->real)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))))))
                                (x :A))))))))))))))))))
               (((?) :(num#num->bool)->bool)
                (\(x' :num#num).
                 ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
                  (((GABS :((num#num->A->bool)->bool)->num#num->A->bool)
                    (\(f :num#num->A->bool).
                     (((!) :(num->bool)->bool)
                      (\(j :num).
                       (((!) :(num->bool)->bool)
                        (\(N :num).
                         (((GEQ :(A->bool)->(A->bool)->bool)
                           ((f :num#num->A->bool)
                            ((((,) :num->num->num#num) (j :num)) (N :num))))
                          ((INTERS :((A->bool)->bool)->A->bool)
                           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                            (\(v :A->bool).
                             (((?) :(num->bool)->bool)
                              (\(n :num).
                               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                                  (v :A->bool))
                                 ((((IN) :num->(num->bool)->bool) (n :num))
                                  ((from :num->num->bool) (N :num))))
                                ((GSPEC :(A->bool)->A->bool)
                                 (\(v :A).
                                  (((?) :(A->bool)->bool)
                                   (\(x :A).
                                    ((((SETSPEC :A->bool->A->bool) (v :A))
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :A->(A->bool)->bool) (x :A))
                                         ((prob_carrier :(A)prob_space->A->bool)
                                          (p :(A)prob_space))))
                                       (((real_ge :real->real->bool)
                                         (((X :num->A->real) (n :num)) (x :A)))
                                        (((real_add :real->real->real) (a :real))
                                         ((real_inv :real->real)
                                          (((real_add :real->real->real)
                                            ((real_of_num :num->real) (j :num)))
                                           ((real_of_num :num->real)
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num) (_0 :num))))))))))
                                     (x :A))))))))))))))))))) (x' :num#num)))))))) [sufficient5] by REPEAT STRIP_TAC, hyp, sufficient6;
          qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_IMAGE; IN_UNIV], sufficient5;
        end;
      qed by MATCH_MP_TAC COUNTABLE_SUBSET, sufficient4;
    end;
    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
      ((UNIONS :((A->bool)->bool)->A->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :(num->bool)->bool)
          (\(j :num).
           (((?) :(num->bool)->bool)
            (\(N :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               (T :bool))
              ((INTERS :((A->bool)->bool)->A->bool)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :(num->bool)->bool)
                  (\(n :num).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :num->(num->bool)->bool) (n :num))
                      ((from :num->num->bool) (N :num))))
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(x :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             ((prob_carrier :(A)prob_space->A->bool)
                              (p :(A)prob_space))))
                           (((real_ge :real->real->bool)
                             (((X :num->A->real) (n :num)) (x :A)))
                            (((real_add :real->real->real) (a :real))
                             ((real_inv :real->real)
                              (((real_add :real->real->real)
                                ((real_of_num :num->real) (j :num)))
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))))
                         (x :A)))))))))))))))))))))
     ((prob_events :(A)prob_space->(A->bool)->bool) (p :(A)prob_space))) [sufficient2] by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient3;
  qed by ASM_SIMP_TAC [RV_LIMIT_GT_EQ], hyp, sufficient2;
qed by MATCH_MP_TAC RANDOM_VARIABLE_GT_SUFFICIENT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Random variable properties                                                *)
(* ------------------------------------------------------------------------- *)

(* NEG and SCALE are instances of "continuous function of a random variable  *)
(* is a random variable" (RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE above, via    *)
(* the Borel-preimage characterization): negation and scaling are continuous   *)
(* maps euclideanreal->euclideanreal.                                          *)

let RANDOM_VARIABLE_NEG = Miz3_inline.prove
  (`!p:A prob_space X.
      random_variable p X ==> random_variable p (\x. --(X x))`,
   ("@binding:Probability/random_variables.ml:385:4:RANDOM_VARIABLE_NEG:0", {miz|!(p:(A)prob_space) X. (random_variable p X ==> random_variable p (\x. --X x))
proof
  let p be (A)prob_space;
  let X be A->real;
  assume random_variable p X [hyp];
  continuous_map (euclideanreal,euclideanreal) (\y. y) [sufficient5] by REWRITE_TAC [CONTINUOUS_MAP_ID];
  continuous_map (euclideanreal,euclideanreal) (\y. --y) [sufficient4] by MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG, sufficient5;
  random_variable p X /\
  continuous_map (euclideanreal,euclideanreal) (\y. --y) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  (random_variable p X /\
   continuous_map (euclideanreal,euclideanreal) (\y. --y)
   ==> random_variable p (\x. --X x))
  ==> random_variable p (\x. --X x) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  (random_variable p X /\
   continuous_map (euclideanreal,euclideanreal) (\y. --y)
   ==> random_variable p (\x. (\y. --y) (X x)))
  ==> random_variable p (\x. --X x) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `X:A->real`;
     `\y:real. --y`] RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE), hyp, sufficient;
|miz}));;

let RANDOM_VARIABLE_SCALE = Miz3_inline.prove
  (`!p:A prob_space X c.
      random_variable p X /\ &0 < c
      ==> random_variable p (\x. c * X x)`,
   ("@binding:Probability/random_variables.ml:395:4:RANDOM_VARIABLE_SCALE:0", {miz|!(p:(A)prob_space) X c. (random_variable p X /\ &0 < c ==> random_variable p (\x. c * X x))
proof
  let p be (A)prob_space;
  let X be A->real;
  let c be real;
  assume random_variable p X /\ &0 < c [hyp];
  continuous_map (euclideanreal,euclideanreal) (\y. y) [sufficient5] by REWRITE_TAC [CONTINUOUS_MAP_ID];
  continuous_map (euclideanreal,euclideanreal) (\y. c * y) [sufficient4] by MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL, sufficient5;
  random_variable p X /\
  continuous_map (euclideanreal,euclideanreal) (\y. c * y) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  (random_variable p X /\
   continuous_map (euclideanreal,euclideanreal) (\y. c * y)
   ==> random_variable p (\x. c * X x))
  ==> random_variable p (\x. c * X x) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  (random_variable p X /\
   continuous_map (euclideanreal,euclideanreal) (\y. c * y)
   ==> random_variable p (\x. (\y. c * y) (X x)))
  ==> random_variable p (\x. c * X x) [sufficient] by REWRITE_TAC [], sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `X:A->real`;
     `\y:real. c * y`] RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE), hyp, sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Indexed families of events (using num->event)                             *)
(* ------------------------------------------------------------------------- *)

let PROB_INDEXED_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n:num. A n IN prob_events p)
      ==> UNIONS {A n | n IN (:num)} IN prob_events p`,
   ("@binding:Probability/random_variables.ml:411:4:PROB_INDEXED_UNION_IN_EVENTS:0", {miz|!(p:(A)prob_space) A. ((forall n. A n IN prob_events p)
==> UNIONS {A n | n IN (:num)} IN prob_events p)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  assume forall n. A n IN prob_events p [hyp];
  {A n | n IN (:num)} SUBSET prob_events p /\
  COUNTABLE {A n | n IN (:num)} [sufficient]
  proof
    thus {A n | n IN (:num)} SUBSET prob_events p by (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC []), hyp;
    thus COUNTABLE {A n | n IN (:num)}
    proof
      COUNTABLE (:num) [sufficient3] by REWRITE_TAC [NUM_COUNTABLE];
      COUNTABLE (IMAGE A (:num)) [sufficient2] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient3;
    qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient2;
  end;
qed by MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS, sufficient;
|miz}));;

let PROB_INDEXED_INTER_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n:num. A n IN prob_events p)
      ==> INTERS {A n | n IN (:num)} IN prob_events p`,
   ("@binding:Probability/random_variables.ml:422:4:PROB_INDEXED_INTER_IN_EVENTS:0", {miz|!(p:(A)prob_space) A. ((forall n. A n IN prob_events p)
==> INTERS {A n | n IN (:num)} IN prob_events p)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  assume forall n. A n IN prob_events p [hyp];
  {A n | n IN (:num)} SUBSET prob_events p [branch] by (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIV] THEN ASM_MESON_TAC []), hyp;
  COUNTABLE {A n | n IN (:num)} [branch2]
  proof
    COUNTABLE (:num) [sufficient3] by REWRITE_TAC [NUM_COUNTABLE];
    COUNTABLE (IMAGE A (:num)) [sufficient2] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient3;
  qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient2;
  ~({A n | n IN (:num)} = {}) [branch3] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_UNIV] THEN MESON_TAC []), hyp;
  {A n | n IN (:num)} SUBSET prob_events p /\
  COUNTABLE {A n | n IN (:num)} /\
  ~({A n | n IN (:num)} = {}) [sufficient] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
qed by MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS, sufficient;
|miz}));;

let PROB_FINITE_INDEXED_UNION_IN_EVENTS = Miz3_inline.prove
  (`!p:A prob_space (A:num->A->bool) n.
      (!i. i <= n ==> A i IN prob_events p)
      ==> UNIONS (IMAGE A (0..n)) IN prob_events p`,
   ("@binding:Probability/random_variables.ml:435:4:PROB_FINITE_INDEXED_UNION_IN_EVENTS:0", {miz|!(p:(A)prob_space) A n. ((forall i. i <= n ==> A i IN prob_events p)
==> UNIONS (IMAGE A (0..n)) IN prob_events p)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  let n be num;
  assume forall i. i <= n ==> A i IN prob_events p [hyp];
  IMAGE A (0..n) SUBSET prob_events p /\ FINITE (IMAGE A (0..n)) [sufficient]
  proof
    thus IMAGE A (0..n) SUBSET prob_events p
    proof
      forall x. x IN 0..n ==> A x IN prob_events p [sufficient3]
      proof
        let x be num;
        assume x IN 0..n [hyp2];
        0 <= x /\ x <= n ==> x <= n [sufficient5] by ARITH_TAC;
        x <= n [sufficient4] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_NUMSEG])), hyp2, sufficient5;
      qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp, hyp2, sufficient4;
    qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE], sufficient3;
    thus FINITE (IMAGE A (0..n))
    proof
      FINITE (0..n) [sufficient2] by REWRITE_TAC [FINITE_NUMSEG];
    qed by MATCH_MP_TAC FINITE_IMAGE, sufficient2;
  end;
qed by MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS, sufficient;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Boole's inequality (finite subadditivity for indexed families)            *)
(* ------------------------------------------------------------------------- *)

let PROB_FINITE_SUBADDITIVE = Miz3_inline.prove
  (`!p:A prob_space (A:num->A->bool) n.
      (!i. i <= n ==> A i IN prob_events p)
      ==> prob p (UNIONS (IMAGE A (0..n))) <= sum (0..n) (\i. prob p (A i))`,
   ("@binding:Probability/random_variables.ml:453:4:PROB_FINITE_SUBADDITIVE:0", {miz|!(p:(A)prob_space) A n. ((forall i. i <= n ==> A i IN prob_events p)
==> prob p (UNIONS (IMAGE A (0..n))) <= sum (0..n) (\i. prob p (A i)))
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  (forall i. i <= 0 ==> A i IN prob_events p)
  ==> prob p (UNIONS (IMAGE A (0..0))) <= sum (0..0) (\i. prob p (A i)) [base]
  proof
    (forall i. i <= 0 ==> A i IN prob_events p)
    ==> prob p (A 0) <= prob p (A 0) [sufficient2]
    proof
      assume forall i. i <= 0 ==> A i IN prob_events p [hyp];
    qed by REAL_ARITH_TAC, hyp;
    (forall i. i <= 0 ==> A i IN prob_events p)
    ==> prob p (A 0 UNION {}) <= sum {0} (\i. prob p (A i)) [sufficient] by REWRITE_TAC [SUM_SING; UNION_EMPTY], sufficient2;
  qed by REWRITE_TAC [NUMSEG_SING; IMAGE_CLAUSES; UNIONS_INSERT; UNIONS_0], sufficient;
  now [step]
    let n be num;
    assume (forall i. i <= n ==> A i IN prob_events p)
    ==> prob p (UNIONS (IMAGE A (0..n))) <= sum (0..n) (\i. prob p (A i)) [hyp2];
    thus (forall i. i <= SUC n ==> A i IN prob_events p)
    ==> prob p (UNIONS (IMAGE A (0..SUC n))) <=
        sum (0..SUC n) (\i. prob p (A i))
    proof
      assume forall i. i <= SUC n ==> A i IN prob_events p [hyp3];
      exists y.
          prob p (A (SUC n) UNION UNIONS (IMAGE A (0..n))) <= y /\
          y <= sum (0..n) (\i. prob p (A i)) + prob p (A (SUC n)) [sufficient6]
      proof
        take prob p (A (SUC n)) + prob p (UNIONS (IMAGE A (0..n)));
        thus prob p (A (SUC n) UNION UNIONS (IMAGE A (0..n))) <=
        prob p (A (SUC n)) + prob p (UNIONS (IMAGE A (0..n)))
        proof
          A (SUC n) IN prob_events p /\ UNIONS (IMAGE A (0..n)) IN prob_events p [sufficient10]
          proof
            thus A (SUC n) IN prob_events p
            proof
              SUC n <= SUC n [sufficient15] by ARITH_TAC, hyp2;
            qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, sufficient15;
            thus UNIONS (IMAGE A (0..n)) IN prob_events p
            proof
              IMAGE A (0..n) SUBSET prob_events p /\ FINITE (IMAGE A (0..n)) [sufficient11]
              proof
                thus IMAGE A (0..n) SUBSET prob_events p
                proof
                  forall x. 0 <= x /\ x <= n ==> A x IN prob_events p [sufficient13]
                  proof
                    let x be num;
                    assume 0 <= x /\ x <= n [hyp5];
                    x <= SUC n [sufficient14] by ASM_ARITH_TAC, hyp5;
                  qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, hyp5, sufficient14;
                qed by REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_NUMSEG], sufficient13;
                thus FINITE (IMAGE A (0..n))
                proof
                  FINITE (0..n) [sufficient12] by REWRITE_TAC [FINITE_NUMSEG];
                qed by MATCH_MP_TAC FINITE_IMAGE, sufficient12;
              end;
            qed by MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS, sufficient11;
          end;
        qed by MATCH_MP_TAC PROB_SUBADDITIVE, sufficient10;
        thus prob p (A (SUC n)) + prob p (UNIONS (IMAGE A (0..n))) <=
        sum (0..n) (\i. prob p (A i)) + prob p (A (SUC n))
        proof
          forall i. i <= n ==> A i IN prob_events p [sufficient8]
          proof
            let i be num;
            assume i <= n [hyp4];
            i <= SUC n [sufficient9] by ASM_ARITH_TAC, hyp4;
          qed by FIRST_X_ASSUM MATCH_MP_TAC, hyp3, hyp4, sufficient9;
          prob p (UNIONS (IMAGE A (0..n))) <= sum (0..n) (\i. prob p (A i)) [sufficient7] by FIRST_X_ASSUM MATCH_MP_TAC, hyp2, hyp3, sufficient8;
        qed by MATCH_MP_TAC (REAL_ARITH `(b:real) <= c ==> a + b <= c + a`), sufficient7;
      end;
      prob p (A (SUC n) UNION UNIONS (IMAGE A (0..n))) <=
      sum (0..n) (\i. prob p (A i)) + prob p (A (SUC n)) [sufficient5] by MATCH_MP_TAC REAL_LE_TRANS, sufficient6;
      prob p (UNIONS (IMAGE A (SUC n INSERT (0..n)))) <=
      sum (0..n) (\i. prob p (A i)) + prob p (A (SUC n)) [sufficient4] by REWRITE_TAC [IMAGE_CLAUSES; UNIONS_INSERT], sufficient5;
      prob p (UNIONS (IMAGE A (0..SUC n))) <=
      sum (0..n) (\i. prob p (A i)) + prob p (A (SUC n)) [sufficient3] by REWRITE_TAC [NUMSEG_CLAUSES; ARITH_RULE `0 <= SUC n`], sufficient4;
    qed by REWRITE_TAC [SUM_CLAUSES_NUMSEG; ARITH_RULE `0 <= SUC n`], sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Monotonicity helpers for increasing sequences                             *)
(* ------------------------------------------------------------------------- *)

let INCREASING_MONO = Miz3_inline.prove
  (`!(A:num->A->bool) m n.
      (!k. A k SUBSET A (SUC k)) /\ m <= n ==> A m SUBSET A n`,
   ("@binding:Probability/random_variables.ml:487:4:INCREASING_MONO:0", {miz|!(A :num->A->bool) m n.
    (!k. (A :num->A->bool) k SUBSET (A :num->A->bool) (SUC k)) /\
    m <= n
    ==> (A :num->A->bool) m SUBSET (A :num->A->bool) n [1]
proof
  let A be num->A->bool;
  !m n. (!k. A k SUBSET A (SUC k)) /\ m <= n ==> A m SUBSET A n [2]
  proof
    let m be num;
    (!k. A k SUBSET A (SUC k)) /\ m <= 0 ==> A m SUBSET A 0 [3]
      by SIMP_TAC [LE; SUBSET_REFL];
    !n.
    ((!k. A k SUBSET A (SUC k)) /\ m <= n ==> A m SUBSET A n)
    ==> (!k. A k SUBSET A (SUC k)) /\ m <= SUC n
    ==> A m SUBSET A (SUC n) [4]
    proof
      let n be num;
      assume (!k. A k SUBSET A (SUC k)) /\ m <= n ==> A m SUBSET A n [5];
      m <= SUC n
      ==> (!k. A k SUBSET A (SUC k))
      ==> A m SUBSET A (SUC n) [6]
      proof
        assume m <= SUC n [7];
        assume !k. A k SUBSET A (SUC k) [8];
        m = SUC n ==> A m SUBSET A (SUC n) [9]
        proof
          assume m = SUC n [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),5,8,7,10;
        ~(m = SUC n) ==> A m SUBSET A (SUC n) [11]
        proof
          assume ~(m = SUC n) [12];
          m <= n [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),8,7,12;
          (!k. A k SUBSET A (SUC k)) /\ m <= n [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),8,7,12,8,13;
          A m SUBSET A n [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,8,7,12,14;
          A n SUBSET A (SUC n) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),5,8,7,12;
          A m SUBSET A n /\ A n SUBSET A (SUC n) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,8,7,12,15,16;
          ?t. A m SUBSET t /\ t SUBSET A (SUC n) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(A:num->A->bool) n")),5,8,7,12,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),5,8,7,12,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m = SUC n")),5,8,7,9,11;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let INCREASING_UNION_DECOMP = Miz3_inline.prove
  (`!(A:num->A->bool).
      (!n. A n SUBSET A (SUC n))
      ==> UNIONS {A n | n IN (:num)} =
          A 0 UNION UNIONS {A (SUC n) DIFF A n | n IN (:num)}`,
   ("@binding:Probability/random_variables.ml:500:4:INCREASING_UNION_DECOMP:0", {miz|!(A :num->A->bool).
    (!n. (A :num->A->bool) n SUBSET (A :num->A->bool) (SUC n))
    ==> UNIONS {(A :num->A->bool) n | n IN (:num)} =
        (A :num->A->bool) 0 UNION
        UNIONS
        {(A :num->A->bool) (SUC n) DIFF (A :num->A->bool) n | n IN
                                                              (:num)} [1]
proof
  let A be num->A->bool;
  assume !n. A n SUBSET A (SUC n) [2];
  !x. (?n. x IN A n) = (x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n)) [3]
  proof
    let x be A;
    !n. x IN A n ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [4]
    proof
      let n be num;
      x IN A 0 ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [5]
      proof
        assume x IN A 0 [6];
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ1_TAC),2,6,6;
      !n.
          (x IN A n ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n))
          ==> x IN A (SUC n)
          ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [7]
      proof
        let n be num;
        assume x IN A n ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [8];
        x IN A (SUC n) ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [9]
        proof
          assume x IN A (SUC n) [10];
          ~(x IN A n) ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [11]
          proof
            assume ~(x IN A n) [12];
            x IN A (SUC n) /\ ~(x IN A n) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),2,8,10,12;
            x IN A (SUC n) DIFF A n [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF]),2,8,10,12,13;
            ?n. x IN A (SUC n) DIFF A n [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),2,8,10,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),2,8,10,12,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN A (n:num)")),2,8,10,8,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),2,8,9;
      !n. x IN A n ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [16]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),2,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),2,16;
    (?n. x IN A n) ==> x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") MP_TAC)),2,4;
    x IN A 0 ==> (?n. x IN A n) [18]
    proof
      assume x IN A 0 [19];
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),2,19,19;
    (?n. x IN A (SUC n) DIFF A n) ==> (?n. x IN A n) [20]
    proof
      assume ?n. x IN A (SUC n) DIFF A n [21];
      !n. x IN A (SUC n) DIFF A n ==> (?n. x IN A n) [22]
      proof
        let n be num;
        ~(x IN A n) ==> x IN A (SUC n) ==> (?n. x IN A n) [23]
        proof
          assume ~(x IN A n) [24];
          assume x IN A (SUC n) [25];
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),2,25,24,25;
        x IN A (SUC n) /\ ~(x IN A n) ==> (?n. x IN A n) [26]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,23;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_DIFF]),2,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "n:num") MP_TAC)),2,21,22;
    x IN A 0 \/ (?n. x IN A (SUC n) DIFF A n) ==> (?n. x IN A n) [27]
      by MIZ3_HOL_BRANCHES [""] 2 (DISCH_THEN DISJ_CASES_TAC),2,18,20;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,17,27;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV]),2,3;
|miz}));;

let INCREASING_A0_DISJOINT_DIFFS = Miz3_inline.prove
  (`!(A:num->A->bool).
      (!n. A n SUBSET A (SUC n))
      ==> DISJOINT (A 0) (UNIONS {A (SUC n) DIFF A n | n IN (:num)})`,
   ("@binding:Probability/random_variables.ml:521:4:INCREASING_A0_DISJOINT_DIFFS:0", {miz|!(A :num->A->bool).
    (!n. (A :num->A->bool) n SUBSET (A :num->A->bool) (SUC n))
    ==> DISJOINT ((A :num->A->bool) 0)
        (UNIONS
        {(A :num->A->bool) (SUC n) DIFF (A :num->A->bool) n | n IN
                                                              (:num)}) [1]
proof
  let A be num->A->bool;
  assume !n. A n SUBSET A (SUC n) [2];
  !x. ~(x IN A 0 /\ (?n. x IN A (SUC n) /\ ~(x IN A n))) [3]
  proof
    let x be A;
    x IN A 0 ==> ~(x IN A 0 /\ (?n. x IN A (SUC n) /\ ~(x IN A n))) [4]
    proof
      assume x IN A 0 [5];
      !n. ~(x IN A (SUC n)) \/ x IN A n [6]
      proof
        let n be num;
        !k. A k SUBSET A (SUC k) [7] by ACCEPT_TAC,2;
        0 <= n [8] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LE_0]),2,5;
        (!k. A k SUBSET A (SUC k)) /\ 0 <= n [9]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,5,7,8;
        A 0 SUBSET A n [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INCREASING_MONO),2,5,9;
        A 0 SUBSET A n ==> x IN A n [11]
        proof
          assume A 0 SUBSET A n [12];
          (!x. x IN A 0 ==> x IN A n)
          ==> x IN A 0
          ==> (!n x. x IN A n ==> x IN A (SUC n))
          ==> x IN A n [13]
          proof
            assume !x. x IN A 0 ==> x IN A n [14];
            assume x IN A 0 [15];
            assume !n x. x IN A n ==> x IN A (SUC n) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),16,15,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET])),2,5,12,13;
        x IN A n [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(A:num->A->bool) 0 SUBSET A n") ASSUME_TAC),2,5,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),2,5,17;
      ~(?n. x IN A (SUC n) /\ ~(x IN A n)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM; DE_MORGAN_THM]),2,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,5,18;
    ~(x IN A 0) ==> ~(x IN A 0 /\ (?n. x IN A (SUC n) /\ ~(x IN A n))) [19]
    proof
      assume ~(x IN A 0) [20];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,20;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN A 0")),2,4,19;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [DISJOINT;
  EXTENSION;
  IN_INTER;
  NOT_IN_EMPTY;
  UNIONS_GSPEC;
  IN_ELIM_THM;
  IN_UNIV;
  IN_DIFF]),2,3;
|miz}));;


(* ------------------------------------------------------------------------- *)
(* Continuity of probability from below                                      *)
(* If A_0 SUBSET A_1 SUBSET ... and A = UNIONS A_n, then P(A_n) --> P(A)     *)
(* Uses ---> and sequentially from the library                               *)
(* ------------------------------------------------------------------------- *)

let PROB_CONTINUITY_FROM_BELOW = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n. A n IN prob_events p) /\
      (!n. A n SUBSET A (SUC n))
      ==> ((\n. prob p (A n)) --->
           prob p (UNIONS {A n | n IN (:num)})) sequentially`,
   ("@binding:Probability/random_variables.ml:544:4:PROB_CONTINUITY_FROM_BELOW:0", {miz|!p (A :num->A->bool).
    (!n. (A :num->A->bool) n IN prob_events p) /\
    (!n. (A :num->A->bool) n SUBSET (A :num->A->bool) (SUC n))
    ==> ((\n. prob p ((A :num->A->bool) n)) --->
         prob p (UNIONS {(A :num->A->bool) n | n IN (:num)}))
        sequentially [1]
proof
  !p (A :num->A->bool).
      (!n. (A :num->A->bool) n SUBSET (A :num->A->bool) (SUC n))
      ==> (!n. (A :num->A->bool) n IN prob_events p)
      ==> ((\n. prob p ((A :num->A->bool) n)) --->
           prob p (UNIONS {(A :num->A->bool) n | n IN (:num)}))
          sequentially [2]
  proof
    let p be (A)prob_space;
    let A be num->A->bool;
    assume !n. A n SUBSET A (SUC n) [3];
    assume !n. A n IN prob_events p [4];
    !B.
    (\n. A (SUC n) DIFF A n) = B
    ==> ((\n. prob p (A n)) ---> prob p (UNIONS {A n | n IN (:num)}))
    sequentially [5]
    proof
      let B be num->A->bool;
      assume (\n. A (SUC n) DIFF A n) = B [6];
      !n. B n IN prob_events p [7]
      proof
        let n be num;
        A (SUC n) IN prob_events p /\ A n IN prob_events p [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
        A (SUC n) DIFF A n IN prob_events p [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_IN_EVENTS),4,3,6,8;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "B"),4,3,6,9;
      (!n. B n IN prob_events p)
      ==> ((\n. prob p (A n)) ---> prob p (UNIONS {A n | n IN (:num)}))
          sequentially [10]
      proof
        assume !n. B n IN prob_events p [11];
        !i j.
            ~(i = j)
            ==> DISJOINT (A (SUC i) DIFF A i) (A (SUC j) DIFF A j) [12]
        proof
          let i j be num;
          ~(i = j)
          ==> DISJOINT (A (SUC i) DIFF A i) (A (SUC j) DIFF A j) [13]
          proof
            assume ~(i = j) [14];
            !x.
                ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                  x IN A (SUC j) /\
                  ~(x IN A j)) [15]
            proof
              let x be A;
              i < j
              ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                    x IN A (SUC j) /\
                    ~(x IN A j)) [16]
              proof
                assume i < j [17];
                !k. A k SUBSET A (SUC k) [18] by ACCEPT_TAC,3;
                SUC i <= j [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,6,11,14,17;
                (!k. A k SUBSET A (SUC k)) /\ SUC i <= j [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,11,14,17,18,19;
                A (SUC i) SUBSET A j [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCREASING_MONO),4,3,6,11,14,17,20;
                (!x. x IN A (SUC i) ==> x IN A j)
                ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                      x IN A (SUC j) /\
                      ~(x IN A j)) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,6,11,14,17;
                A (SUC i) SUBSET A j
                ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                      x IN A (SUC j) /\
                      ~(x IN A j)) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,6,11,14,17,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:num->A->bool) (SUC i) SUBSET A j") MP_TAC),4,3,6,11,14,17,21,23;
              ~(i < j)
              ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                    x IN A (SUC j) /\
                    ~(x IN A j)) [24]
              proof
                assume ~(i < j) [25];
                !k. A k SUBSET A (SUC k) [26] by ACCEPT_TAC,3;
                SUC j <= i [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,6,11,14,25;
                (!k. A k SUBSET A (SUC k)) /\ SUC j <= i [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,11,14,25,26,27;
                A (SUC j) SUBSET A i [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCREASING_MONO),4,3,6,11,14,25,28;
                (!x. x IN A (SUC j) ==> x IN A i)
                ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                      x IN A (SUC j) /\
                      ~(x IN A j)) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),4,3,6,11,14,25;
                A (SUC j) SUBSET A i
                ==> ~((x IN A (SUC i) /\ ~(x IN A i)) /\
                      x IN A (SUC j) /\
                      ~(x IN A j)) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,6,11,14,25,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:num->A->bool) (SUC j) SUBSET A i") MP_TAC),4,3,6,11,14,25,29,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "i:num < j")),4,3,6,11,14,16,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_DIFF]),4,3,6,11,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,3,6,11,13;
        !i j. ~(i = j) ==> DISJOINT (B i) (B j) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "B"),4,3,6,11,12;
        (!i j. ~(i = j) ==> DISJOINT (B i) (B j))
        ==> ((\n. prob p (A n)) --->
             prob p (UNIONS {A n | n IN (:num)}))
            sequentially [33]
        proof
          assume !i j. ~(i = j) ==> DISJOINT (B i) (B j) [34];
          UNIONS {B n | n IN (:num)} IN prob_events p [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS),4,3,6,11,34,11;
          UNIONS {B n | n IN (:num)} IN prob_events p
          ==> ((\n. prob p (A n)) --->
               prob p (UNIONS {A n | n IN (:num)}))
              sequentially [36]
          proof
            assume UNIONS {B n | n IN (:num)} IN prob_events p [37];
            UNIONS {A n | n IN (:num)} =
            A 0 UNION UNIONS {A (SUC n) DIFF A n | n IN (:num)} [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCREASING_UNION_DECOMP),4,3,6,11,34,37,3;
            UNIONS {A n | n IN (:num)} =
            A 0 UNION UNIONS {B n | n IN (:num)} [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),4,3,6,11,34,37,38;
            DISJOINT (A 0) (UNIONS {A (SUC n) DIFF A n | n IN (:num)}) [40]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INCREASING_A0_DISJOINT_DIFFS),4,3,6,11,34,37,3;
            DISJOINT (A 0) (UNIONS {B n | n IN (:num)}) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),4,3,6,11,34,37,40;
            A 0 IN prob_events p /\
            UNIONS {B n | n IN (:num)} IN prob_events p /\
            DISJOINT (A 0) (UNIONS {B n | n IN (:num)}) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,11,34,37,41;
            prob p (A 0 UNION UNIONS {B n | n IN (:num)}) =
            real_add (prob p (A 0))
            (prob p (UNIONS {B n | n IN (:num)})) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_ADDITIVE),4,3,6,11,34,37,42;
            prob p (UNIONS {A n | n IN (:num)}) =
            real_add (prob p (A 0))
            (prob p (UNIONS {B n | n IN (:num)})) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(A:num->A->bool) n | n IN (:num)} =\n                   A 0 UNION UNIONS {(B:num->A->bool) n | n IN (:num)}")
  SUBST1_TAC),4,3,6,11,34,37,39,43;
            prob p (UNIONS {A n | n IN (:num)}) =
            real_add (prob p (A 0))
            (prob p (UNIONS {B n | n IN (:num)}))
            ==> ((\n. prob p (A n)) --->
                 prob p (UNIONS {A n | n IN (:num)}))
                sequentially [45]
            proof
              assume prob p (UNIONS {A n | n IN (:num)}) =
                     real_add (prob p (A 0))
                     (prob p (UNIONS {B n | n IN (:num)})) [46];
              !N.
                  sum (0..N) (\n. prob p (B n)) =
                  real_sub (prob p (A (SUC N))) (prob p (A 0)) [47]
              proof
                let N be num;
                !n.
                    prob p (B n) =
                    real_sub (prob p (A (SUC n))) (prob p (A n)) [48]
                proof
                  let n be num;
                  A n IN prob_events p /\
                  A (SUC n) IN prob_events p /\
                  A n SUBSET A (SUC n) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,11,34,37,46;
                  prob p (A (SUC n) DIFF A n) =
                  real_sub (prob p (A (SUC n))) (prob p (A n)) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_SUBSET),4,3,6,11,34,37,46,49;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),4,3,6,11,34,37,46,50;
                sum (0..N)
                (\n. real_sub (prob p (A (SUC n))) (prob p (A n))) =
                real_sub (prob p (A (SUC N))) (prob p (A 0)) [51]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD1; SUM_DIFFS_ALT; LE_0]),4,3,6,11,34,37,46;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. prob (p:A prob_space) ((B:num->A->bool) n) =\n                        prob p ((A:num->A->bool) (SUC n)) - prob p (A n)")
  (fun th -> REWRITE_TAC [th])),4,3,6,11,34,37,46,48,51;
              (!N.
                   sum (0..N) (\n. prob p (B n)) =
                   real_sub (prob p (A (SUC N))) (prob p (A 0)))
              ==> ((\n. prob p (A n)) --->
                   prob p (UNIONS {A n | n IN (:num)}))
                  sequentially [52]
              proof
                assume !N.
                           sum (0..N) (\n. prob p (B n)) =
                           real_sub (prob p (A (SUC N))) (prob p (A 0)) [53];
                !e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (real_abs
                                     (real_sub (prob p (A n))
                                     (prob p
                                     (UNIONS {A n | n IN (:num)}))))
                                     e) [54]
                proof
                  let e be real;
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n.
                               N <= n
                               ==> real_lt
                                   (real_abs
                                   (real_sub (prob p (A n))
                                   (prob p
                                   (UNIONS {A n | n IN (:num)}))))
                                   e) [55]
                  proof
                    assume real_lt (real_of_num 0) e [56];
                    !N0.
                        (!n.
                             N0 <= n
                             ==> real_lt
                                 (real_abs
                                 (real_sub
                                  (real_sub (prob p (A (SUC n)))
                                  (prob p (A 0)))
                                 (prob p (UNIONS {B n | n IN (:num)}))))
                                 e)
                        ==> (?N.
                                 !n.
                                     N <= n
                                     ==> real_lt
                                         (real_abs
                                         (real_sub (prob p (A n))
                                         (real_add (prob p (A 0))
                                         (prob p
                                         (UNIONS {B n | n IN (:num)})))))
                                         e) [57]
                    proof
                      let N0 be num;
                      assume !n.
                                 N0 <= n
                                 ==> real_lt
                                     (real_abs
                                     (real_sub
                                      (real_sub (prob p (A (SUC n)))
                                      (prob p (A 0)))
                                     (prob p
                                     (UNIONS {B n | n IN (:num)}))))
                                     e [58];
                      !n.
                          SUC N0 <= n
                          ==> real_lt
                              (real_abs
                              (real_sub (prob p (A n))
                              (real_add (prob p (A 0))
                              (prob p (UNIONS {B n | n IN (:num)})))))
                              e [59]
                      proof
                        let n be num;
                        SUC N0 <= n
                        ==> real_lt
                            (real_abs
                            (real_sub (prob p (A n))
                            (real_add (prob p (A 0))
                            (prob p (UNIONS {B n | n IN (:num)})))))
                            e [60]
                        proof
                          assume SUC N0 <= n [61];
                          n = SUC (n - 1) /\ N0 <= n - 1 [62]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,6,11,34,37,46,53,56,58,61;
                          ?m. n = SUC m /\ N0 <= m [63]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - 1")),4,3,6,11,34,37,46,53,56,58,61,62;
                          !m.
                              N0 <= m
                              ==> n = SUC m
                              ==> real_lt
                                  (real_abs
                                  (real_sub (prob p (A n))
                                  (real_add (prob p (A 0))
                                  (prob p (UNIONS {B n | n IN (:num)})))))
                                  e [64]
                          proof
                            let m be num;
                            assume N0 <= m [65];
                            assume n = SUC m [66];
                            real_lt
                            (real_abs
                            (real_sub
                             (real_sub (prob p (A (SUC m)))
                             (prob p (A 0)))
                            (prob p (UNIONS {B n | n IN (:num)}))))
                            e
                            ==> real_lt
                                (real_abs
                                (real_sub (prob p (A (SUC m)))
                                (real_add (prob p (A 0))
                                (prob p (UNIONS {B n | n IN (:num)})))))
                                e [67]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ARITH (parse_term "x - a - b = x - (a + b):real")]),4,3,6,11,34,37,46,53,56,61,66,65;
                            real_lt
                            (real_abs
                            (real_sub
                             (real_sub (prob p (A (SUC m)))
                             (prob p (A 0)))
                            (prob p (UNIONS {B n | n IN (:num)}))))
                            e
                            ==> real_lt
                                (real_abs
                                (real_sub (prob p (A n))
                                (real_add (prob p (A 0))
                                (prob p (UNIONS {B n | n IN (:num)})))))
                                e [68]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (check ((o) is_eq concl)))),4,3,6,11,34,37,46,53,56,61,66,65,67;
                            (N0 <= m
                             ==> real_lt
                                 (real_abs
                                 (real_sub
                                  (real_sub (prob p (A (SUC m)))
                                  (prob p (A 0)))
                                 (prob p (UNIONS {B n | n IN (:num)}))))
                                 e)
                            ==> real_lt
                                (real_abs
                                (real_sub (prob p (A n))
                                (real_add (prob p (A 0))
                                (prob p (UNIONS {B n | n IN (:num)})))))
                                e [69]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,6,11,34,37,46,53,56,61,66,65,65,68;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),4,3,6,11,34,37,46,53,56,58,61,66,65,69;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m:num. n = SUC m /\\ N0 <= m")
  (CHOOSE_THEN STRIP_ASSUME_TAC)),4,3,6,11,34,37,46,53,56,58,61,63,64;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,6,11,34,37,46,53,56,58,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC N0")),4,3,6,11,34,37,46,53,56,58,59;
                    (?N.
                         !n.
                             N <= n
                             ==> real_lt
                                 (real_abs
                                 (real_sub
                                  (real_sub (prob p (A (SUC n)))
                                  (prob p (A 0)))
                                 (prob p (UNIONS {B n | n IN (:num)}))))
                                 e)
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (real_abs
                                     (real_sub (prob p (A n))
                                     (real_add (prob p (A 0))
                                     (prob p
                                     (UNIONS {B n | n IN (:num)})))))
                                     e) [70]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "N0:num"))),4,3,6,11,34,37,46,53,56,57;
                    (real_lt (real_of_num 0) e
                     ==> (?N.
                              !n.
                                  N <= n
                                  ==> real_lt
                                      (real_abs
                                      (real_sub
                                       (sum (0..n) (\n. prob p (B n)))
                                      (prob p
                                      (UNIONS {B n | n IN (:num)}))))
                                      e))
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (real_abs
                                     (real_sub (prob p (A n))
                                     (real_add (prob p (A 0))
                                     (prob p
                                     (UNIONS {B n | n IN (:num)})))))
                                     e) [71]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,11,34,37,46,53,56,70;
                    (!e.
                         real_lt (real_of_num 0) e
                         ==> (?N.
                                  !n.
                                      N <= n
                                      ==> real_lt
                                          (real_abs
                                          (real_sub
                                           (sum (0..n)
                                           (\n. prob p (B n)))
                                          (prob p
                                          (UNIONS {B n | n IN (:num)}))))
                                          e))
                    ==> (?N.
                             !n.
                                 N <= n
                                 ==> real_lt
                                     (real_abs
                                     (real_sub (prob p (A n))
                                     (real_add (prob p (A 0))
                                     (prob p
                                     (UNIONS {B n | n IN (:num)})))))
                                     e) [72]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "e:real")))),4,3,6,11,34,37,46,53,56,71;
                    ((\(n:num).
                          (prob:(A)prob_space->(A->bool)->real)
                          (p:(A)prob_space)
                          ((B:num->A->bool) (n:num))) real_sums
                     (prob:(A)prob_space->(A->bool)->real)
                     (p:(A)prob_space)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     {(B:num->A->bool) (n:num) | (n:num) IN (:num)}))
                    ((from:num->num->bool) 0)
                    ==> (?(N:num).
                             !(n:num).
                                 (N:num) <= (n:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((prob:(A)prob_space->(A->bool)->real)
                                       (p:(A)prob_space)
                                      ((A:num->A->bool) (n:num)))
                                     ((real_add:real->real->real)
                                      ((prob:(A)prob_space->(A->bool)->real)
                                       (p:(A)prob_space)
                                      ((A:num->A->bool) 0))
                                     ((prob:(A)prob_space->(A->bool)->real)
                                      (p:(A)prob_space)
                                     ((UNIONS:((A->bool)->bool)->A->bool)
                                     {(B:num->A->bool) (n:num) | 
                                     (n:num) IN
                                     (:num)})))))
                                     (e:real)) [73]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_sums; FROM_0; INTER_UNIV; REALLIM_SEQUENTIALLY]),4,3,6,11,34,37,46,53,56,72;
                    ((!(n:num).
                          (B:num->A->bool) (n:num) IN
                          (prob_events:(A)prob_space->(A->bool)->bool)
                          (p:(A)prob_space)) /\
                     (!(i:num) (j:num).
                          ~((i:num) = (j:num))
                          ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                              ((B:num->A->bool) (i:num))
                              ((B:num->A->bool) (j:num)))
                     ==> ((\(n:num).
                               (prob:(A)prob_space->(A->bool)->real)
                               (p:(A)prob_space)
                               ((B:num->A->bool) (n:num))) real_sums
                          (prob:(A)prob_space->(A->bool)->real)
                          (p:(A)prob_space)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          {(B:num->A->bool) (n:num) | (n:num) IN (:num)}))
                         ((from:num->num->bool) 0))
                    ==> (?(N:num).
                             !(n:num).
                                 (N:num) <= (n:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((prob:(A)prob_space->(A->bool)->real)
                                       (p:(A)prob_space)
                                      ((A:num->A->bool) (n:num)))
                                     ((prob:(A)prob_space->(A->bool)->real)
                                      (p:(A)prob_space)
                                     ((UNIONS:((A->bool)->bool)->A->bool)
                                     {(A:num->A->bool) (n:num) | 
                                     (n:num) IN
                                     (:num)}))))
                                     (e:real)) [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,11,34,37,46,53,56,73;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:A prob_space"; parse_term "B:num->A->bool"]
     PROB_COUNTABLY_ADDITIVE)),4,3,6,11,34,37,46,53,56,74;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,6,11,34,37,46,53,55;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REALLIM_SEQUENTIALLY]),4,3,6,11,34,37,46,53,54;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!N. sum (0..N) (\\n. prob (p:A prob_space) ((B:num->A->bool) n)) =\n          prob p ((A:num->A->bool) (SUC N)) - prob p (A 0)")
  ASSUME_TAC),4,3,6,11,34,37,46,47,52;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) (UNIONS {(A:num->A->bool) n | n IN (:num)}) =\n      prob p (A 0) + prob p (UNIONS {(B:num->A->bool) n | n IN (:num)})")
  ASSUME_TAC),4,3,6,11,34,37,44,45;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "UNIONS {(B:num->A->bool) n | n IN (:num)} IN\n                  prob_events (p:A prob_space)")
  ASSUME_TAC),4,3,6,11,34,35,36;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!i j. ~(i = j) ==> DISJOINT ((B:num->A->bool) i) (B j)")
  ASSUME_TAC),4,3,6,11,32,33;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n:num. (B:num->A->bool) n IN prob_events (p:A prob_space)")
  ASSUME_TAC),4,3,6,7,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "B = \\n:num. A(SUC n) DIFF (A:num->A->bool) n")),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PROB_CONTINUITY_FROM_ABOVE = Miz3_inline.prove
  (`!p:A prob_space A.
      (!n. A n IN prob_events p) /\
      (!n. A (SUC n) SUBSET A n)
      ==> ((\n. prob p (A n)) --->
           prob p (INTERS {A n | n IN (:num)})) sequentially`,
   ("@binding:Probability/random_variables.ml:623:4:PROB_CONTINUITY_FROM_ABOVE:0", {miz|!(p:(A)prob_space) A. ((forall n. A n IN prob_events p) /\ (forall n. A (SUC n) SUBSET A n)
==> ((\n. prob p (A n)) ---> prob p (INTERS {A n | n IN (:num)}))
    sequentially)
proof
  let p be (A)prob_space;
  let A be num->A->bool;
  assume (forall n. A n IN prob_events p) /\ (forall n. A (SUC n) SUBSET A n) [hyp];
  forall n. A n IN prob_events p [part] by MESON_TAC, hyp;
  forall n. A (SUC n) SUBSET A n [part2] by MESON_TAC, hyp;
  set C = \n. A 0 DIFF A n [definition];
  (\n. A 0 DIFF A n) = C [fold] by SYM, definition;
  forall n. A n SUBSET A 0 [fact]
  proof
    A 0 SUBSET A 0 [base] by REWRITE_TAC [SUBSET_REFL];
    now [step]
      let n be num;
      assume A n SUBSET A 0 [hyp11];
      thus A (SUC n) SUBSET A 0 by ASM_MESON_TAC [SUBSET_TRANS], part, part2, fold, hyp11;
    end;
  qed by INDUCT_TAC, base, step;
  forall n. C n IN prob_events p [fact2]
  proof
    let n be num;
    A 0 IN prob_events p /\ A n IN prob_events p [sufficient27] by ASM_REWRITE_TAC [], part;
    A 0 DIFF A n IN prob_events p [sufficient26] by MATCH_MP_TAC PROB_DIFF_IN_EVENTS, sufficient27;
  qed by EXPAND_TAC "C", part, part2, fold, fact, sufficient26;
  forall n. C n SUBSET C (SUC n) [fact3]
  proof
    let n be num;
    A 0 DIFF A n SUBSET A 0 DIFF A (SUC n) [sufficient25] by ASM SET_TAC [], part, part2, fold, fact, fact2;
  qed by EXPAND_TAC "C", part, part2, fold, fact, fact2, sufficient25;
  INTERS {A n | n IN (:num)} SUBSET A 0 [fact4]
  proof
    forall x. (forall t. (exists n. t = A n) ==> x IN t) ==> x IN A 0 [sufficient23]
    proof
      let x be A;
      assume forall t. (exists n. t = A n) ==> x IN t [hyp10];
      (exists n. A 0 = A n) ==> x IN A 0 [fact9] by SPEC `(A:num->A->bool) 0`, hyp10;
      exists n. A 0 = A n [first3]
      proof
        take 0;
      qed by REWRITE_TAC [];
      x IN A 0 ==> x IN A 0 [second3] by SIMP_TAC [];
      ((exists n. A 0 = A n) ==> x IN A 0) ==> x IN A 0 [sufficient24] by ANTS_TAC, part, part2, fold, fact, fact2, fact3, first3, second3;
    qed by MATCH_MP_TAC, sufficient24, fact9;
  qed by REWRITE_TAC [SUBSET; IN_INTERS; IN_ELIM_THM; IN_UNIV], sufficient23;
  INTERS {A n | n IN (:num)} IN prob_events p [fact5] by MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS, part;
  forall n. prob p (C n) = prob p (A 0) - prob p (A n) [fact6]
  proof
    let n be num;
    A n IN prob_events p /\ A 0 IN prob_events p /\ A n SUBSET A 0 [sufficient22] by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5;
    prob p (A 0 DIFF A n) = prob p (A 0) - prob p (A n) [sufficient21] by MATCH_MP_TAC PROB_DIFF_SUBSET, sufficient22;
  qed by EXPAND_TAC "C", part, part2, fold, fact, fact2, fact3, fact4, fact5, sufficient21;
  prob p (UNIONS {C n | n IN (:num)}) =
  prob p (A 0) - prob p (INTERS {A n | n IN (:num)}) [fact7]
  proof
    UNIONS {C n | n IN (:num)} = A 0 DIFF INTERS {A n | n IN (:num)} [first2]
    proof
      forall x.
          x IN UNIONS {A 0 DIFF A n | n IN (:num)} <=>
          x IN A 0 DIFF INTERS {A n | n IN (:num)} [sufficient9]
      proof
        let x be A;
        (exists t. (exists n. t = A 0 DIFF A n) /\ x IN t)
        ==> x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t) [forward]
        proof
          now [sufficient11]
            let m be num;
            let S be A->bool;
            assume S = A 0 DIFF A m [hyp4];
            thus x IN S ==> x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t)
            proof
              x IN A 0 /\ ~(x IN A m)
              ==> x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t) [sufficient13]
              proof
                assume x IN A 0 /\ ~(x IN A m) [hyp5];
                x IN A 0 [part3] by MESON_TAC, hyp5;
                ~(x IN A m) [part4] by MESON_TAC, hyp5;
                thus x IN A 0 by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part3, part4;
                thus ~(forall t. (exists n. t = A n) ==> x IN t)
                proof
                  exists t. ~((exists n. t = A n) ==> x IN t) [sufficient14]
                  proof
                    take A m;
                    (exists n. A m = A n) /\ ~(x IN A m) [sufficient15]
                    proof
                      thus exists n. A m = A n
                      proof
                        take m;
                      qed by REWRITE_TAC [];
                      thus ~(x IN A m) by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part3, part4;
                    end;
                  qed by REWRITE_TAC [NOT_IMP], sufficient15;
                qed by REWRITE_TAC [NOT_FORALL_THM], sufficient14;
              end;
              x IN A 0 DIFF A m
              ==> x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t) [sufficient12] by REWRITE_TAC [IN_DIFF], sufficient13;
            qed by FIRST_X_ASSUM SUBST_ALL_TAC, part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, hyp4, sufficient12;
          end;
        qed by DISCH_THEN
          (X_CHOOSE_THEN `S:A->bool`
             (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` ASSUME_TAC) MP_TAC)), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, sufficient11;
        now [backward]
          assume x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t) [hyp6];
          x IN A 0 [part5] by MESON_TAC, hyp6;
          ~(forall t. (exists n. t = A n) ==> x IN t) [part6] by MESON_TAC, hyp6;
          thus exists t. (exists n. t = A 0 DIFF A n) /\ x IN t
          proof
            now [sufficient18]
              let S be A->bool;
              let m be num;
              assume S = A m [hyp7];
              assume ~(x IN S) [hyp8];
              thus exists t. (exists n. t = A 0 DIFF A n) /\ x IN t
              proof
                now [sufficient19]
                  assume ~(x IN A m) [hyp9];
                  thus exists t. (exists n. t = A 0 DIFF A n) /\ x IN t
                  proof
                    take A 0 DIFF A m;
                    thus exists n. A 0 DIFF A m = A 0 DIFF A n
                    proof
                      take m;
                    qed by REWRITE_TAC [];
                    thus x IN A 0 DIFF A m by (REWRITE_TAC [IN_DIFF] THEN ASM_REWRITE_TAC []), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part5, hyp9;
                  end;
                end;
              qed by FIRST_X_ASSUM (fun th -> SUBST_ALL_TAC th), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part5, hyp7, hyp8, sufficient19;
            end;
            (exists t. (exists n. t = A n) /\ ~(x IN t))
            ==> (exists t. (exists n. t = A 0 DIFF A n) /\ x IN t) [sufficient17] by DISCH_THEN
              (X_CHOOSE_THEN `S:A->bool`
                 (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` ASSUME_TAC)
                    ASSUME_TAC)), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part5, sufficient18;
            (exists t. ~((exists n. t = A n) ==> x IN t))
            ==> (exists t. (exists n. t = A 0 DIFF A n) /\ x IN t) [sufficient16] by REWRITE_TAC [NOT_IMP], sufficient17;
          qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_FORALL_THM])), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, part5, part6, sufficient16;
        end;
        (exists t. (exists n. t = A 0 DIFF A n) /\ x IN t) <=>
        x IN A 0 /\ ~(forall t. (exists n. t = A n) ==> x IN t) [sufficient10] by EQ_TAC, forward, backward;
      qed by REWRITE_TAC [IN_UNIONS; IN_DIFF; IN_INTERS; IN_ELIM_THM; IN_UNIV], sufficient10;
      UNIONS {A 0 DIFF A n | n IN (:num)} =
      A 0 DIFF INTERS {A n | n IN (:num)} [sufficient8] by REWRITE_TAC [EXTENSION], sufficient9;
    qed by EXPAND_TAC "C", part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, sufficient8;
    prob p (A 0 DIFF INTERS {A n | n IN (:num)}) =
    prob p (A 0) - prob p (INTERS {A n | n IN (:num)}) [second2]
    proof
      INTERS {A n | n IN (:num)} IN prob_events p /\
      A 0 IN prob_events p /\
      INTERS {A n | n IN (:num)} SUBSET A 0 [sufficient20] by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6;
    qed by MATCH_MP_TAC PROB_DIFF_SUBSET, sufficient20;
  qed by SUBGOAL_THEN
    `UNIONS {(C:num->A->bool) n | n IN (:num)} =
         (A:num->A->bool) 0 DIFF INTERS {A n | n IN (:num)}`
    SUBST1_TAC, part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, first2, second2;
  forall e.
      &0 < e
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs
                       (prob p (A n) -
                        prob p (INTERS {A n | n IN (:num)})) <
                       e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp2];
    (forall n. C n IN prob_events p) /\ (forall n. C n SUBSET C (SUC n)) [first] by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2;
    ((\n. prob p (C n)) ---> prob p (UNIONS {C n | n IN (:num)}))
    sequentially
    ==> (exists N.
             forall n.
                 N <= n
                 ==> abs
                     (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) <
                     e) [second]
    proof
      (exists N.
           forall n.
               N <= n
               ==> abs
                   (prob p (A 0) -
                    prob p (A n) -
                    (prob p (A 0) - prob p (INTERS {A n | n IN (:num)}))) <
                   e)
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs
                       (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) <
                       e) [sufficient5]
      proof
        assume exists N.
            forall n.
                N <= n
                ==> abs
                    (prob p (A 0) -
                     prob p (A n) -
                     (prob p (A 0) - prob p (INTERS {A n | n IN (:num)}))) <
                    e [given];
        consider N such that forall n.
            N <= n
            ==> abs
                (prob p (A 0) -
                 prob p (A n) -
                 (prob p (A 0) - prob p (INTERS {A n | n IN (:num)}))) <
                e [given_fact] by MESON_TAC, given;
        forall n.
            N <= n
            ==> abs (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) < e [sufficient6]
        proof
          let n be num;
          assume N <= n [hyp3];
          N <= n
          ==> abs
              (prob p (A 0) -
               prob p (A n) -
               (prob p (A 0) - prob p (INTERS {A n | n IN (:num)}))) <
              e [fact8] by SPEC `n:num`, given_fact;
          (N <= n
           ==> abs
               (prob p (A 0) -
                prob p (A n) -
                (prob p (A 0) - prob p (INTERS {A n | n IN (:num)}))) <
               e)
          ==> abs (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) < e [sufficient7] by part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, hyp3 from ASM_REWRITE_TAC [REAL_ARITH `(a - x) - (a - y):real = --(x - y)`; REAL_ABS_NEG];
        qed by MATCH_MP_TAC, sufficient7, fact8;
      qed by EXISTS_TAC `N:num`, part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, given_fact, sufficient6;
      (&0 < e
       ==> (exists N.
                forall n.
                    N <= n
                    ==> abs
                        (prob p (C n) - prob p (UNIONS {C n | n IN (:num)})) <
                        e))
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs
                       (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) <
                       e) [sufficient4] by ASM_REWRITE_TAC [], part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, sufficient5;
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n.
                        N <= n
                        ==> abs
                            (prob p (C n) -
                             prob p (UNIONS {C n | n IN (:num)})) <
                            e))
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs
                       (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) <
                       e) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `e:real`)), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, sufficient4;
    qed by REWRITE_TAC [REALLIM_SEQUENTIALLY], sufficient3;
    ((forall n. C n IN prob_events p) /\ (forall n. C n SUBSET C (SUC n))
     ==> ((\n. prob p (C n)) ---> prob p (UNIONS {C n | n IN (:num)}))
         sequentially)
    ==> (exists N.
             forall n.
                 N <= n
                 ==> abs
                     (prob p (A n) - prob p (INTERS {A n | n IN (:num)})) <
                     e) [sufficient2] by ANTS_TAC, part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, first, second;
  qed by MP_TAC
    (ISPECL [`p:A prob_space`; `C:num->A->bool`]
       PROB_CONTINUITY_FROM_BELOW), part, part2, fold, fact, fact2, fact3, fact4, fact5, fact6, fact7, hyp2, sufficient2;
qed by REWRITE_TAC [REALLIM_SEQUENTIALLY], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The distribution (law / pushforward measure) of a random variable.          *)
(*                                                                            *)
(* distribution p X b = P(X IN b) for a Borel set b -- the pushforward of the  *)
(* probability measure along X.  It is a probability measure on the real Borel  *)
(* sets: nonneg, total mass 1, countably additive.  This is the "law of X"      *)
(* (Williams "Probability with Martingales" Ch 3); its restriction to the       *)
(* half-lines is the distribution function distribution_fn (CDF, expectation.ml).*)
(* ------------------------------------------------------------------------- *)

let distribution = new_definition
  `distribution (p:A prob_space) (X:A->real) (b:real->bool) =
   prob p {x | x IN prob_carrier p /\ X x IN b}`;;

(* The preimage of a Borel set under a random variable is an event. *)
let DISTRIBUTION_IN_EVENTS = Miz3_inline.prove
 (`!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:731:4:DISTRIBUTION_IN_EVENTS:0", {miz|!(p:(A)prob_space) X b. (random_variable p X /\ borel_in euclideanreal b
==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p)
proof
  let p be (A)prob_space;
  let X be A->real;
  let b be real->bool;
  assume random_variable p X /\ borel_in euclideanreal b [hyp];
  random_variable p X [part] by MESON_TAC, hyp;
  borel_in euclideanreal b [part2] by MESON_TAC, hyp;
  (borel_in euclideanreal b
   ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p)
  ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p [sufficient] by ASM_REWRITE_TAC [], part2;
qed by FIRST_ASSUM
  (fun th ->
     MP_TAC
       (SPEC `b:real->bool`
          (REWRITE_RULE [RANDOM_VARIABLE_PREIMAGE_BOREL_IN] th))), part, part2, sufficient;
|miz}));;

let DISTRIBUTION_POS = Miz3_inline.prove
 (`!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> &0 <= distribution p X b`,
  ("@binding:Probability/random_variables.ml:741:4:DISTRIBUTION_POS:0", {miz|!(p:(A)prob_space) X b. (random_variable p X /\ borel_in euclideanreal b
==> &0 <= distribution p X b)
proof
  let p be (A)prob_space;
  let X be A->real;
  let b be real->bool;
  assume random_variable p X /\ borel_in euclideanreal b [hyp];
  {x | x IN prob_carrier p /\ X x IN b} IN prob_events p [sufficient2] by MATCH_MP_TAC DISTRIBUTION_IN_EVENTS, hyp;
  &0 <= prob p {x | x IN prob_carrier p /\ X x IN b} [sufficient] by MATCH_MP_TAC PROB_POSITIVE, sufficient2;
qed by REWRITE_TAC [distribution], sufficient;
|miz}));;

let DISTRIBUTION_LE_1 = Miz3_inline.prove
 (`!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> distribution p X b <= &1`,
  ("@binding:Probability/random_variables.ml:749:4:DISTRIBUTION_LE_1:0", {miz|!(p:(A)prob_space) X b. (random_variable p X /\ borel_in euclideanreal b
==> distribution p X b <= &1)
proof
  let p be (A)prob_space;
  let X be A->real;
  let b be real->bool;
  assume random_variable p X /\ borel_in euclideanreal b [hyp];
  {x | x IN prob_carrier p /\ X x IN b} IN prob_events p [sufficient2] by MATCH_MP_TAC DISTRIBUTION_IN_EVENTS, hyp;
  prob p {x | x IN prob_carrier p /\ X x IN b} <= &1 [sufficient] by MATCH_MP_TAC PROB_LE_1, sufficient2;
qed by REWRITE_TAC [distribution], sufficient;
|miz}));;

let DISTRIBUTION_UNIV = Miz3_inline.prove
 (`!p (X:A->real). distribution p X (:real) = &1`,
  ("@binding:Probability/random_variables.ml:757:4:DISTRIBUTION_UNIV:0", {miz|!(p:(A)prob_space) X. (distribution p X (:real) = &1)
proof
  let p be (A)prob_space;
  let X be A->real;
  {x | x IN prob_carrier p} = prob_carrier p [first] by REWRITE_TAC [EXTENSION; IN_ELIM_THM];
  prob p (prob_carrier p) = &1 [second] by REWRITE_TAC [PROB_SPACE];
  prob p {x | x IN prob_carrier p} = &1 [sufficient] by SUBGOAL_THEN `{x:A | x IN prob_carrier p} = prob_carrier p`
    SUBST1_TAC, first, second;
qed by REWRITE_TAC [distribution; IN_UNIV], sufficient;
|miz}));;

let DISTRIBUTION_EMPTY = Miz3_inline.prove
 (`!p (X:A->real). distribution p X {} = &0`,
  ("@binding:Probability/random_variables.ml:763:4:DISTRIBUTION_EMPTY:0", {miz|!(p:(A)prob_space) X. (distribution p X {} = &0)
proof
  let p be (A)prob_space;
  let X be A->real;
qed by REWRITE_TAC [distribution; NOT_IN_EMPTY; EMPTY_GSPEC; PROB_EMPTY];
|miz}));;

let DISTRIBUTION_MONO = Miz3_inline.prove
 (`!p (X:A->real) b c.
     random_variable p X /\ borel_in euclideanreal b /\
     borel_in euclideanreal c /\ b SUBSET c
     ==> distribution p X b <= distribution p X c`,
  ("@binding:Probability/random_variables.ml:768:4:DISTRIBUTION_MONO:0", {miz|!(p:(A)prob_space) X b c. (random_variable p X /\
borel_in euclideanreal b /\
borel_in euclideanreal c /\
b SUBSET c
==> distribution p X b <= distribution p X c)
proof
  let p be (A)prob_space;
  let X be A->real;
  let b c be real->bool;
  assume random_variable p X /\
  borel_in euclideanreal b /\
  borel_in euclideanreal c /\
  b SUBSET c [hyp];
  {x | x IN prob_carrier p /\ X x IN b} IN prob_events p [branch]
  proof
    random_variable p X /\ borel_in euclideanreal b [sufficient3] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC DISTRIBUTION_IN_EVENTS, sufficient3;
  {x | x IN prob_carrier p /\ X x IN c} IN prob_events p [branch2]
  proof
    random_variable p X /\ borel_in euclideanreal c [sufficient4] by ASM_REWRITE_TAC [], hyp;
  qed by MATCH_MP_TAC DISTRIBUTION_IN_EVENTS, sufficient4;
  {x | x IN prob_carrier p /\ X x IN b} SUBSET
  {x | x IN prob_carrier p /\ X x IN c} [branch3] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN ASM SET_TAC []), hyp;
  {x | x IN prob_carrier p /\ X x IN b} IN prob_events p /\
  {x | x IN prob_carrier p /\ X x IN c} IN prob_events p /\
  {x | x IN prob_carrier p /\ X x IN b} SUBSET
  {x | x IN prob_carrier p /\ X x IN c} [sufficient2] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
  prob p {x | x IN prob_carrier p /\ X x IN b} <=
  prob p {x | x IN prob_carrier p /\ X x IN c} [sufficient] by MATCH_MP_TAC PROB_MONO, sufficient2;
qed by REWRITE_TAC [distribution], sufficient;
|miz}));;

(* Countable additivity: the law is a probability measure on the Borel sets. *)
let DISTRIBUTION_COUNTABLY_ADDITIVE = Miz3_inline.prove
 (`!p (X:A->real) B.
     random_variable p X /\ (!n. borel_in euclideanreal (B n)) /\
     (!i j. ~(i = j) ==> DISJOINT (B i) (B j))
     ==> ((\n. distribution p X (B n)) real_sums
          distribution p X (UNIONS {B n | n IN (:num)})) (from 0)`,
  ("@binding:Probability/random_variables.ml:780:4:DISTRIBUTION_COUNTABLY_ADDITIVE:0", {miz|!p X B. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((random_variable :(A)prob_space->(A->real)->bool)
      (p :(A)prob_space)) (X :A->real)))
   ((((/\) :bool->bool->bool)
     (((!) :(num->bool)->bool)
      (\(n :num).
       (((borel_in :(real)topology->(real->bool)->bool)
         (euclideanreal :(real)topology))
        ((B :num->real->bool) (n :num))))))
    (((!) :(num->bool)->bool)
     (\(i :num).
      (((!) :(num->bool)->bool)
       (\(j :num).
        ((((==>) :bool->bool->bool)
          (((~) :bool->bool)
           ((((=) :num->num->bool) (i :num)) (j :num))))
         (((DISJOINT :(real->bool)->(real->bool)->bool)
           ((B :num->real->bool) (i :num)))
          ((B :num->real->bool) (j :num)))))))))))
 (((((real_sums) :(num->real)->real->(num->bool)->bool)
    (\(n :num).
     ((((distribution :(A)prob_space->(A->real)->(real->bool)->real)
        (p :(A)prob_space)) (X :A->real))
      ((B :num->real->bool) (n :num)))))
   ((((distribution :(A)prob_space->(A->real)->(real->bool)->real)
      (p :(A)prob_space)) (X :A->real))
    ((UNIONS :((real->bool)->bool)->real->bool)
     ((GSPEC :((real->bool)->bool)->(real->bool)->bool)
      (\(v :real->bool).
       (((?) :(num->bool)->bool)
        (\(n :num).
         ((((SETSPEC :(real->bool)->bool->(real->bool)->bool)
            (v :real->bool))
           ((((IN) :num->(num->bool)->bool) (n :num))
            (UNIV :num->bool))) ((B :num->real->bool) (n :num))))))))))
  ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
proof
  let p be (A)prob_space;
  let X be A->real;
  let B be num->real->bool;
  assume random_variable p X /\
  (forall n. borel_in euclideanreal (B n)) /\
  (forall i j. ~(i = j) ==> DISJOINT (B i) (B j)) [hyp];
  random_variable p X [part] by MESON_TAC, hyp;
  forall n. borel_in euclideanreal (B n) [part2] by MESON_TAC, hyp;
  forall i j. ~(i = j) ==> DISJOINT (B i) (B j) [part3] by MESON_TAC, hyp;
  {x | x IN prob_carrier p /\ X x IN UNIONS {B n | n IN (:num)}} =
  UNIONS {{x | x IN prob_carrier p /\ X x IN B n} | n IN (:num)} [first] by (REWRITE_TAC [UNIONS_GSPEC; EXTENSION; IN_ELIM_THM] THEN SET_TAC []), part, part2, part3;
  (((((real_sums) :(num->real)->real->(num->bool)->bool)
     (\(n :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A))
                ((prob_carrier :(A)prob_space->A->bool)
                 (p :(A)prob_space))))
              ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
               ((B :num->real->bool) (n :num))))) (x :A)))))))))
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((UNIONS :((A->bool)->bool)->A->bool)
      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
       (\(v :A->bool).
        (((?) :(num->bool)->bool)
         (\(n :num).
          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
            ((((IN) :num->(num->bool)->bool) (n :num)) (UNIV :num->bool)))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A))
                    ((prob_carrier :(A)prob_space->A->bool)
                     (p :(A)prob_space))))
                  ((((IN) :real->(real->bool)->bool)
                    ((X :A->real) (x :A)))
                   ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
   ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [second]
  proof
    (forall n. {x | x IN prob_carrier p /\ X x IN B n} IN prob_events p) /\
    (forall i j.
         ~(i = j)
         ==> DISJOINT {x | x IN prob_carrier p /\ X x IN B i}
             {x | x IN prob_carrier p /\ X x IN B j}) [first2]
    proof
      thus forall n. {x | x IN prob_carrier p /\ X x IN B n} IN prob_events p
      proof
        let n be num;
        random_variable p X /\ borel_in euclideanreal (B n) [sufficient7] by ASM_REWRITE_TAC [], part, part2;
      qed by MATCH_MP_TAC DISTRIBUTION_IN_EVENTS, sufficient7;
      thus forall i j.
          ~(i = j)
          ==> DISJOINT {x | x IN prob_carrier p /\ X x IN B i}
              {x | x IN prob_carrier p /\ X x IN B j}
      proof
        let i j be num;
        assume ~(i = j) [hyp2];
        ~(i = j) ==> DISJOINT (B i) (B j) [fact] by SPECL [`i:num`; `j:num`], part3;
        DISJOINT (B i) (B j)
        ==> (forall x.
                 ~((x IN prob_carrier p /\ X x IN B i) /\
                   x IN prob_carrier p /\
                   X x IN B j)) [sufficient6] by (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN ASM SET_TAC []), part, part2, hyp2;
        (~(i = j) ==> DISJOINT (B i) (B j))
        ==> (forall x.
                 ~((x IN prob_carrier p /\ X x IN B i) /\
                   x IN prob_carrier p /\
                   X x IN B j)) [sufficient5] by ASM_REWRITE_TAC [], part, part2, hyp2, sufficient6;
        forall x.
            ~((x IN prob_carrier p /\ X x IN B i) /\
              x IN prob_carrier p /\
              X x IN B j) [sufficient4] by MATCH_MP_TAC, sufficient5, fact;
      qed by REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY], sufficient4;
    end;
    ((((==>) :bool->bool->bool)
      (((((real_sums) :(num->real)->real->(num->bool)->bool)
         (\(n :num).
          (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A))
                    ((prob_carrier :(A)prob_space->A->bool)
                     (p :(A)prob_space))))
                  ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
                   ((B :num->real->bool) (n :num))))) (x :A)))))))))
        (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
         ((UNIONS :((A->bool)->bool)->A->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :(num->bool)->bool)
             (\(n :num).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                ((((IN) :num->(num->bool)->bool) (n :num))
                 (UNIV :num->bool)))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        ((prob_carrier :(A)prob_space->A->bool)
                         (p :(A)prob_space))))
                      ((((IN) :real->(real->bool)->bool)
                        ((X :A->real) (x :A)))
                       ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
       ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A))
                   ((prob_carrier :(A)prob_space->A->bool)
                    (p :(A)prob_space))))
                 ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
                  ((B :num->real->bool) (n :num))))) (x :A)))))))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((prob_carrier :(A)prob_space->A->bool)
                        (p :(A)prob_space))))
                     ((((IN) :real->(real->bool)->bool)
                       ((X :A->real) (x :A)))
                      ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [second2] by REWRITE_TAC [];
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((prob_carrier :(A)prob_space->A->bool)
                        (p :(A)prob_space))))
                     ((((IN) :real->(real->bool)->bool)
                       ((X :A->real) (x :A)))
                      ((B :num->real->bool) (n :num))))) (x :A)))))))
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
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         ((prob_carrier :(A)prob_space->A->bool)
                          (p :(A)prob_space))))
                       ((((IN) :real->(real->bool)->bool)
                         ((X :A->real) (x :A)))
                        ((B :num->real->bool) (i :num))))) (x :A)))))))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        ((prob_carrier :(A)prob_space->A->bool)
                         (p :(A)prob_space))))
                      ((((IN) :real->(real->bool)->bool)
                        ((X :A->real) (x :A)))
                       ((B :num->real->bool) (j :num))))) (x :A))))))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(x :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A))
                     ((prob_carrier :(A)prob_space->A->bool)
                      (p :(A)prob_space))))
                   ((((IN) :real->(real->bool)->bool)
                     ((X :A->real) (x :A)))
                    ((B :num->real->bool) (n :num))))) (x :A)))))))))
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((UNIONS :((A->bool)->bool)->A->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :(num->bool)->bool)
              (\(n :num).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  (UNIV :num->bool)))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         ((prob_carrier :(A)prob_space->A->bool)
                          (p :(A)prob_space))))
                       ((((IN) :real->(real->bool)->bool)
                         ((X :A->real) (x :A)))
                        ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A))
                   ((prob_carrier :(A)prob_space->A->bool)
                    (p :(A)prob_space))))
                 ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
                  ((B :num->real->bool) (n :num))))) (x :A)))))))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((prob_carrier :(A)prob_space->A->bool)
                        (p :(A)prob_space))))
                     ((((IN) :real->(real->bool)->bool)
                       ((X :A->real) (x :A)))
                      ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [sufficient3] by ANTS_TAC, part, part2, part3, first2, second2;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((IN) :(A->bool)->((A->bool)->bool)->bool)
              ((\(n :num).
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         ((prob_carrier :(A)prob_space->A->bool)
                          (p :(A)prob_space))))
                       ((((IN) :real->(real->bool)->bool)
                         ((X :A->real) (x :A)))
                        ((B :num->real->bool) (n :num))))) (x :A)))))))
               (n :num)))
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
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           ((prob_carrier :(A)prob_space->A->bool)
                            (p :(A)prob_space))))
                         ((((IN) :real->(real->bool)->bool)
                           ((X :A->real) (x :A)))
                          ((B :num->real->bool) (n :num))))) (x :A)))))))
                 (i :num)))
               ((\(n :num).
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(x :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          ((prob_carrier :(A)prob_space->A->bool)
                           (p :(A)prob_space))))
                        ((((IN) :real->(real->bool)->bool)
                          ((X :A->real) (x :A)))
                         ((B :num->real->bool) (n :num))))) (x :A)))))))
                (j :num))))))))))
       (((((real_sums) :(num->real)->real->(num->bool)->bool)
          (\(n :num).
           (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
            ((\(n :num).
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((prob_carrier :(A)prob_space->A->bool)
                        (p :(A)prob_space))))
                     ((((IN) :real->(real->bool)->bool)
                       ((X :A->real) (x :A)))
                      ((B :num->real->bool) (n :num))))) (x :A)))))))
             (n :num)))))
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
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           ((prob_carrier :(A)prob_space->A->bool)
                            (p :(A)prob_space))))
                         ((((IN) :real->(real->bool)->bool)
                           ((X :A->real) (x :A)))
                          ((B :num->real->bool) (n :num))))) (x :A)))))))
                 (n :num))))))))))
        ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))))
     (((((real_sums) :(num->real)->real->(num->bool)->bool)
        (\(n :num).
         (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A))
                   ((prob_carrier :(A)prob_space->A->bool)
                    (p :(A)prob_space))))
                 ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
                  ((B :num->real->bool) (n :num))))) (x :A)))))))))
       (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
        ((UNIONS :((A->bool)->bool)->A->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :(num->bool)->bool)
            (\(n :num).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
               ((((IN) :num->(num->bool)->bool) (n :num))
                (UNIV :num->bool)))
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       ((prob_carrier :(A)prob_space->A->bool)
                        (p :(A)prob_space))))
                     ((((IN) :real->(real->bool)->bool)
                       ((X :A->real) (x :A)))
                      ((B :num->real->bool) (n :num))))) (x :A))))))))))))))
      ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num))))) [sufficient2] by BETA_TAC, part, part2, part3, sufficient3;
  qed by MP_TAC
    (ISPECL
       [`p:A prob_space`;
       `\n:num. {x:A | x IN prob_carrier p /\ X x IN (B:num->real->bool) n}`]
       PROB_COUNTABLY_ADDITIVE), part, part2, part3, sufficient2;
  (((((real_sums) :(num->real)->real->(num->bool)->bool)
     (\(n :num).
      (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A))
                ((prob_carrier :(A)prob_space->A->bool)
                 (p :(A)prob_space))))
              ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
               ((B :num->real->bool) (n :num))))) (x :A)))))))))
    (((prob :(A)prob_space->(A->bool)->real) (p :(A)prob_space))
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(x :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           ((((/\) :bool->bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A))
              ((prob_carrier :(A)prob_space->A->bool) (p :(A)prob_space))))
            ((((IN) :real->(real->bool)->bool) ((X :A->real) (x :A)))
             ((UNIONS :((real->bool)->bool)->real->bool)
              ((GSPEC :((real->bool)->bool)->(real->bool)->bool)
               (\(v :real->bool).
                (((?) :(num->bool)->bool)
                 (\(n :num).
                  ((((SETSPEC :(real->bool)->bool->(real->bool)->bool)
                     (v :real->bool))
                    ((((IN) :num->(num->bool)->bool) (n :num))
                     (UNIV :num->bool))) ((B :num->real->bool) (n :num)))))))))))
          (x :A))))))))
   ((from :num->num->bool) ((NUMERAL :num->num) (_0 :num)))) [sufficient] by SUBGOAL_THEN
    `{x:A | x IN prob_carrier p /\ X x IN UNIONS {(B:num->real->bool) n | n IN (:num)}} =
       UNIONS {{x:A | x IN prob_carrier p /\ X x IN B n} | n IN (:num)}`
    SUBST1_TAC, part, part2, part3, first, second;
qed by REWRITE_TAC [distribution], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Joint distribution function of a pair of random variables.                  *)
(* joint_distribution_fn p X Y a b = P(X <= a, Y <= b).                        *)
(* ------------------------------------------------------------------------- *)

(* The rectangle preimage {X <= a, Y <= b} is an event. *)
let JOINT_RECTANGLE_IN_EVENTS = Miz3_inline.prove
 (`!p (X:A->real) Y a b.
     random_variable p X /\ random_variable p Y
     ==> {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b} IN prob_events p`,
  ("@binding:Probability/random_variables.ml:810:4:JOINT_RECTANGLE_IN_EVENTS:0", {miz|!(p :(A)prob_space) X Y a b.
    random_variable (p :(A)prob_space) X /\
    random_variable (p :(A)prob_space) Y
    ==> {w | w IN prob_carrier (p :(A)prob_space) /\
             real_le (X w) a /\
             real_le (Y w) b} IN
        prob_events (p :(A)prob_space) [1]
proof
  !X Y a b (p :(A)prob_space).
      random_variable (p :(A)prob_space) Y
      ==> random_variable (p :(A)prob_space) X
      ==> {w | w IN prob_carrier (p :(A)prob_space) /\
               real_le (X w) a /\
               real_le (Y w) b} IN
          prob_events (p :(A)prob_space) [2]
  proof
    let X Y be A->real;
    let a b be real;
    let p be (A)prob_space;
    assume random_variable p Y [3];
    assume random_variable p X [4];
    !x.
    (x IN prob_carrier p /\ real_le (X x) a /\ real_le (Y x) b) =
    ((x IN prob_carrier p /\ real_le (X x) a) /\
    x IN prob_carrier p /\
    real_le (Y x) b) [5] by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    {w | w IN prob_carrier p /\ real_le (X w) a /\ real_le (Y w) b} =
    {w | w IN prob_carrier p /\ real_le (X w) a} INTER
    {w | w IN prob_carrier p /\ real_le (Y w) b} [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_ELIM_THM]),4,3,5;
    (!a. {x | x IN prob_carrier p /\ real_le (X x) a} IN prob_events p)
    ==> (!a. {x | x IN prob_carrier p /\ real_le (Y x) a} IN prob_events p)
    ==> {w | w IN prob_carrier p /\ real_le (X w) a} IN prob_events p [7]
      from MESON_TAC [];
    random_variable p X
    ==> random_variable p Y
    ==> {w | w IN prob_carrier p /\ real_le (X w) a} IN prob_events p [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [random_variable]),7;
    {w | w IN prob_carrier p /\ real_le (X w) a} IN prob_events p [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  (fun th -> then_ (MP_TAC th) (FIRST_X_ASSUM (fun th2 -> MP_TAC th2)))),4,3,8;
    (!a. {x | x IN prob_carrier p /\ real_le (X x) a} IN prob_events p)
    ==> (!a. {x | x IN prob_carrier p /\ real_le (Y x) a} IN prob_events p)
    ==> {w | w IN prob_carrier p /\ real_le (Y w) b} IN prob_events p [10]
      from MESON_TAC [];
    random_variable p X
    ==> random_variable p Y
    ==> {w | w IN prob_carrier p /\ real_le (Y w) b} IN prob_events p [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [random_variable]),10;
    {w | w IN prob_carrier p /\ real_le (Y w) b} IN prob_events p [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  (fun th -> then_ (MP_TAC th) (FIRST_X_ASSUM (fun th2 -> MP_TAC th2)))),4,3,11;
    {w | w IN prob_carrier p /\ real_le (X w) a} IN prob_events p /\
    {w | w IN prob_carrier p /\ real_le (Y w) b} IN prob_events p [13]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,9,12;
    {w | w IN prob_carrier p /\ real_le (X w) a} INTER
    {w | w IN prob_carrier p /\ real_le (Y w) b} IN
    prob_events p [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),4,3,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{w:A | w IN prob_carrier p /\\ X w <= a /\\ Y w <= b} =\n    {w | w IN prob_carrier p /\\ X w <= a} INTER\n    {w | w IN prob_carrier p /\\ Y w <= b}")
  SUBST1_TAC),4,3,6,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let joint_distribution_fn = new_definition
  `joint_distribution_fn (p:A prob_space) (X:A->real) (Y:A->real)
                         (a:real) (b:real) =
   prob p {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b}`;;

(* Symmetry of the joint distribution function. *)
let JOINT_DISTRIBUTION_SYM = Miz3_inline.prove
 (`!p (X:A->real) Y a b.
     joint_distribution_fn p X Y a b = joint_distribution_fn p Y X b a`,
  ("@binding:Probability/random_variables.ml:833:4:JOINT_DISTRIBUTION_SYM:0", {miz|!(p:(A)prob_space) X Y a b. (joint_distribution_fn p X Y a b = joint_distribution_fn p Y X b a)
proof
  let p be (A)prob_space;
  let X Y be A->real;
  let a b be real;
  {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b} =
  {w | w IN prob_carrier p /\ Y w <= b /\ X w <= a} [sufficient2] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN MESON_TAC []);
  prob p {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b} =
  prob p {w | w IN prob_carrier p /\ Y w <= b /\ X w <= a} [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [joint_distribution_fn], sufficient;
|miz}));;

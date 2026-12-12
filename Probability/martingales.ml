(* ========================================================================= *)
(* Martingale theory: sub-sigma-algebras, filtrations, stopping times,       *)
(* optional stopping, and Doob's maximal inequality.                         *)
(*                                                                           *)
(* Follows Williams "Probability with Martingales" Chapters 8-10.            *)
(* Includes sub-sigma-algebras, conditional expectation for simple RVs,      *)
(* filtrations, simple_martingale definitions, Doob's optional stopping theorem     *)
(* (Fair Games Theorem), simple_submartingale inequalities, and Doob's maximal      *)
(* inequality (both bounded and general versions).                           *)
(* ========================================================================= *)

needs "Probability/expectation.ml";;

(* ========================================================================= *)
(* Sub-sigma-algebras and Conditional Expectation                            *)
(* Following Williams Chapters 8-9                                           *)
(* ========================================================================= *)

(* A sub-sigma-algebra G of a probability space p is a sigma-algebra that
   is contained in the event algebra and has the same carrier *)
let sub_sigma_algebra = new_definition
  `sub_sigma_algebra (p:A prob_space) (G:(A->bool)->bool) <=>
   sigma_algebra G /\
   G SUBSET prob_events p /\
   UNIONS G = prob_carrier p`;;



let SUB_SIGMA_ALGEBRA_CARRIER_IN = Miz3_inline.prove
 (`!p:A prob_space G.
     sub_sigma_algebra p G ==> prob_carrier p IN G`,
  ("@binding:Probability/martingales.ml:29:4:SUB_SIGMA_ALGEBRA_CARRIER_IN:0", {miz|!(p:(A)prob_space) G. (sub_sigma_algebra p G ==> prob_carrier p IN G) by MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_CARRIER];
|miz}));;



(* Sub-sigma-algebra events are prob events *)
let SUB_SIGMA_ALGEBRA_IN_EVENTS = Miz3_inline.prove
 (`!p:A prob_space G a.
     sub_sigma_algebra p G /\ a IN G ==> a IN prob_events p`,
  ("@binding:Probability/martingales.ml:37:4:SUB_SIGMA_ALGEBRA_IN_EVENTS:0", {miz|!(p:(A)prob_space) G a. (sub_sigma_algebra p G /\ a IN G ==> a IN prob_events p) by (REWRITE_TAC [sub_sigma_algebra] THEN SET_TAC []);
|miz}));;

(* G-measurability: X is measurable w.r.t. a sub-sigma-algebra G *)
let measurable_wrt = new_definition
  `measurable_wrt (p:A prob_space) (G:(A->bool)->bool) (X:A->real) <=>
   !v. {x | x IN prob_carrier p /\ X x <= v} IN G`;;

(* G-measurable implies random_variable *)
let MEASURABLE_WRT_IMP_RV = Miz3_inline.prove
 (`!p:A prob_space G X.
     sub_sigma_algebra p G /\ measurable_wrt p G X
     ==> random_variable p X`,
  ("@binding:Probability/martingales.ml:48:4:MEASURABLE_WRT_IMP_RV:0", {miz|!(p:(A)prob_space) G X. (sub_sigma_algebra p G /\ measurable_wrt p G X ==> random_variable p X) by (REWRITE_TAC [measurable_wrt; random_variable; sub_sigma_algebra] THEN SET_TAC []);
|miz}));;

(* random_variable iff measurable w.r.t. full event algebra *)
let MEASURABLE_WRT_EVENTS = Miz3_inline.prove
 (`!p:A prob_space X.
     measurable_wrt p (prob_events p) X <=> random_variable p X`,
  ("@binding:Probability/martingales.ml:56:4:MEASURABLE_WRT_EVENTS:0", {miz|!(p:(A)prob_space) X. (measurable_wrt p (prob_events p) X <=> random_variable p X) by REWRITE_TAC [measurable_wrt; random_variable];
|miz}));;

(* Constant is measurable w.r.t. any sub-sigma-algebra *)
let MEASURABLE_WRT_CONST = Miz3_inline.prove
 (`!p:A prob_space G c.
     sub_sigma_algebra p G ==> measurable_wrt p G (\x. c)`,
  ("@binding:Probability/martingales.ml:62:4:MEASURABLE_WRT_CONST:0", {miz|!(p :(A)prob_space) G c.
    sub_sigma_algebra (p :(A)prob_space) G
    ==> measurable_wrt (p :(A)prob_space) G (\x. c) [1]
proof
  let p be (A)prob_space;
  let G be (A->bool)->bool;
  let c be real;
  assume sub_sigma_algebra p G [2];
  !v. {x | x IN prob_carrier p /\ real_le c v} IN G [3]
  proof
    let v be real;
    real_le c v ==> {x | x IN prob_carrier p /\ real_le c v} IN G [4]
    proof
      assume real_le c v [5];
      !x. (x IN prob_carrier p /\ real_le c v) = (x IN prob_carrier p) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),2,5;
      {x | x IN prob_carrier p /\ real_le c v} = prob_carrier p [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),2,5,6;
      prob_carrier p IN G [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_CARRIER]),2,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "{x:A | x IN prob_carrier p /\\ c <= v} = prob_carrier p")
  SUBST1_TAC),2,5,7,8;
    ~real_le c v ==> {x | x IN prob_carrier p /\ real_le c v} IN G [9]
    proof
      assume ~real_le c v [10];
      !x. ~(x IN prob_carrier p /\ real_le c v) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),2,10;
      {x | x IN prob_carrier p /\ real_le c v} = {} [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]),2,10,11;
      {} IN G [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_EMPTY]),2,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "{x:A | x IN prob_carrier p /\\ c <= v} = {}")
  SUBST1_TAC),2,10,12,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "c <= v")),2,4,9;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [measurable_wrt]),2,3;
|miz}));;


(* G-measurable simple RV: simple_rv w.r.t. sub-sigma-algebra *)
let simple_rv_wrt = new_definition
  `simple_rv_wrt (p:A prob_space) (G:(A->bool)->bool) (X:A->real) <=>
   measurable_wrt p G X /\
   FINITE {X x | x IN prob_carrier p}`;;


(* simple_rv_wrt implies simple_rv *)
let SIMPLE_RV_WRT_IMP_SIMPLE_RV = Miz3_inline.prove
 (`!p:A prob_space G X.
     sub_sigma_algebra p G /\ simple_rv_wrt p G X ==> simple_rv p X`,
  ("@binding:Probability/martingales.ml:86:4:SIMPLE_RV_WRT_IMP_SIMPLE_RV:0", {miz|!(p:(A)prob_space) G X. (sub_sigma_algebra p G /\ simple_rv_wrt p G X ==> simple_rv p X) by (REWRITE_TAC [simple_rv_wrt; simple_rv] THEN MESON_TAC [MEASURABLE_WRT_IMP_RV]);
|miz}));;

(* Sub-sigma-algebra closure under inter and union *)
let SUB_SIGMA_ALGEBRA_INTER = Miz3_inline.prove
 (`!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a INTER b IN G`,
  ("@binding:Probability/martingales.ml:93:4:SUB_SIGMA_ALGEBRA_INTER:0", {miz|!(p:(A)prob_space) G a b. (sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a INTER b IN G) by MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_INTER];
|miz}));;

let SUB_SIGMA_ALGEBRA_UNION = Miz3_inline.prove
 (`!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a UNION b IN G`,
  ("@binding:Probability/martingales.ml:98:4:SUB_SIGMA_ALGEBRA_UNION:0", {miz|!(p:(A)prob_space) G a b. (sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a UNION b IN G) by MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_UNION];
|miz}));;

let SUB_SIGMA_ALGEBRA_DIFF = Miz3_inline.prove
 (`!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a DIFF b IN G`,
  ("@binding:Probability/martingales.ml:103:4:SUB_SIGMA_ALGEBRA_DIFF:0", {miz|!(p:(A)prob_space) G a b. (sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a DIFF b IN G) by MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_DIFF];
|miz}));;

let SUB_SIGMA_ALGEBRA_COMPL = Miz3_inline.prove
 (`!p:A prob_space G a.
     sub_sigma_algebra p G /\ a IN G ==> (prob_carrier p DIFF a) IN G`,
  ("@binding:Probability/martingales.ml:108:4:SUB_SIGMA_ALGEBRA_COMPL:0", {miz|!(p:(A)prob_space) G a. (sub_sigma_algebra p G /\ a IN G ==> prob_carrier p DIFF a IN G)
proof
  let p be (A)prob_space;
  let G be (A->bool)->bool;
  let a be A->bool;
  assume sub_sigma_algebra p G /\ a IN G [hyp];
  prob_carrier p = UNIONS G [first] by ASM_MESON_TAC [sub_sigma_algebra], hyp;
  UNIONS G DIFF a IN G [second] by ASM_MESON_TAC [sub_sigma_algebra; SIGMA_ALGEBRA_COMPL], hyp;
qed by SUBGOAL_THEN `prob_carrier (p:A prob_space) = UNIONS G`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ========================================================================= *)
(* Filtrations and Martingales                                               *)
(* ========================================================================= *)

(* A filtration is an increasing sequence of sub-sigma-algebras *)
let filtration = new_definition
  `filtration (p:A prob_space) (FF:num->(A->bool)->bool) <=>
   (!n. sub_sigma_algebra p (FF n)) /\
   (!m n. m <= n ==> FF m SUBSET FF n)`;;

(* A process X is adapted to a filtration FF if X_n is FF_n-measurable *)
let adapted = new_definition
  `adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   !n. measurable_wrt p (FF n) (X n)`;;

(* A process X is a simple adapted process *)
let simple_adapted = new_definition
  `simple_adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   adapted p FF X /\
   (!n. FINITE {X n x | x IN prob_carrier p})`;;

(* Natural filtration generated by a sequence of random variables *)
let natural_filtration = new_definition
  `natural_filtration (p:A prob_space) (X:num->A->real) (n:num) =
   sigma_generated (prob_carrier p)
     (UNIONS (IMAGE (\k. {{x | x IN prob_carrier p /\ X k x <= v} | v IN (:real)}) (0..n)))`;;

(* A simple_martingale w.r.t. filtration FF *)
let simple_martingale = new_definition
  `simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
         simple_expectation p (\x. X n x * indicator_fn a x))`;;

(* A simple_submartingale w.r.t. filtration FF *)
let simple_submartingale = new_definition
  `simple_submartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
         simple_expectation p (\x. X (SUC n) x * indicator_fn a x))`;;

(* A simple_supermartingale w.r.t. filtration FF *)
let simple_supermartingale = new_definition
  `simple_supermartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) <=
         simple_expectation p (\x. X n x * indicator_fn a x))`;;

(* Every simple_martingale is both a sub- and super-simple_martingale *)
let SIMPLE_MARTINGALE_IMP_SUBMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_martingale p FF X ==> simple_submartingale p FF X`,
  ("@binding:Probability/martingales.ml:174:4:SIMPLE_MARTINGALE_IMP_SUBMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X ==> simple_submartingale p FF X) by (REWRITE_TAC [simple_martingale; simple_submartingale] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

let SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_martingale p FF X ==> simple_supermartingale p FF X`,
  ("@binding:Probability/martingales.ml:180:4:SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X ==> simple_supermartingale p FF X) by (REWRITE_TAC [simple_martingale; simple_supermartingale] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

(* X is a simple_martingale iff it is both sub- and super-simple_martingale *)
let SIMPLE_MARTINGALE_SUB_SUPER = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_martingale p FF X <=>
     simple_submartingale p FF X /\ simple_supermartingale p FF X`,
  ("@binding:Probability/martingales.ml:187:4:SIMPLE_MARTINGALE_SUB_SUPER:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X <=>
simple_submartingale p FF X /\ simple_supermartingale p FF X)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  simple_martingale p FF X
  ==> simple_submartingale p FF X /\ simple_supermartingale p FF X [forward] by MESON_TAC
    [SIMPLE_MARTINGALE_IMP_SUBMARTINGALE;
    SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE];
  simple_submartingale p FF X /\ simple_supermartingale p FF X
  ==> simple_martingale p FF X [backward] by (REWRITE_TAC [simple_submartingale; simple_supermartingale; simple_martingale] THEN MESON_TAC [REAL_LE_ANTISYM]);
qed by EQ_TAC, forward, backward;
|miz}));;


let FILTRATION_MONO = Miz3_inline.prove
 (`!p:A prob_space FF m n.
     filtration p FF /\ m <= n ==> FF m SUBSET FF n`,
  ("@binding:Probability/martingales.ml:197:4:FILTRATION_MONO:0", {miz|!(p:(A)prob_space) FF m n. (filtration p FF /\ m <= n ==> FF m SUBSET FF n) by SIMP_TAC [filtration];
|miz}));;

(* Constant sequence is a simple_martingale *)
let SIMPLE_MARTINGALE_CONST = Miz3_inline.prove
 (`!p:A prob_space FF c.
     filtration p FF
     ==> simple_martingale p FF (\n x. c)`,
  ("@binding:Probability/martingales.ml:203:4:SIMPLE_MARTINGALE_CONST:0", {miz|!(p:(A)prob_space) FF c. (filtration p FF ==> simple_martingale p FF (\n x. c))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let c be real;
  assume filtration p FF [hyp];
  simple_adapted p FF (\n x. c) /\ simple_rv p (\x. c) [sufficient2]
  proof
    thus simple_adapted p FF (\n x. c)
    proof
      (forall n. measurable_wrt p (FF n) (\x. c)) /\
      FINITE {c | x | x IN prob_carrier p} [sufficient3]
      proof
        thus forall n. measurable_wrt p (FF n) (\x. c)
        proof
          let n be num;
          sub_sigma_algebra p (FF n) [sufficient5] by ASM_MESON_TAC [filtration], hyp;
        qed by MATCH_MP_TAC MEASURABLE_WRT_CONST, sufficient5;
        thus FINITE {c | x | x IN prob_carrier p}
        proof
          {c | x | x IN prob_carrier p} SUBSET {c} [sufficient4] by SET_TAC [], hyp;
        qed by SUBGOAL_THEN
          `{(c:real) | x | x IN prob_carrier (p:A prob_space)} SUBSET {c}`
          (fun th -> MESON_TAC [th; FINITE_SUBSET; FINITE_SING]), hyp, sufficient4;
      end;
    qed by REWRITE_TAC [simple_adapted; adapted], sufficient3;
    thus simple_rv p (\x. c) by REWRITE_TAC [SIMPLE_RV_CONST];
  end;
  filtration p FF /\ simple_adapted p FF (\n x. c) /\ simple_rv p (\x. c) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [simple_martingale], sufficient;
|miz}));;


(* Stopping time definition *)
let stopping_time = new_definition
  `stopping_time (p:A prob_space) (FF:num->(A->bool)->bool) (tau:A->num) <=>
   !n. {x | x IN prob_carrier p /\ tau x <= n} IN FF n`;;

(* Bounded stopping time *)
let bounded_stopping_time = new_definition
  `bounded_stopping_time (p:A prob_space) (FF:num->(A->bool)->bool) (tau:A->num) (N:num) <=>
   stopping_time p FF tau /\
   (!x. x IN prob_carrier p ==> tau x <= N)`;;

(* E[X_n] = E[X_0] for martingales *)
let SIMPLE_MARTINGALE_EXPECTATION_CONST = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_martingale p FF X
     ==> !n. simple_expectation p (X n) = simple_expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:232:4:SIMPLE_MARTINGALE_EXPECTATION_CONST:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X
==> (forall n. simple_expectation p (X n) = simple_expectation p (X 0)))
proof
  forall (p :(A)prob_space) FF X.
      filtration (p :(A)prob_space) FF /\
      simple_adapted (p :(A)prob_space) FF X /\
      (forall n. simple_rv (p :(A)prob_space) (X n)) /\
      (forall n a.
           a IN FF n
           ==> simple_expectation (p :(A)prob_space)
               (\x. X (SUC n) x * indicator_fn a x) =
               simple_expectation (p :(A)prob_space)
               (\x. X n x * indicator_fn a x))
      ==> (forall n.
               simple_expectation (p :(A)prob_space) (X n) =
               simple_expectation (p :(A)prob_space) (X 0)) [sufficient]
  proof
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let X be num->A->real;
    assume filtration p FF /\
    simple_adapted p FF X /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
             simple_expectation p (\x. X n x * indicator_fn a x)) [hyp];
    simple_expectation p (X 0) = simple_expectation p (X 0) [base] by REWRITE_TAC [];
    now [step]
      let n be num;
      assume simple_expectation p (X n) = simple_expectation p (X 0) [hyp2];
      thus simple_expectation p (X (SUC n)) = simple_expectation p (X 0)
      proof
        prob_carrier p IN FF n [fact] by ASM_MESON_TAC [filtration; SUB_SIGMA_ALGEBRA_CARRIER_IN], hyp, hyp2;
        simple_expectation p
        (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) =
        simple_expectation p (\x. X n x * indicator_fn (prob_carrier p) x) [sufficient3] by ASM_SIMP_TAC [], hyp, hyp2, fact;
        simple_expectation p (X (SUC n)) = simple_expectation p (X n) [sufficient2] by ONCE_REWRITE_TAC [GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER], sufficient3;
      qed by SUBGOAL_THEN
        `simple_expectation p ((X:num->A->real) (SUC n)) =
           simple_expectation p (X n)`
        (fun th -> ASM_REWRITE_TAC [th]), hyp, hyp2, sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [simple_martingale], sufficient;
|miz}));;

(* E[X_n] <= E[X_{n+1}] for submartingales *)
let SIMPLE_SUBMARTINGALE_EXPECTATION_MONO = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_submartingale p FF X
     ==> !n. simple_expectation p (X n) <= simple_expectation p (X (SUC n))`,
  ("@binding:Probability/martingales.ml:247:4:SIMPLE_SUBMARTINGALE_EXPECTATION_MONO:0", {miz|!(p:(A)prob_space) FF X. (simple_submartingale p FF X
==> (forall n.
         simple_expectation p (X n) <= simple_expectation p (X (SUC n))))
proof
  forall (p :(A)prob_space) FF X.
      filtration (p :(A)prob_space) FF /\
      simple_adapted (p :(A)prob_space) FF X /\
      (forall n. simple_rv (p :(A)prob_space) (X n)) /\
      (forall n a.
           a IN FF n
           ==> simple_expectation (p :(A)prob_space)
               (\x. X n x * indicator_fn a x) <=
               simple_expectation (p :(A)prob_space)
               (\x. X (SUC n) x * indicator_fn a x))
      ==> (forall n.
               simple_expectation (p :(A)prob_space) (X n) <=
               simple_expectation (p :(A)prob_space) (X (SUC n))) [sufficient]
  proof
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let X be num->A->real;
    assume filtration p FF /\
    simple_adapted p FF X /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
             simple_expectation p (\x. X (SUC n) x * indicator_fn a x)) [hyp];
    let n be num;
    prob_carrier p IN FF n [fact] by ASM_MESON_TAC [filtration; SUB_SIGMA_ALGEBRA_CARRIER_IN], hyp;
    simple_expectation p (\x. X n x * indicator_fn (prob_carrier p) x) <=
    simple_expectation p
    (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) [sufficient2] by ASM_SIMP_TAC [], hyp, fact;
  qed by ONCE_REWRITE_TAC [GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER], sufficient2;
qed by REWRITE_TAC [simple_submartingale], sufficient;
|miz}));;

(* E[X_{n+1}] <= E[X_n] for supermartingales *)
let SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_supermartingale p FF X
     ==> !n. simple_expectation p (X (SUC n)) <= simple_expectation p (X n)`,
  ("@binding:Probability/martingales.ml:259:4:SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO:0", {miz|!(p:(A)prob_space) FF X. (simple_supermartingale p FF X
==> (forall n.
         simple_expectation p (X (SUC n)) <= simple_expectation p (X n)))
proof
  forall (p :(A)prob_space) FF X.
      filtration (p :(A)prob_space) FF /\
      simple_adapted (p :(A)prob_space) FF X /\
      (forall n. simple_rv (p :(A)prob_space) (X n)) /\
      (forall n a.
           a IN FF n
           ==> simple_expectation (p :(A)prob_space)
               (\x. X (SUC n) x * indicator_fn a x) <=
               simple_expectation (p :(A)prob_space)
               (\x. X n x * indicator_fn a x))
      ==> (forall n.
               simple_expectation (p :(A)prob_space) (X (SUC n)) <=
               simple_expectation (p :(A)prob_space) (X n)) [sufficient]
  proof
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let X be num->A->real;
    assume filtration p FF /\
    simple_adapted p FF X /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) <=
             simple_expectation p (\x. X n x * indicator_fn a x)) [hyp];
    let n be num;
    prob_carrier p IN FF n [fact] by ASM_MESON_TAC [filtration; SUB_SIGMA_ALGEBRA_CARRIER_IN], hyp;
    simple_expectation p
    (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) <=
    simple_expectation p (\x. X n x * indicator_fn (prob_carrier p) x) [sufficient2] by ASM_SIMP_TAC [], hyp, fact;
  qed by ONCE_REWRITE_TAC [GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER], sufficient2;
qed by REWRITE_TAC [simple_supermartingale], sufficient;
|miz}));;

(* E[X_0] <= E[X_n] for submartingales (by induction) *)
let SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_submartingale p FF X
     ==> !m n. m <= n ==> simple_expectation p (X m) <= simple_expectation p (X n)`,
  ("@binding:Probability/martingales.ml:271:4:SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING:0", {miz|!(p:(A)prob_space) FF X. (simple_submartingale p FF X
==> (forall m n.
         m <= n
         ==> simple_expectation p (X m) <= simple_expectation p (X n)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  assume simple_submartingale p FF X [hyp];
  let m n be num;
  assume m <= n [hyp2];
  exists k. n = m + k [first]
  proof
    take n - m;
  qed by ASM_ARITH_TAC, hyp2;
  now [second]
    let k be num;
    assume n = m + k [hyp3];
    thus simple_expectation p (X m) <= simple_expectation p (X n)
    proof
      simple_expectation p (X m) <= simple_expectation p (X (m + 0)) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
      now [step]
        let j be num;
        assume simple_expectation p (X m) <= simple_expectation p (X (m + j)) [hyp4];
        thus simple_expectation p (X m) <= simple_expectation p (X (m + SUC j))
        proof
          exists y.
              simple_expectation p (X m) <= y /\
              y <= simple_expectation p (X (SUC (m + j))) [sufficient4]
          proof
            take simple_expectation p (X (m + j));
            thus simple_expectation p (X m) <= simple_expectation p (X (m + j)) by ASM_REWRITE_TAC [], hyp4;
            thus simple_expectation p (X (m + j)) <=
            simple_expectation p (X (SUC (m + j)))
            proof
              simple_expectation p (X (m + j)) <=
              simple_expectation p (X (SUC (m + j)))
              ==> simple_expectation p (X (m + j)) <=
                  simple_expectation p (X (SUC (m + j))) [sufficient5] by SIMP_TAC [];
            qed by MP_TAC
              (SPEC `m + j:num`
                 (MATCH_MP SIMPLE_SUBMARTINGALE_EXPECTATION_MONO
                    (ASSUME
                       `simple_submartingale (p:A prob_space) FF (X:num->A->real)`))), hyp, hyp2, hyp3, hyp4, sufficient5;
          end;
          simple_expectation p (X m) <= simple_expectation p (X (SUC (m + j))) [sufficient3] by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
        qed by REWRITE_TAC [ADD_CLAUSES], sufficient3;
      end;
      forall j.
          simple_expectation p (X m) <= simple_expectation p (X (m + j)) [sufficient2] by INDUCT_TAC, base, step;
      simple_expectation p (X m) <= simple_expectation p (X (m + k)) [sufficient] by SPEC_TAC (`k:num`, `j:num`), hyp, hyp2, hyp3, sufficient2;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient;
  end;
qed by SUBGOAL_THEN `?k. n = m + k:num` CHOOSE_TAC, hyp, hyp2, first, second;
|miz}));;

(* E[X_n] <= E[X_0] for supermartingales (by induction) *)
let SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_supermartingale p FF X
     ==> !m n. m <= n ==> simple_expectation p (X n) <= simple_expectation p (X m)`,
  ("@binding:Probability/martingales.ml:291:4:SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING:0", {miz|!(p:(A)prob_space) FF X. (simple_supermartingale p FF X
==> (forall m n.
         m <= n
         ==> simple_expectation p (X n) <= simple_expectation p (X m)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  assume simple_supermartingale p FF X [hyp];
  let m n be num;
  assume m <= n [hyp2];
  exists k. n = m + k [first]
  proof
    take n - m;
  qed by ASM_ARITH_TAC, hyp2;
  now [second]
    let k be num;
    assume n = m + k [hyp3];
    thus simple_expectation p (X n) <= simple_expectation p (X m)
    proof
      simple_expectation p (X (m + 0)) <= simple_expectation p (X m) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC), hyp, hyp2, hyp3;
      now [step]
        let j be num;
        assume simple_expectation p (X (m + j)) <= simple_expectation p (X m) [hyp4];
        thus simple_expectation p (X (m + SUC j)) <= simple_expectation p (X m)
        proof
          exists y.
              simple_expectation p (X (SUC (m + j))) <= y /\
              y <= simple_expectation p (X m) [sufficient4]
          proof
            take simple_expectation p (X (m + j));
            thus simple_expectation p (X (SUC (m + j))) <=
            simple_expectation p (X (m + j))
            proof
              simple_expectation p (X (SUC (m + j))) <=
              simple_expectation p (X (m + j))
              ==> simple_expectation p (X (SUC (m + j))) <=
                  simple_expectation p (X (m + j)) [sufficient5] by SIMP_TAC [];
            qed by MP_TAC
              (SPEC `m + j:num`
                 (MATCH_MP SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO
                    (ASSUME
                       `simple_supermartingale (p:A prob_space) FF (X:num->A->real)`))), hyp, hyp2, hyp3, hyp4, sufficient5;
            thus simple_expectation p (X (m + j)) <= simple_expectation p (X m) by ASM_REWRITE_TAC [], hyp4;
          end;
          simple_expectation p (X (SUC (m + j))) <= simple_expectation p (X m) [sufficient3] by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
        qed by REWRITE_TAC [ADD_CLAUSES], sufficient3;
      end;
      forall j.
          simple_expectation p (X (m + j)) <= simple_expectation p (X m) [sufficient2] by INDUCT_TAC, base, step;
      simple_expectation p (X (m + k)) <= simple_expectation p (X m) [sufficient] by SPEC_TAC (`k:num`, `j:num`), hyp, hyp2, hyp3, sufficient2;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient;
  end;
qed by SUBGOAL_THEN `?k. n = m + k:num` CHOOSE_TAC, hyp, hyp2, first, second;
|miz}));;

(* ========================================================================= *)
(* Conditional Expectation for Simple RVs                                    *)
(* ========================================================================= *)

(* Conditional expectation of X given sub-sigma-algebra G:
   The unique G-measurable simple RV Y such that for all A in G,
   E[Y * 1_A] = E[X * 1_A].
   We define it constructively for simple RVs. *)

(* First: a key property - simple_martingale condition restated *)
let SIMPLE_MARTINGALE_COND_EXP = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_martingale p FF X
     ==> !n a. a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
             simple_expectation p (\x. X n x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:320:4:SIMPLE_MARTINGALE_COND_EXP:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X
==> (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
             simple_expectation p (\x. X n x * indicator_fn a x))) by (REWRITE_TAC [simple_martingale] THEN MESON_TAC []);
|miz}));;

(* Martingale transform: if X is a simple_martingale and H is predictable & bounded,
   then (H . X)_n = sum_{i=0}^{n-1} H_i * (X_{i+1} - X_i) is a simple_martingale.
   For simple setup, we define the transform directly. *)

(* Martingale transform definition *)
let martingale_transform = new_definition
  `martingale_transform (H:num->A->real) (X:num->A->real) (n:num) (x:A) =
   sum(0..n-1) (\i. H i x * (X (i + 1) x - X i x))`;;

(* Predictable process: H_n is FF_{n-1}-measurable for n >= 1,
   and H_0 is FF_0-measurable *)
let predictable = new_definition
  `predictable (p:A prob_space) (FF:num->(A->bool)->bool) (H:num->A->real) <=>
   simple_rv_wrt p (FF 0) (H 0) /\
   (!n. simple_rv_wrt p (FF n) (H (SUC n)))`;;

(* Stopped process *)
let stopped_process = new_definition
  `stopped_process (X:num->A->real) (tau:A->num) (n:num) (x:A) =
   X (MIN n (tau x)) x`;;

(* ========================================================================= *)
(* Doob's Optional Stopping Theorem (bounded case)                           *)
(* ========================================================================= *)

(* Key theorem: For a simple_martingale X and bounded stopping times sigma <= tau <= N,
   E[X_tau] = E[X_sigma] = E[X_0].
   The simplest case: E[X_{tau /\ n}] = E[X_0] for all n.

   Proof approach: X^tau_n = X_0 + sum_{i=0}^{n-1} 1_{tau > i} * (X_{i+1} - X_i)
   The indicator 1_{tau > i} is FF_i-measurable (since {tau > i} = Omega \ {tau <= i}
   and {tau <= i} IN FF_i by the stopping time property).
   So X^tau is a simple_martingale transform, and E[X^tau_n] = E[X_0]. *)

(* First: indicator of {tau > n} is FF_n-measurable *)
let STOPPING_TIME_INDICATOR_PREDICTABLE = Miz3_inline.prove
 (`!p:A prob_space FF tau.
     stopping_time p FF tau /\ filtration p FF
     ==> !n. {x | x IN prob_carrier p /\ tau x > n} IN FF n`,
  ("@binding:Probability/martingales.ml:363:4:STOPPING_TIME_INDICATOR_PREDICTABLE:0", {miz|!(p:(A)prob_space) FF tau. (stopping_time p FF tau /\ filtration p FF
==> (forall n. {x | x IN prob_carrier p /\ tau x > n} IN FF n))
proof
  forall p FF (tau :A->num).
      (forall n.
           {x | x IN prob_carrier p /\ (tau :A->num) x <= n} IN FF n) /\
      (forall n. sub_sigma_algebra p (FF n)) /\
      (forall m n. m <= n ==> FF m SUBSET FF n)
      ==> (forall n.
               {x | x IN prob_carrier p /\ (tau :A->num) x > n} IN FF n) [sufficient]
  proof
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let tau be A->num;
    assume (forall n. {x | x IN prob_carrier p /\ tau x <= n} IN FF n) /\
    (forall n. sub_sigma_algebra p (FF n)) /\
    (forall m n. m <= n ==> FF m SUBSET FF n) [hyp];
    let n be num;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n [first]
    proof
      sub_sigma_algebra p (FF n) /\
      {x | x IN prob_carrier p /\ tau x <= n} IN FF n [sufficient2] by ASM_REWRITE_TAC [], hyp;
    qed by MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL, sufficient2;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n
    ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n [second]
    proof
      (IN) (prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n}) =
      (IN) {x | x IN prob_carrier p /\ tau x > n} [sufficient4] by (AP_TERM_TAC THEN SET_TAC [NOT_LE; GT]), hyp;
      prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n <=>
      {x | x IN prob_carrier p /\ tau x > n} IN FF n [sufficient3] by AP_THM_TAC, hyp, sufficient4;
    qed by MATCH_MP_TAC EQ_IMP, sufficient3;
  qed by SUBGOAL_THEN
    `prob_carrier (p:A prob_space) DIFF
       {x | x IN prob_carrier p /\ (tau:A->num) x <= n} IN
       (FF:num->(A->bool)->bool) n`
    MP_TAC, hyp, first, second;
qed by REWRITE_TAC [stopping_time; filtration], sufficient;
|miz}));;

(* Base case for stopped process *)
let STOPPED_PROCESS_ZERO = Miz3_inline.prove
 (`!X:num->A->real tau x. stopped_process X tau 0 x = X 0 x`,
  ("@binding:Probability/martingales.ml:380:4:STOPPED_PROCESS_ZERO:0", {miz|!(X:num->A->real) tau x. (stopped_process X tau 0 x = X 0 x) by REWRITE_TAC [stopped_process; MIN; LE_0];
|miz}));;

(* One-step increment of the stopped process *)
let STOPPED_PROCESS_INCREMENT = Miz3_inline.prove
 (`!X:num->A->real tau n x.
     stopped_process X tau (SUC n) x - stopped_process X tau n x =
     if tau x > n then X (SUC n) x - X n x else &0`,
  ("@binding:Probability/martingales.ml:385:4:STOPPED_PROCESS_INCREMENT:0", {miz|!(X :num->A->real) tau n x.
    real_sub (stopped_process (X :num->A->real) tau (SUC n) x)
    (stopped_process (X :num->A->real) tau n x) =
    (if tau x > n
     then real_sub ((X :num->A->real) (SUC n) x)
          ((X :num->A->real) n x)
     else (real_of_num 0)) [1]
proof
  !tau (X :num->A->real) n x.
      real_sub (stopped_process (X :num->A->real) tau (SUC n) x)
      (stopped_process (X :num->A->real) tau n x) =
      (if tau x > n
       then real_sub ((X :num->A->real) (SUC n) x)
            ((X :num->A->real) n x)
       else (real_of_num 0)) [2]
  proof
    let tau be A->num;
    let X be num->A->real;
    let n be num;
    let x be A;
    tau x > n
    ==> real_sub (X (MIN (SUC n) (tau x)) x) (X (MIN n (tau x)) x) =
    (if tau x > n then real_sub (X (SUC n) x) (X n x) else (real_of_num 0)) [3]
    proof
      assume tau x > n [4];
      (if SUC n <= tau x then SUC n else tau x) = SUC n [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),4;
      MIN (SUC n) (tau x) = SUC n [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MIN]),4,5;
      (if n <= tau x then n else tau x) = n [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),4;
      MIN n (tau x) = n [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MIN]),4,7;
      real_sub (X (SUC n) x) (X n x) = real_sub (X (SUC n) x) (X n x) [9]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
      real_sub (X (SUC n) x) (X (MIN n (tau x)) x) =
      real_sub (X (SUC n) x) (X n x) [10]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "MIN n ((tau:A->num) x) = n") SUBST1_TAC),4,8,9;
      real_sub (X (MIN (SUC n) (tau x)) x) (X (MIN n (tau x)) x) =
      real_sub (X (SUC n) x) (X n x) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC),4,6,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,11;
    ~(tau x > n)
    ==> real_sub (X (MIN (SUC n) (tau x)) x) (X (MIN n (tau x)) x) =
    (if tau x > n then real_sub (X (SUC n) x) (X n x) else (real_of_num 0)) [12]
    proof
      assume ~(tau x > n) [13];
      (if SUC n <= tau x then SUC n else tau x) = tau x [14]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),13;
      MIN (SUC n) (tau x) = tau x [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MIN]),13,14;
      (if n <= tau x then n else tau x) = tau x [16]
        by MIZ3_HOL_CONTEXT [""] (ASM_ARITH_TAC),13;
      MIN n (tau x) = tau x [17]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MIN]),13,16;
      real_sub (X (tau x) x) (X (tau x) x) = (real_of_num 0) [18]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),13;
      real_sub (X (tau x) x) (X (MIN n (tau x)) x) = (real_of_num 0) [19] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "MIN n ((tau:A->num) x) = (tau:A->num) x")
  SUBST1_TAC),13,17,18;
      real_sub (X (MIN (SUC n) (tau x)) x) (X (MIN n (tau x)) x) =
      (real_of_num 0) [20] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = (tau:A->num) x")
  SUBST1_TAC),13,15,19;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),13,20;
    real_sub (X (MIN (SUC n) (tau x)) x) (X (MIN n (tau x)) x) =
    (if tau x > n then real_sub (X (SUC n) x) (X n x) else (real_of_num 0)) [21]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(tau:A->num) x > n")),3,12;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [stopped_process]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Indicator of {tau > n} is a simple_rv when tau is a stopping time *)
let SIMPLE_RV_STOPPING_TIME_INDICATOR = Miz3_inline.prove
 (`!p:A prob_space FF tau.
     stopping_time p FF tau /\ filtration p FF
     ==> !n. simple_rv p
              (indicator_fn {x | x IN prob_carrier p /\ tau x > n})`,
  ("@binding:Probability/martingales.ml:406:4:SIMPLE_RV_STOPPING_TIME_INDICATOR:0", {miz|!(p:(A)prob_space) FF tau. (stopping_time p FF tau /\ filtration p FF
==> (forall n.
         simple_rv p
         (indicator_fn {x | x IN prob_carrier p /\ tau x > n})))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let tau be A->num;
  assume stopping_time p FF tau /\ filtration p FF [hyp];
  let n be num;
  {x | x IN prob_carrier p /\ tau x > n} IN FF n [fact] by ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], hyp;
  sub_sigma_algebra p (FF n) [first] by ASM_MESON_TAC [filtration], hyp, fact;
  sub_sigma_algebra p (FF n)
  ==> {x | x IN prob_carrier p /\ tau x > n} IN prob_events p [second] by (REWRITE_TAC [sub_sigma_algebra] THEN ASM SET_TAC []), hyp, fact;
  {x | x IN prob_carrier p /\ tau x > n} IN prob_events p [sufficient] by SUBGOAL_THEN
    `sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)`
    MP_TAC, hyp, fact, first, second;
qed by MATCH_MP_TAC SIMPLE_RV_INDICATOR, sufficient;
|miz}));;

(* simple_rv is preserved under extensional equality on carrier *)
let SIMPLE_RV_EXT = Miz3_inline.prove
 (`!p:A prob_space f g.
     (!x. x IN prob_carrier p ==> f x = g x) /\ simple_rv p g
     ==> simple_rv p f`,
  ("@binding:Probability/martingales.ml:429:4:SIMPLE_RV_EXT:0", {miz|!(p:(A)prob_space) f g. ((forall x. x IN prob_carrier p ==> f x = g x) /\ simple_rv p g
==> simple_rv p f)
proof
  let p be (A)prob_space;
  let f g be A->real;
  (forall x. x IN prob_carrier p ==> f x = g x) /\
  (forall a. {x | x IN prob_carrier p /\ g x <= a} IN prob_events p) /\
  FINITE {g x | x IN prob_carrier p}
  ==> (forall a. {x | x IN prob_carrier p /\ f x <= a} IN prob_events p) /\
      FINITE {f x | x IN prob_carrier p} [sufficient]
  proof
    assume (forall x. x IN prob_carrier p ==> f x = g x) /\
    (forall a. {x | x IN prob_carrier p /\ g x <= a} IN prob_events p) /\
    FINITE {g x | x IN prob_carrier p} [hyp];
    thus forall a. {x | x IN prob_carrier p /\ f x <= a} IN prob_events p
    proof
      let a be real;
      {x | x IN prob_carrier p /\ f x <= a} =
      {x | x IN prob_carrier p /\ g x <= a} [first2] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
      {x | x IN prob_carrier p /\ g x <= a} IN prob_events p [second] by ASM_REWRITE_TAC [], hyp;
    qed by SUBGOAL_THEN
      `{x | x IN prob_carrier (p:A prob_space) /\ (f:A->real) x <= a} =
         {x | x IN prob_carrier p /\ (g:A->real) x <= a}`
      SUBST1_TAC, hyp, first2, second;
    thus FINITE {f x | x IN prob_carrier p}
    proof
      {f x | x IN prob_carrier p} = {g x | x IN prob_carrier p} [first] by (REWRITE_TAC [EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC []), hyp;
    qed by SUBGOAL_THEN
      `{(f:A->real) x | x IN prob_carrier (p:A prob_space)} =
         {(g:A->real) x | x IN prob_carrier p}`
      SUBST1_TAC, hyp, first;
  end;
qed by REWRITE_TAC [simple_rv; random_variable], sufficient;
|miz}));;

(* The stopped process is a simple_rv at every time step *)
let SIMPLE_RV_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau.
     (!n. simple_rv p (X n)) /\ stopping_time p FF tau /\ filtration p FF
     ==> !n. simple_rv p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:448:4:SIMPLE_RV_STOPPED_PROCESS:0", {miz|!(p :(A)prob_space) FF X tau.
    (!n. simple_rv (p :(A)prob_space) (X n)) /\
    stopping_time (p :(A)prob_space) FF tau /\
    filtration (p :(A)prob_space) FF
    ==> (!n. simple_rv (p :(A)prob_space) (stopped_process X tau n)) [1]
proof
  !FF (p :(A)prob_space) X tau.
      (!n. simple_rv (p :(A)prob_space) (X n)) /\
      stopping_time (p :(A)prob_space) FF tau /\
      filtration (p :(A)prob_space) FF
      ==> (!n. simple_rv (p :(A)prob_space) (stopped_process X tau n)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    let tau be A->num;
    filtration p FF
    ==> stopping_time p FF tau
    ==> (!n. simple_rv p (X n))
    ==> (!n. simple_rv p (stopped_process X tau n)) [3]
    proof
      assume filtration p FF [4];
      assume stopping_time p FF tau [5];
      assume !n. simple_rv p (X n) [6];
      stopped_process X tau 0 = X 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),6,5,4;
      simple_rv p (X 0) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),6,5,4;
      simple_rv p (stopped_process X tau 0) [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "stopped_process (X:num->A->real) (tau:A->num) 0 = X 0")
  SUBST1_TAC),6,5,4,7,8;
      !n.
          simple_rv p (stopped_process X tau n)
          ==> simple_rv p (stopped_process X tau (SUC n)) [10]
      proof
        let n be num;
        assume simple_rv p (stopped_process X tau n) [11];
        !x.
            x IN prob_carrier p
            ==> stopped_process X tau (SUC n) x =
                (\x.
                     real_add (stopped_process X tau n x)
                     (real_mul (real_sub (X (SUC n) x) (X n x))
                     (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}
                     x)))
                x [12]
        proof
          let x be A;
          x IN prob_carrier p
          ==> stopped_process X tau (SUC n) x =
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))
              x [13]
          proof
            assume x IN prob_carrier p [14];
            tau x > n
            ==> real_sub (stopped_process X tau (SUC n) x)
                (stopped_process X tau n x) =
                real_sub (X (SUC n) x) (X n x)
            ==> stopped_process X tau (SUC n) x =
                real_add (stopped_process X tau n x)
                (real_mul (real_sub (X (SUC n) x) (X n x))
                (if T then (real_of_num 1) else (real_of_num 0))) [15]
            proof
              assume tau x > n [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,16;
            ~(tau x > n)
            ==> real_sub (stopped_process X tau (SUC n) x)
                (stopped_process X tau n x) =
                (real_of_num 0)
            ==> stopped_process X tau (SUC n) x =
                real_add (stopped_process X tau n x)
                (real_mul (real_sub (X (SUC n) x) (X n x))
                (if F then (real_of_num 1) else (real_of_num 0))) [17]
            proof
              assume ~(tau x > n) [18];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,11,14,18;
            real_sub (stopped_process X tau (SUC n) x)
            (stopped_process X tau n x) =
            (if tau x > n
             then real_sub (X (SUC n) x) (X n x)
             else (real_of_num 0))
            ==> stopped_process X tau (SUC n) x =
                real_add (stopped_process X tau n x)
                (real_mul (real_sub (X (SUC n) x) (X n x))
                (if tau x > n then (real_of_num 1) else (real_of_num 0))) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,11,14,15,17;
            real_sub (stopped_process X tau (SUC n) x)
            (stopped_process X tau n x) =
            (if tau x > n
             then real_sub (X (SUC n) x) (X n x)
             else (real_of_num 0))
            ==> stopped_process X tau (SUC n) x =
                real_add (stopped_process X tau n x)
                (real_mul (real_sub (X (SUC n) x) (X n x))
                (if x IN prob_carrier p /\ tau x > n
                 then (real_of_num 1)
                 else (real_of_num 0))) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,11,14,19;
            real_sub (stopped_process X tau (SUC n) x)
            (stopped_process X tau n x) =
            (if tau x > n
             then real_sub (X (SUC n) x) (X n x)
             else (real_of_num 0))
            ==> stopped_process X tau (SUC n) x =
                real_add (stopped_process X tau n x)
                (real_mul (real_sub (X (SUC n) x) (X n x))
                (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),6,5,4,11,14,20;
            stopped_process X tau (SUC n) x =
            real_add (stopped_process X tau n x)
            (real_mul (real_sub (X (SUC n) x) (X n x))
            (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),6,5,4,11,14,21;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),6,5,4,11,14,22;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC)),6,5,4,11,13;
        simple_rv p (X (SUC n)) /\ simple_rv p (X n) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,11;
        simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. X n x) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,11,23;
        simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),6,5,4,11,24;
        simple_rv p
        (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),6,5,4,11;
        simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
        simple_rv p
        (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,25,26;
        simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
        simple_rv p
        (\x. indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,11,27;
        simple_rv p
        (\x.
             real_mul (real_sub (X (SUC n) x) (X n x))
             (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,11,28;
        simple_rv p (stopped_process X tau n) /\
        simple_rv p
        (\x.
             real_mul (real_sub (X (SUC n) x) (X n x))
             (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,11,11,29;
        simple_rv p (\x. stopped_process X tau n x) /\
        simple_rv p
        (\x.
             real_mul (real_sub (X (SUC n) x) (X n x))
             (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,11,30;
        simple_rv p
        (\x.
             real_add (stopped_process X tau n x)
             (real_mul (real_sub (X (SUC n) x) (X n x))
             (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x))) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_ADD),6,5,4,11,31;
        (!x.
             x IN prob_carrier p
             ==> stopped_process X tau (SUC n) x =
                 (\x.
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (indicator_fn
                       {y | y IN prob_carrier p /\ tau y > n}
                      x)))
                 x) /\
        simple_rv p
        (\x.
             real_add (stopped_process X tau n x)
             (real_mul (real_sub (X (SUC n) x) (X n x))
             (indicator_fn {y | y IN prob_carrier p /\ tau y > n} x))) [33]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,11,12,32;
        ?g.
            (!x.
                 x IN prob_carrier p
                 ==> stopped_process X tau (SUC n) x = g x) /\
            simple_rv p g [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x:A. stopped_process (X:num->A->real) (tau:A->num) n x +\n     ((X (SUC n) x - X n x) *\n      indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\ tau y > n} x)")),6,5,4,11,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_EXT),6,5,4,11,34;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),6,5,4,9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;


(* Doob's Optional Stopping Theorem (bounded case),
   also known as the "Fair Games Theorem" (Williams, Ch.10):
   For a simple_martingale X and bounded stopping time tau,
   E[X^tau_n] = E[X_0] for all n. *)
let SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_martingale p FF X /\ bounded_stopping_time p FF tau N
     ==> !n. simple_expectation p (stopped_process X tau n) =
             simple_expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:486:4:SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED:0", {miz|!(p :(A)prob_space) FF X tau N.
    simple_martingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             simple_expectation (p :(A)prob_space)
             (stopped_process X tau n) =
             simple_expectation (p :(A)prob_space) (X 0)) [1]
proof
  !FF N tau (p :(A)prob_space) X.
      simple_martingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               simple_expectation (p :(A)prob_space)
               (stopped_process X tau n) =
               simple_expectation (p :(A)prob_space) (X 0)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let tau be A->num;
    let p be (A)prob_space;
    let X be num->A->real;
    bounded_stopping_time p FF tau N
    ==> simple_martingale p FF X
    ==> (!n.
    simple_expectation p (stopped_process X tau n) =
    simple_expectation p (X 0)) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume simple_martingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [simple_martingale]),5,4;
      filtration p FF
      ==> (!n.
               simple_expectation p (stopped_process X tau n) =
               simple_expectation p (X 0)) [7]
      proof
        assume filtration p FF [8];
        !n. simple_rv p (X n) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_martingale]),5,4,8;
        (!n. simple_rv p (X n))
        ==> (!n.
                 simple_expectation p (stopped_process X tau n) =
                 simple_expectation p (X 0)) [10]
        proof
          assume !n. simple_rv p (X n) [11];
          !n a.
              a IN FF n
              ==> simple_expectation p
                  (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                  simple_expectation p
                  (\x. real_mul (X n x) (indicator_fn a x)) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [simple_martingale]),5,4,8,11;
          (!n a.
               a IN FF n
               ==> simple_expectation p
                   (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                   simple_expectation p
                   (\x. real_mul (X n x) (indicator_fn a x)))
          ==> (!n.
                   simple_expectation p (stopped_process X tau n) =
                   simple_expectation p (X 0)) [13]
          proof
            assume !n a.
                       a IN FF n
                       ==> simple_expectation p
                           (\x.
                                real_mul (X (SUC n) x)
                                (indicator_fn a x)) =
                           simple_expectation p
                           (\x. real_mul (X n x) (indicator_fn a x)) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> (!n.
                     simple_expectation p (stopped_process X tau n) =
                     simple_expectation p (X 0)) [16]
            proof
              assume stopping_time p FF tau [17];
              stopped_process X tau 0 = X 0 [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14,17;
              simple_expectation p (stopped_process X tau 0) =
              simple_expectation p (X 0) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,8,11,14,17,18;
              !n.
                  simple_expectation p (stopped_process X tau n) =
                  simple_expectation p (X 0)
                  ==> simple_expectation p
                      (stopped_process X tau (SUC n)) =
                      simple_expectation p (X 0) [20]
              proof
                let n be num;
                assume simple_expectation p (stopped_process X tau n) =
                       simple_expectation p (X 0) [21];
                {x | x IN prob_carrier p /\ tau x > n} IN FF n [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,8,11,14,17,21;
                {x | x IN prob_carrier p /\ tau x > n} IN FF n
                ==> simple_expectation p
                    (stopped_process X tau (SUC n)) =
                    simple_expectation p (X 0) [23]
                proof
                  assume {x | x IN prob_carrier p /\ tau x > n} IN FF n [24];
                  simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) =
                  simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),5,4,8,11,14,17,21,24;
                  simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) =
                  simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))
                  ==> simple_expectation p
                      (stopped_process X tau (SUC n)) =
                      simple_expectation p (X 0) [26]
                  proof
                    assume simple_expectation p
                           (\x.
                                real_mul (X (SUC n) x)
                                (indicator_fn
                                 {y | y IN prob_carrier p /\ tau y > n}
                                x)) =
                           simple_expectation p
                           (\x.
                                real_mul (X n x)
                                (indicator_fn
                                 {y | y IN prob_carrier p /\ tau y > n}
                                x)) [27];
                    !x.
                        x IN prob_carrier p
                        ==> (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn
                                  {y | y IN prob_carrier p /\ tau y > n}
                                 x))
                            x =
                            (\x.
                                 real_sub
                                 (real_mul (X (SUC n) x)
                                 (indicator_fn
                                  {y | y IN prob_carrier p /\ tau y > n}
                                 x))
                                 (real_mul (X n x)
                                 (indicator_fn
                                  {y | y IN prob_carrier p /\ tau y > n}
                                 x)))
                            x [28]
                    proof
                      let x be A;
                      x IN prob_carrier p
                      ==> (\x.
                               real_mul
                               (real_sub (X (SUC n) x) (X n x))
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))
                          x =
                          (\x.
                               real_sub
                               (real_mul (X (SUC n) x)
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))
                               (real_mul (X n x)
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x)))
                          x [29]
                      proof
                        assume x IN prob_carrier p [30];
                        !c.
                            real_mul (real_sub (X (SUC n) x) (X n x)) c =
                            real_sub (real_mul (X (SUC n) x) c)
                            (real_mul (X n x) c) [31]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,24,27,30;
                        real_mul (real_sub (X (SUC n) x) (X n x))
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x) =
                        real_sub
                        (real_mul (X (SUC n) x)
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x))
                        (real_mul (X n x)
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x)) [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term
      "indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n       (tau:A->num) y > n} (x:A)"),
    (parse_term "c:real"))),5,4,8,11,14,17,21,24,27,30,31;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,24,27,30,32;
                    qed
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,24,27,29;
                    simple_expectation p
                    (\x.
                         real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)) =
                    simple_expectation p
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,24,27,28;
                    simple_rv p (X (SUC n)) [34]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27;
                    simple_rv p
                    (indicator_fn
                    {y | y IN prob_carrier p /\ tau y > n}) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,17,21,24,27;
                    simple_rv p (X (SUC n)) /\
                    simple_rv p
                    (indicator_fn
                    {y | y IN prob_carrier p /\ tau y > n}) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,24,27,34,35;
                    simple_rv p (\x. X (SUC n) x) /\
                    simple_rv p
                    (\x.
                         indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                         x) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,24,27,36;
                    simple_rv p
                    (\x.
                         real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,24,27,37;
                    simple_rv p
                    (\x.
                         real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                    ==> simple_expectation p
                        (\x.
                             real_sub
                             (real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))
                             (real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) =
                        (real_of_num 0) [39]
                    proof
                      assume simple_rv p
                             (\x.
                                  real_mul (X (SUC n) x)
                                  (indicator_fn
                                   {y | y IN prob_carrier p /\
                                        tau y > n}
                                  x)) [40];
                      simple_rv p (X n) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27,40;
                      simple_rv p
                      (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}) [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,17,21,24,27,40;
                      simple_rv p (X n) /\
                      simple_rv p
                      (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}) [43]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,24,27,40,41,42;
                      simple_rv p (\x. X n x) /\
                      simple_rv p
                      (\x.
                           indicator_fn
                           {y | y IN prob_carrier p /\ tau y > n}
                           x) [44]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,24,27,40,43;
                      simple_rv p
                      (\x.
                           real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)) [45]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,24,27,40,44;
                      simple_rv p
                      (\x.
                           real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))
                      ==> simple_expectation p
                          (\x.
                               real_sub
                               (real_mul (X (SUC n) x)
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))
                               (real_mul (X n x)
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))) =
                          (real_of_num 0) [46]
                      proof
                        assume simple_rv p
                               (\x.
                                    real_mul (X n x)
                                    (indicator_fn
                                     {y | y IN prob_carrier p /\
                                          tau y > n}
                                    x)) [47];
                        simple_rv p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)) /\
                        simple_rv p
                        (\x.
                             real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)) [48]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27,40,47;
                        simple_expectation p
                        (\x.
                             real_sub
                             (real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))
                             (real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) =
                        real_sub
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)))
                        (simple_expectation p
                        (\x.
                             real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) [49]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_SUB),5,4,8,11,14,17,21,24,27,40,47,48;
                        real_sub
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)))
                        (simple_expectation p
                        (\x.
                             real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) =
                        (real_of_num 0) [50]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_SUB_REFL]),5,4,8,11,14,17,21,24,27,40,47;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (\\x. (X:num->A->real) (SUC n) x *\n           indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x -\n           X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) =\n       simple_expectation p\n        (\\x. X (SUC n) x *\n           indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) -\n       simple_expectation p\n        (\\x. X n x *\n           indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,17,21,24,27,40,47,49,50;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n      (\\x. (X:num->A->real) n x *\n           indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,17,21,24,27,40,45,46;
                    simple_expectation p
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))) =
                    (real_of_num 0) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n      (\\x. (X:num->A->real) (SUC n) x *\n           indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,17,21,24,27,38,39;
                    simple_expectation p
                    (\x.
                         real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)) =
                    (real_of_num 0) [52] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (\\x. ((X:num->A->real) (SUC n) x - X n x) *\n           indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x) =\n       simple_expectation p\n        (\\x. X (SUC n) x *\n           indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x -\n           X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,17,21,24,27,33,51;
                    simple_expectation p
                    (\x.
                         real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)) =
                    (real_of_num 0)
                    ==> simple_expectation p
                        (stopped_process X tau (SUC n)) =
                        simple_expectation p (X 0) [53]
                    proof
                      assume simple_expectation p
                             (\x.
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn
                                   {y | y IN prob_carrier p /\
                                        tau y > n}
                                  x)) =
                             (real_of_num 0) [54];
                      !x.
                          x IN prob_carrier p
                          ==> stopped_process X tau (SUC n) x =
                              (\x.
                                   real_add (stopped_process X tau n x)
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn
                                    {y | y IN prob_carrier p /\
                                         tau y > n}
                                   x)))
                              x [55]
                      proof
                        let x be A;
                        x IN prob_carrier p
                        ==> stopped_process X tau (SUC n) x =
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn
                                  {y | y IN prob_carrier p /\ tau y > n}
                                 x)))
                            x [56]
                        proof
                          assume x IN prob_carrier p [57];
                          tau x > n
                          ==> real_sub
                              (stopped_process X tau (SUC n) x)
                              (stopped_process X tau n x) =
                              real_sub (X (SUC n) x) (X n x)
                          ==> stopped_process X tau (SUC n) x =
                              real_add (stopped_process X tau n x)
                              (real_mul
                               (real_sub (X (SUC n) x) (X n x))
                              (if T
                               then (real_of_num 1)
                               else (real_of_num 0))) [58]
                          proof
                            assume tau x > n [59];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,24,27,54,57,59;
                          ~(tau x > n)
                          ==> real_sub
                              (stopped_process X tau (SUC n) x)
                              (stopped_process X tau n x) =
                              (real_of_num 0)
                          ==> stopped_process X tau (SUC n) x =
                              real_add (stopped_process X tau n x)
                              (real_mul
                               (real_sub (X (SUC n) x) (X n x))
                              (if F
                               then (real_of_num 1)
                               else (real_of_num 0))) [60]
                          proof
                            assume ~(tau x > n) [61];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,24,27,54,57,61;
                          real_sub (stopped_process X tau (SUC n) x)
                          (stopped_process X tau n x) =
                          (if tau x > n
                           then real_sub (X (SUC n) x) (X n x)
                           else (real_of_num 0))
                          ==> stopped_process X tau (SUC n) x =
                              real_add (stopped_process X tau n x)
                              (real_mul
                               (real_sub (X (SUC n) x) (X n x))
                              (if tau x > n
                               then (real_of_num 1)
                               else (real_of_num 0))) [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,21,24,27,54,57,58,60;
                          real_sub (stopped_process X tau (SUC n) x)
                          (stopped_process X tau n x) =
                          (if tau x > n
                           then real_sub (X (SUC n) x) (X n x)
                           else (real_of_num 0))
                          ==> stopped_process X tau (SUC n) x =
                              real_add (stopped_process X tau n x)
                              (real_mul
                               (real_sub (X (SUC n) x) (X n x))
                              (if x IN prob_carrier p /\ tau x > n
                               then (real_of_num 1)
                               else (real_of_num 0))) [63]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27,54,57,62;
                          real_sub (stopped_process X tau (SUC n) x)
                          (stopped_process X tau n x) =
                          (if tau x > n
                           then real_sub (X (SUC n) x) (X n x)
                           else (real_of_num 0))
                          ==> stopped_process X tau (SUC n) x =
                              real_add (stopped_process X tau n x)
                              (real_mul
                               (real_sub (X (SUC n) x) (X n x))
                              (indicator_fn
                               {y | y IN prob_carrier p /\ tau y > n}
                              x)) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,17,21,24,27,54,57,63;
                          stopped_process X tau (SUC n) x =
                          real_add (stopped_process X tau n x)
                          (real_mul (real_sub (X (SUC n) x) (X n x))
                          (indicator_fn
                           {y | y IN prob_carrier p /\ tau y > n}
                          x)) [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,21,24,27,54,57,64;
                        qed
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,24,27,54,57,65;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,24,27,54,56;
                      simple_expectation p
                      (stopped_process X tau (SUC n)) =
                      simple_expectation p
                      (\x.
                           real_add (stopped_process X tau n x)
                           (real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,24,27,54,55;
                      simple_rv p (stopped_process X tau n) [67]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS]),5,4,8,11,14,17,21,24,27,54;
                      simple_rv p (X (SUC n)) /\ simple_rv p (X n) [68]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27,54;
                      simple_rv p (\x. X (SUC n) x) /\
                      simple_rv p (\x. X n x) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,24,27,54,68;
                      simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),5,4,8,11,14,17,21,24,27,54,69;
                      simple_rv p
                      (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}) [71]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,17,21,24,27,54;
                      simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
                      simple_rv p
                      (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,24,27,54,70,71;
                      simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
                      simple_rv p
                      (\x.
                           indicator_fn
                           {y | y IN prob_carrier p /\ tau y > n}
                           x) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,24,27,54,72;
                      simple_rv p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,24,27,54,73;
                      simple_rv p (stopped_process X tau n) /\
                      simple_rv p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)) [75]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,24,27,54,67,74;
                      simple_expectation p
                      (\x.
                           real_add (stopped_process X tau n x)
                           (real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) =
                      real_add
                      (simple_expectation p (stopped_process X tau n))
                      (simple_expectation p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      ==> simple_expectation p
                          (\x.
                               real_add (stopped_process X tau n x)
                               (real_mul
                                (real_sub (X (SUC n) x) (X n x))
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))) =
                          real_add
                          (simple_expectation p
                          (stopped_process X tau n))
                          (simple_expectation p
                          (\x.
                               real_mul
                               (real_sub (X (SUC n) x) (X n x))
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))) [76]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,8,11,14,17,21,24,27,54;
                      (simple_rv p (stopped_process X tau n) /\
                       simple_rv p
                       (\x.
                            real_mul (real_sub (X (SUC n) x) (X n x))
                            (indicator_fn
                             {y | y IN prob_carrier p /\ tau y > n}
                            x))
                       ==> simple_expectation p
                           (\x.
                                real_add (stopped_process X tau n x)
                                (real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn
                                 {y | y IN prob_carrier p /\ tau y > n}
                                x))) =
                           real_add
                           (simple_expectation p
                           (stopped_process X tau n))
                           (simple_expectation p
                           (\x.
                                real_mul
                                (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn
                                 {y | y IN prob_carrier p /\ tau y > n}
                                x))))
                      ==> simple_expectation p
                          (\x.
                               real_add (stopped_process X tau n x)
                               (real_mul
                                (real_sub (X (SUC n) x) (X n x))
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))) =
                          real_add
                          (simple_expectation p
                          (stopped_process X tau n))
                          (simple_expectation p
                          (\x.
                               real_mul
                               (real_sub (X (SUC n) x) (X n x))
                               (indicator_fn
                                {y | y IN prob_carrier p /\ tau y > n}
                               x))) [77]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,8,11,14,17,21,24,27,54,75,76;
                      simple_expectation p
                      (\x.
                           real_add (stopped_process X tau n x)
                           (real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) =
                      real_add
                      (simple_expectation p (stopped_process X tau n))
                      (simple_expectation p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n           (tau:A->num) y > n} x"]
        SIMPLE_EXPECTATION_ADD))),5,4,8,11,14,17,21,24,27,54,77;
                      simple_expectation p
                      (stopped_process X tau (SUC n)) =
                      real_add
                      (simple_expectation p (stopped_process X tau n))
                      (simple_expectation p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n        simple_expectation p (\\x. stopped_process X tau n x +\n          (X (SUC n) x - X n x) *\n          indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,17,21,24,27,54,66,78;
                      real_add (simple_expectation p (X 0))
                      (real_of_num 0) =
                      simple_expectation p (X 0) [80]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,24,27,54;
                      real_add
                      (simple_expectation p (stopped_process X tau n))
                      (simple_expectation p
                      (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) =
                      simple_expectation p (X 0) [81]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,24,27,54,80;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n       simple_expectation p (stopped_process X tau n) +\n       simple_expectation p (\\x. (X (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,17,21,24,27,54,79,81;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space) (\\x. (X (SUC n) x - X n x) *\n        indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x) = &0")
  ASSUME_TAC),5,4,8,11,14,17,21,24,27,52,53;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n       (\\x. (X:num->A->real) (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x) =\n      simple_expectation p\n       (\\x. X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  ASSUME_TAC),5,4,8,11,14,17,21,24,25,26;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN prob_carrier (p:A prob_space) /\\ (tau:A->num) x > n} IN\n      (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,21,22,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,19,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. a IN (FF:num->(A->bool)->bool) n\n     ==> simple_expectation (p:A prob_space)\n           (\\x. (X:num->A->real) (SUC n) x * indicator_fn a x) =\n         simple_expectation p (\\x. X n x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),5,4,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")
  ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ========================================================================= *)
(* Submartingale inequalities                                                *)
(* ========================================================================= *)


(* Submartingale optional stopping: lower bound.
   For a simple_submartingale, E[X_0] <= E[X^tau_n] for all n. *)
let SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
     ==> !n. simple_expectation p (X 0) <=
             simple_expectation p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:628:4:SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE:0", {miz|!(p :(A)prob_space) FF X tau N.
    simple_submartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             real_le (simple_expectation (p :(A)prob_space) (X 0))
             (simple_expectation (p :(A)prob_space)
             (stopped_process X tau n))) [1]
proof
  !FF N (p :(A)prob_space) X tau.
      simple_submartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               real_le (simple_expectation (p :(A)prob_space) (X 0))
               (simple_expectation (p :(A)prob_space)
               (stopped_process X tau n))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let p be (A)prob_space;
    let X be num->A->real;
    let tau be A->num;
    bounded_stopping_time p FF tau N
    ==> simple_submartingale p FF X
    ==> (!n.
    real_le (simple_expectation p (X 0))
    (simple_expectation p (stopped_process X tau n))) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume simple_submartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4;
      filtration p FF
      ==> (!n.
               real_le (simple_expectation p (X 0))
               (simple_expectation p (stopped_process X tau n))) [7]
      proof
        assume filtration p FF [8];
        !n. simple_rv p (X n) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,8;
        (!n. simple_rv p (X n))
        ==> (!n.
                 real_le (simple_expectation p (X 0))
                 (simple_expectation p (stopped_process X tau n))) [10]
        proof
          assume !n. simple_rv p (X n) [11];
          stopping_time p FF tau [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11;
          stopping_time p FF tau
          ==> (!n.
                   real_le (simple_expectation p (X 0))
                   (simple_expectation p (stopped_process X tau n))) [13]
          proof
            assume stopping_time p FF tau [14];
            stopped_process X tau 0 = X 0 [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14;
            simple_expectation p (stopped_process X tau 0) =
            simple_expectation p (X 0) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,8,11,14,15;
            real_le (simple_expectation p (X 0))
            (simple_expectation p (stopped_process X tau 0)) [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n     (stopped_process (X:num->A->real) (tau:A->num) 0) =\n     simple_expectation p (X 0)")
  (fun th -> REWRITE_TAC [th; REAL_LE_REFL])),5,4,8,11,14,16;
            !n.
                real_le (simple_expectation p (X 0))
                (simple_expectation p (stopped_process X tau n))
                ==> real_le (simple_expectation p (X 0))
                    (simple_expectation p
                    (stopped_process X tau (SUC n))) [18]
            proof
              let n be num;
              assume real_le (simple_expectation p (X 0))
                     (simple_expectation p (stopped_process X tau n)) [19];
              !x.
                  x IN prob_carrier p
                  ==> stopped_process X tau (SUC n) x =
                      (\x.
                           real_add (stopped_process X tau n x)
                           (real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      x [20]
              proof
                let x be A;
                x IN prob_carrier p
                ==> stopped_process X tau (SUC n) x =
                    (\x.
                         real_add (stopped_process X tau n x)
                         (real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)))
                    x [21]
                proof
                  assume x IN prob_carrier p [22];
                  tau x > n
                  ==> real_sub (stopped_process X tau (SUC n) x)
                      (stopped_process X tau n x) =
                      real_sub (X (SUC n) x) (X n x)
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if T then (real_of_num 1) else (real_of_num 0))) [23]
                  proof
                    assume tau x > n [24];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,22,24;
                  ~(tau x > n)
                  ==> real_sub (stopped_process X tau (SUC n) x)
                      (stopped_process X tau n x) =
                      (real_of_num 0)
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if F then (real_of_num 1) else (real_of_num 0))) [25]
                  proof
                    assume ~(tau x > n) [26];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,22,26;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if tau x > n
                       then (real_of_num 1)
                       else (real_of_num 0))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,19,22,23,25;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if x IN prob_carrier p /\ tau x > n
                       then (real_of_num 1)
                       else (real_of_num 0))) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,19,22,27;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (indicator_fn
                       {y | y IN prob_carrier p /\ tau y > n}
                      x)) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,19,22,28;
                  stopped_process X tau (SUC n) x =
                  real_add (stopped_process X tau n x)
                  (real_mul (real_sub (X (SUC n) x) (X n x))
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x)) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,19,22,29;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,19,22,30;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,19,21;
              simple_expectation p (stopped_process X tau (SUC n)) =
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,19,20;
              simple_rv p (stopped_process X tau n) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS]),5,4,8,11,14,19;
              simple_rv p (X (SUC n)) /\ simple_rv p (X n) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19;
              simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. X n x) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,33;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),5,4,8,11,14,19,34;
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,35,36;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
              simple_rv p
              (\x.
                   indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,37;
              simple_rv p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,38;
              simple_rv p (stopped_process X tau n) /\
              simple_rv p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,32,39;
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))
              ==> simple_expectation p
                  (\x.
                       real_add (stopped_process X tau n x)
                       (real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_add
                  (simple_expectation p (stopped_process X tau n))
                  (simple_expectation p
                  (\x.
                       real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,8,11,14,19;
              (simple_rv p (stopped_process X tau n) /\
               simple_rv p
               (\x.
                    real_mul (real_sub (X (SUC n) x) (X n x))
                    (indicator_fn
                     {y | y IN prob_carrier p /\ tau y > n}
                    x))
               ==> simple_expectation p
                   (\x.
                        real_add (stopped_process X tau n x)
                        (real_mul (real_sub (X (SUC n) x) (X n x))
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x))) =
                   real_add
                   (simple_expectation p (stopped_process X tau n))
                   (simple_expectation p
                   (\x.
                        real_mul (real_sub (X (SUC n) x) (X n x))
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x))))
              ==> simple_expectation p
                  (\x.
                       real_add (stopped_process X tau n x)
                       (real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_add
                  (simple_expectation p (stopped_process X tau n))
                  (simple_expectation p
                  (\x.
                       real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,8,11,14,19,40,41;
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [43] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n           (tau:A->num) y > n} x"]
        SIMPLE_EXPECTATION_ADD))),5,4,8,11,14,19,42;
              simple_expectation p (stopped_process X tau (SUC n)) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n        simple_expectation p (\\x. stopped_process X tau n x +\n          (X (SUC n) x - X n x) *\n          indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,31,43;
              !x.
                  x IN prob_carrier p
                  ==> (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))
                      x =
                      (\x.
                           real_sub
                           (real_mul (X (SUC n) x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))
                           (real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      x [45]
              proof
                let x be A;
                x IN prob_carrier p
                ==> (\x.
                         real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                    x =
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)))
                    x [46]
                proof
                  assume x IN prob_carrier p [47];
                  !c.
                      real_mul (real_sub (X (SUC n) x) (X n x)) c =
                      real_sub (real_mul (X (SUC n) x) c)
                      (real_mul (X n x) c) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,47;
                  real_mul (real_sub (X (SUC n) x) (X n x))
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x) =
                  real_sub
                  (real_mul (X (SUC n) x)
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x))
                  (real_mul (X n x)
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x)) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term
      "indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n        (tau:A->num) y > n} (x:A)"),
    (parse_term "c:real"))),5,4,8,11,14,19,47,48;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,19,47,49;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,19,46;
              simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) =
              simple_expectation p
              (\x.
                   real_sub
                   (real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
                   (real_mul (X n x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,19,45;
              simple_rv p (X (SUC n)) [51]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19;
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [52]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19;
              simple_rv p (X (SUC n)) /\
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,51,52;
              simple_rv p (\x. X (SUC n) x) /\
              simple_rv p
              (\x.
                   indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,53;
              simple_rv p
              (\x.
                   real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,54;
              simple_rv p
              (\x.
                   real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
              ==> real_le (real_of_num 0)
                  (simple_expectation p
                  (\x.
                       real_sub
                       (real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))
                       (real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))) [56]
              proof
                assume simple_rv p
                       (\x.
                            real_mul (X (SUC n) x)
                            (indicator_fn
                             {y | y IN prob_carrier p /\ tau y > n}
                            x)) [57];
                simple_rv p (X n) [58]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19,57;
                simple_rv p
                (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [59]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19,57;
                simple_rv p (X n) /\
                simple_rv p
                (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,57,58,59;
                simple_rv p (\x. X n x) /\
                simple_rv p
                (\x.
                     indicator_fn
                     {y | y IN prob_carrier p /\ tau y > n}
                     x) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,57,60;
                simple_rv p
                (\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}
                     x)) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,57,61;
                simple_rv p
                (\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}
                     x))
                ==> real_le (real_of_num 0)
                    (simple_expectation p
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)))) [63]
                proof
                  assume simple_rv p
                         (\x.
                              real_mul (X n x)
                              (indicator_fn
                               {y | y IN prob_carrier p /\ tau y > n}
                              x)) [64];
                  simple_rv p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) /\
                  simple_rv p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) [65]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19,57,64;
                  simple_expectation p
                  (\x.
                       real_sub
                       (real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))
                       (real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_sub
                  (simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_SUB),5,4,8,11,14,19,57,64,65;
                  {x | x IN prob_carrier p /\ tau x > n} IN FF n [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,8,11,14,19,57,64;
                  {x | x IN prob_carrier p /\ tau x > n} IN FF n
                  ==> real_le
                      (simple_expectation p
                      (\x.
                           real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      (simple_expectation p
                      (\x.
                           real_mul (X (SUC n) x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) [68]
                  proof
                    assume {x | x IN prob_carrier p /\ tau x > n} IN
                           FF n [69];
                    !n' a.
                        a IN FF n'
                        ==> real_le
                            (simple_expectation p
                            (\x. real_mul (X n' x) (indicator_fn a x)))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n') x)
                                 (indicator_fn a x))) [70]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,8,11,14,19,57,64,69;
                    (!n' a.
                         a IN FF n'
                         ==> real_le
                             (simple_expectation p
                             (\x. real_mul (X n' x) (indicator_fn a x)))
                             (simple_expectation p
                             (\x.
                                  real_mul (X (SUC n') x)
                                  (indicator_fn a x))))
                    ==> real_le
                        (simple_expectation p
                        (\x.
                             real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)))
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) [71]
                    proof
                      assume !n' a.
                                 a IN FF n'
                                 ==> real_le
                                     (simple_expectation p
                                     (\x.
                                          real_mul (X n' x)
                                          (indicator_fn a x)))
                                     (simple_expectation p
                                     (\x.
                                          real_mul (X (SUC n') x)
                                          (indicator_fn a x))) [72];
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n [73]
                        by ACCEPT_TAC,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,11,14,19,57,64,69,72,73;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n' (a:A->bool). a IN (FF:num->(A->bool)->bool) n' ==>\n        simple_expectation (p:A prob_space)\n          (\\x. (X:num->A->real) n' x * indicator_fn a x) <=\n        simple_expectation p (\\x. X (SUC n') x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,14,19,57,64,69,70,71;
                  real_le
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN prob_carrier (p:A prob_space) /\\ (tau:A->num) x > n} IN\n        (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,19,57,64,67,68;
                  real_le (real_of_num 0)
                  (real_sub
                   (simple_expectation p
                   (\x.
                        real_mul (X (SUC n) x)
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LE]),5,4,8,11,14,19,57,64,74;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. (X:num->A->real) (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x -\n            X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) =\n        simple_expectation p\n         (\\x. X (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) -\n        simple_expectation p\n         (\\x. X n x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,57,64,66,75;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n       (\\x. (X:num->A->real) n x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,19,57,62,63;
              real_le (real_of_num 0)
              (simple_expectation p
              (\x.
                   real_sub
                   (real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
                   (real_mul (X n x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n       (\\x. (X:num->A->real) (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,19,55,56;
              real_le (real_of_num 0)
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. ((X:num->A->real) (SUC n) x - X n x) *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x) =\n        simple_expectation p\n         (\\x. X (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x -\n            X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,50,76;
              real_le (simple_expectation p (stopped_process X tau n))
              (real_add
               (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= c ==> a <= a + c"))),5,4,8,11,14,19,77;
              real_le (simple_expectation p (stopped_process X tau n))
              (simple_expectation p (stopped_process X tau (SUC n))) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n       simple_expectation p (stopped_process X tau n) +\n       simple_expectation p (\\x. (X (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,44,78;
              real_le (simple_expectation p (X 0))
              (simple_expectation p (stopped_process X tau n)) /\
              real_le (simple_expectation p (stopped_process X tau n))
              (simple_expectation p (stopped_process X tau (SUC n))) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,19,79;
              ?y.
                  real_le (simple_expectation p (X 0)) y /\
                  real_le y
                  (simple_expectation p
                  (stopped_process X tau (SUC n))) [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "simple_expectation (p:A prob_space)\n     (stopped_process (X:num->A->real) (tau:A->num) n)")),5,4,8,11,14,19,80;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,8,11,14,19,81;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,18;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),5,4,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")
  ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;
(* Supermartingale optional stopping: upper bound.
   For a simple_supermartingale, E[X^tau_n] <= E[X_0] for all n. *)
let SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
     ==> !n. simple_expectation p (stopped_process X tau n) <=
             simple_expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:761:4:SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE:0", {miz|!(p :(A)prob_space) FF X tau N.
    simple_supermartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             real_le
             (simple_expectation (p :(A)prob_space)
             (stopped_process X tau n))
             (simple_expectation (p :(A)prob_space) (X 0))) [1]
proof
  !FF N tau (p :(A)prob_space) X.
      simple_supermartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               real_le
               (simple_expectation (p :(A)prob_space)
               (stopped_process X tau n))
               (simple_expectation (p :(A)prob_space) (X 0))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let tau be A->num;
    let p be (A)prob_space;
    let X be num->A->real;
    bounded_stopping_time p FF tau N
    ==> simple_supermartingale p FF X
    ==> (!n.
    real_le (simple_expectation p (stopped_process X tau n))
    (simple_expectation p (X 0))) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume simple_supermartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4;
      filtration p FF
      ==> (!n.
               real_le (simple_expectation p (stopped_process X tau n))
               (simple_expectation p (X 0))) [7]
      proof
        assume filtration p FF [8];
        !n. simple_rv p (X n) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4,8;
        (!n. simple_rv p (X n))
        ==> (!n.
                 real_le
                 (simple_expectation p (stopped_process X tau n))
                 (simple_expectation p (X 0))) [10]
        proof
          assume !n. simple_rv p (X n) [11];
          stopping_time p FF tau [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11;
          stopping_time p FF tau
          ==> (!n.
                   real_le
                   (simple_expectation p (stopped_process X tau n))
                   (simple_expectation p (X 0))) [13]
          proof
            assume stopping_time p FF tau [14];
            stopped_process X tau 0 = X 0 [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14;
            simple_expectation p (stopped_process X tau 0) =
            simple_expectation p (X 0) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,8,11,14,15;
            real_le (simple_expectation p (stopped_process X tau 0))
            (simple_expectation p (X 0)) [17] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n     (stopped_process (X:num->A->real) (tau:A->num) 0) =\n     simple_expectation p (X 0)")
  (fun th -> REWRITE_TAC [th; REAL_LE_REFL])),5,4,8,11,14,16;
            !n.
                real_le
                (simple_expectation p (stopped_process X tau n))
                (simple_expectation p (X 0))
                ==> real_le
                    (simple_expectation p
                    (stopped_process X tau (SUC n)))
                    (simple_expectation p (X 0)) [18]
            proof
              let n be num;
              assume real_le
                     (simple_expectation p (stopped_process X tau n))
                     (simple_expectation p (X 0)) [19];
              !x.
                  x IN prob_carrier p
                  ==> stopped_process X tau (SUC n) x =
                      (\x.
                           real_add (stopped_process X tau n x)
                           (real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      x [20]
              proof
                let x be A;
                x IN prob_carrier p
                ==> stopped_process X tau (SUC n) x =
                    (\x.
                         real_add (stopped_process X tau n x)
                         (real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)))
                    x [21]
                proof
                  assume x IN prob_carrier p [22];
                  tau x > n
                  ==> real_sub (stopped_process X tau (SUC n) x)
                      (stopped_process X tau n x) =
                      real_sub (X (SUC n) x) (X n x)
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if T then (real_of_num 1) else (real_of_num 0))) [23]
                  proof
                    assume tau x > n [24];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,22,24;
                  ~(tau x > n)
                  ==> real_sub (stopped_process X tau (SUC n) x)
                      (stopped_process X tau n x) =
                      (real_of_num 0)
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if F then (real_of_num 1) else (real_of_num 0))) [25]
                  proof
                    assume ~(tau x > n) [26];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,22,26;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if tau x > n
                       then (real_of_num 1)
                       else (real_of_num 0))) [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,19,22,23,25;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (if x IN prob_carrier p /\ tau x > n
                       then (real_of_num 1)
                       else (real_of_num 0))) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,19,22,27;
                  real_sub (stopped_process X tau (SUC n) x)
                  (stopped_process X tau n x) =
                  (if tau x > n
                   then real_sub (X (SUC n) x) (X n x)
                   else (real_of_num 0))
                  ==> stopped_process X tau (SUC n) x =
                      real_add (stopped_process X tau n x)
                      (real_mul (real_sub (X (SUC n) x) (X n x))
                      (indicator_fn
                       {y | y IN prob_carrier p /\ tau y > n}
                      x)) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,19,22,28;
                  stopped_process X tau (SUC n) x =
                  real_add (stopped_process X tau n x)
                  (real_mul (real_sub (X (SUC n) x) (X n x))
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x)) [30] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,19,22,29;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,19,22,30;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,19,21;
              simple_expectation p (stopped_process X tau (SUC n)) =
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,19,20;
              simple_rv p (stopped_process X tau n) [32]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS]),5,4,8,11,14,19;
              simple_rv p (X (SUC n)) /\ simple_rv p (X n) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19;
              simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. X n x) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,33;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),5,4,8,11,14,19,34;
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,35,36;
              simple_rv p (\x. real_sub (X (SUC n) x) (X n x)) /\
              simple_rv p
              (\x.
                   indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,37;
              simple_rv p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,38;
              simple_rv p (stopped_process X tau n) /\
              simple_rv p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,32,39;
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))
              ==> simple_expectation p
                  (\x.
                       real_add (stopped_process X tau n x)
                       (real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_add
                  (simple_expectation p (stopped_process X tau n))
                  (simple_expectation p
                  (\x.
                       real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,8,11,14,19;
              (simple_rv p (stopped_process X tau n) /\
               simple_rv p
               (\x.
                    real_mul (real_sub (X (SUC n) x) (X n x))
                    (indicator_fn
                     {y | y IN prob_carrier p /\ tau y > n}
                    x))
               ==> simple_expectation p
                   (\x.
                        real_add (stopped_process X tau n x)
                        (real_mul (real_sub (X (SUC n) x) (X n x))
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x))) =
                   real_add
                   (simple_expectation p (stopped_process X tau n))
                   (simple_expectation p
                   (\x.
                        real_mul (real_sub (X (SUC n) x) (X n x))
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x))))
              ==> simple_expectation p
                  (\x.
                       real_add (stopped_process X tau n x)
                       (real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_add
                  (simple_expectation p (stopped_process X tau n))
                  (simple_expectation p
                  (\x.
                       real_mul (real_sub (X (SUC n) x) (X n x))
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,8,11,14,19,40,41;
              simple_expectation p
              (\x.
                   real_add (stopped_process X tau n x)
                   (real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [43] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n           (tau:A->num) y > n} x"]
        SIMPLE_EXPECTATION_ADD))),5,4,8,11,14,19,42;
              simple_expectation p (stopped_process X tau (SUC n)) =
              real_add (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n        simple_expectation p (\\x. stopped_process X tau n x +\n          (X (SUC n) x - X n x) *\n          indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,31,43;
              !x.
                  x IN prob_carrier p
                  ==> (\x.
                           real_mul (real_sub (X (SUC n) x) (X n x))
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))
                      x =
                      (\x.
                           real_sub
                           (real_mul (X (SUC n) x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))
                           (real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      x [45]
              proof
                let x be A;
                x IN prob_carrier p
                ==> (\x.
                         real_mul (real_sub (X (SUC n) x) (X n x))
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                    x =
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x)))
                    x [46]
                proof
                  assume x IN prob_carrier p [47];
                  !c.
                      real_mul (real_sub (X (SUC n) x) (X n x)) c =
                      real_sub (real_mul (X (SUC n) x) c)
                      (real_mul (X n x) c) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,19,47;
                  real_mul (real_sub (X (SUC n) x) (X n x))
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x) =
                  real_sub
                  (real_mul (X (SUC n) x)
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x))
                  (real_mul (X n x)
                  (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                  x)) [49] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term
      "indicator_fn {y | y IN prob_carrier (p:A prob_space) /\\\n        (tau:A->num) y > n} (x:A)"),
    (parse_term "c:real"))),5,4,8,11,14,19,47,48;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,19,47,49;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,19,46;
              simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) =
              simple_expectation p
              (\x.
                   real_sub
                   (real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
                   (real_mul (X n x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,19,45;
              simple_rv p (X (SUC n)) [51]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19;
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [52]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19;
              simple_rv p (X (SUC n)) /\
              simple_rv p
              (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,51,52;
              simple_rv p (\x. X (SUC n) x) /\
              simple_rv p
              (\x.
                   indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,53;
              simple_rv p
              (\x.
                   real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,54;
              simple_rv p
              (\x.
                   real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
              ==> real_le
                  (simple_expectation p
                  (\x.
                       real_sub
                       (real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))
                       (real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))))
                  (real_of_num 0) [56]
              proof
                assume simple_rv p
                       (\x.
                            real_mul (X (SUC n) x)
                            (indicator_fn
                             {y | y IN prob_carrier p /\ tau y > n}
                            x)) [57];
                simple_rv p (X n) [58]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19,57;
                simple_rv p
                (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [59]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]),5,4,8,11,14,19,57;
                simple_rv p (X n) /\
                simple_rv p
                (indicator_fn {y | y IN prob_carrier p /\ tau y > n}) [60]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,57,58,59;
                simple_rv p (\x. X n x) /\
                simple_rv p
                (\x.
                     indicator_fn
                     {y | y IN prob_carrier p /\ tau y > n}
                     x) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,19,57,60;
                simple_rv p
                (\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}
                     x)) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,19,57,61;
                simple_rv p
                (\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ tau y > n}
                     x))
                ==> real_le
                    (simple_expectation p
                    (\x.
                         real_sub
                         (real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))
                         (real_mul (X n x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\ tau y > n}
                         x))))
                    (real_of_num 0) [63]
                proof
                  assume simple_rv p
                         (\x.
                              real_mul (X n x)
                              (indicator_fn
                               {y | y IN prob_carrier p /\ tau y > n}
                              x)) [64];
                  simple_rv p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) /\
                  simple_rv p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)) [65]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,19,57,64;
                  simple_expectation p
                  (\x.
                       real_sub
                       (real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))
                       (real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) =
                  real_sub
                  (simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_SUB),5,4,8,11,14,19,57,64,65;
                  {x | x IN prob_carrier p /\ tau x > n} IN FF n [67]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,8,11,14,19,57,64;
                  {x | x IN prob_carrier p /\ tau x > n} IN FF n
                  ==> real_le
                      (simple_expectation p
                      (\x.
                           real_mul (X (SUC n) x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x)))
                      (simple_expectation p
                      (\x.
                           real_mul (X n x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ tau y > n}
                           x))) [68]
                  proof
                    assume {x | x IN prob_carrier p /\ tau x > n} IN
                           FF n [69];
                    !n' a.
                        a IN FF n'
                        ==> real_le
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n') x)
                                 (indicator_fn a x)))
                            (simple_expectation p
                            (\x. real_mul (X n' x) (indicator_fn a x))) [70]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4,8,11,14,19,57,64,69;
                    (!n' a.
                         a IN FF n'
                         ==> real_le
                             (simple_expectation p
                             (\x.
                                  real_mul (X (SUC n') x)
                                  (indicator_fn a x)))
                             (simple_expectation p
                             (\x. real_mul (X n' x) (indicator_fn a x))))
                    ==> real_le
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x)))
                        (simple_expectation p
                        (\x.
                             real_mul (X n x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ tau y > n}
                             x))) [71]
                    proof
                      assume !n' a.
                                 a IN FF n'
                                 ==> real_le
                                     (simple_expectation p
                                     (\x.
                                          real_mul (X (SUC n') x)
                                          (indicator_fn a x)))
                                     (simple_expectation p
                                     (\x.
                                          real_mul (X n' x)
                                          (indicator_fn a x))) [72];
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n [73]
                        by ACCEPT_TAC,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,11,14,19,57,64,69,72,73;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n' (a:A->bool). a IN (FF:num->(A->bool)->bool) n' ==>\n        simple_expectation (p:A prob_space)\n          (\\x. (X:num->A->real) (SUC n') x * indicator_fn a x) <=\n        simple_expectation p (\\x. X n' x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,14,19,57,64,69,70,71;
                  real_le
                  (simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x | x IN prob_carrier (p:A prob_space) /\\ (tau:A->num) x > n} IN\n        (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,19,57,64,67,68;
                  real_le
                  (real_sub
                   (simple_expectation p
                   (\x.
                        real_mul (X (SUC n) x)
                        (indicator_fn
                         {y | y IN prob_carrier p /\ tau y > n}
                        x)))
                  (simple_expectation p
                  (\x.
                       real_mul (X n x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ tau y > n}
                       x))))
                  (real_of_num 0) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - b <= &0 <=> a <= b")]),5,4,8,11,14,19,57,64,74;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. (X:num->A->real) (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x -\n            X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) =\n        simple_expectation p\n         (\\x. X (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x) -\n        simple_expectation p\n         (\\x. X n x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,57,64,66,75;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n       (\\x. (X:num->A->real) n x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,19,57,62,63;
              real_le
              (simple_expectation p
              (\x.
                   real_sub
                   (real_mul (X (SUC n) x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))
                   (real_mul (X n x)
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))))
              (real_of_num 0) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n       (\\x. (X:num->A->real) (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x)")
  ASSUME_TAC),5,4,8,11,14,19,55,56;
              real_le
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x)))
              (real_of_num 0) [77] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. ((X:num->A->real) (SUC n) x - X n x) *\n            indicator_fn {y | y IN prob_carrier p /\\ (tau:A->num) y > n} x) =\n        simple_expectation p\n         (\\x. X (SUC n) x *\n            indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x -\n            X n x * indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,50,76;
              real_le
              (real_add
               (simple_expectation p (stopped_process X tau n))
              (simple_expectation p
              (\x.
                   real_mul (real_sub (X (SUC n) x) (X n x))
                   (indicator_fn {y | y IN prob_carrier p /\ tau y > n}
                   x))))
              (simple_expectation p (stopped_process X tau n)) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "c <= &0 ==> a + c <= a"))),5,4,8,11,14,19,77;
              real_le
              (simple_expectation p (stopped_process X tau (SUC n)))
              (simple_expectation p (stopped_process X tau n)) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n       simple_expectation p (stopped_process X tau n) +\n       simple_expectation p (\\x. (X (SUC n) x - X n x) *\n         indicator_fn {y | y IN prob_carrier p /\\ tau y > n} x)")
  SUBST1_TAC),5,4,8,11,14,19,44,78;
              real_le
              (simple_expectation p (stopped_process X tau (SUC n)))
              (simple_expectation p (stopped_process X tau n)) /\
              real_le (simple_expectation p (stopped_process X tau n))
              (simple_expectation p (X 0)) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,19,79,19;
              ?y.
                  real_le
                  (simple_expectation p
                  (stopped_process X tau (SUC n)))
                  y /\
                  real_le y (simple_expectation p (X 0)) [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "simple_expectation (p:A prob_space)\n     (stopped_process (X:num->A->real) (tau:A->num) n)")),5,4,8,11,14,19,80;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,8,11,14,19,81;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,18;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),5,4,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")
  ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Measurability transfers to a larger sub-sigma-algebra *)
let MEASURABLE_WRT_MONO = Miz3_inline.prove
 (`!p:A prob_space G1 G2 X.
     measurable_wrt p G1 X /\ G1 SUBSET G2
     ==> measurable_wrt p G2 X`,
  ("@binding:Probability/martingales.ml:891:4:MEASURABLE_WRT_MONO:0", {miz|!(p:(A)prob_space) G1 G2 X. (measurable_wrt p G1 X /\ G1 SUBSET G2 ==> measurable_wrt p G2 X) by (REWRITE_TAC [measurable_wrt] THEN SET_TAC []);
|miz}));;

(* If-then-else preserves measurability *)
let MEASURABLE_WRT_IF = Miz3_inline.prove
 (`!p:A prob_space G (s:A->bool) f g.
     sub_sigma_algebra p G /\ s IN G /\
     measurable_wrt p G f /\ measurable_wrt p G g
     ==> measurable_wrt p G (\x. if x IN s then f x else g x)`,
  ("@binding:Probability/martingales.ml:898:4:MEASURABLE_WRT_IF:0", {miz|!(p :(A)prob_space) G s f g.
    sub_sigma_algebra (p :(A)prob_space) G /\
    s IN G /\
    measurable_wrt (p :(A)prob_space) G f /\
    measurable_wrt (p :(A)prob_space) G g
    ==> measurable_wrt (p :(A)prob_space) G
        (\x. if x IN s then f x else g x) [1]
proof
  !(p :(A)prob_space) G s f g.
      measurable_wrt (p :(A)prob_space) G g
      ==> measurable_wrt (p :(A)prob_space) G f
      ==> s IN G
      ==> sub_sigma_algebra (p :(A)prob_space) G
      ==> measurable_wrt (p :(A)prob_space) G
          (\x. if x IN s then f x else g x) [2]
  proof
    let p be (A)prob_space;
    let G be (A->bool)->bool;
    let s be A->bool;
    let f g be A->real;
    assume measurable_wrt p G g [3];
    assume measurable_wrt p G f [4];
    assume s IN G [5];
    assume sub_sigma_algebra p G [6];
    !v. {x | x IN prob_carrier p /\ real_le (if x IN s then f x else g x) v} IN G [7]
    proof
      let v be real;
      !x.
          (x IN prob_carrier p /\
           real_le (if x IN s then f x else g x) v) =
          (x IN s /\ x IN prob_carrier p /\ real_le (f x) v \/
           (x IN prob_carrier p /\ ~(x IN s)) /\
           x IN prob_carrier p /\
           real_le (g x) v) [8]
      proof
        let x be A;
        x IN s
        ==> (x IN prob_carrier p /\
             real_le (if x IN s then f x else g x) v) =
            (x IN s /\ x IN prob_carrier p /\ real_le (f x) v \/
             (x IN prob_carrier p /\ ~(x IN s)) /\
             x IN prob_carrier p /\
             real_le (g x) v) [9]
        proof
          assume x IN s [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,10;
        ~(x IN s)
        ==> (x IN prob_carrier p /\
             real_le (if x IN s then f x else g x) v) =
            (x IN s /\ x IN prob_carrier p /\ real_le (f x) v \/
             (x IN prob_carrier p /\ ~(x IN s)) /\
             x IN prob_carrier p /\
             real_le (g x) v) [11]
        proof
          assume ~(x IN s) [12];
          x IN prob_carrier p
          ==> (x IN prob_carrier p /\ real_le (g x) v) =
              (x IN prob_carrier p /\
               x IN prob_carrier p /\
               real_le (g x) v) [13]
          proof
            assume x IN prob_carrier p [14];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,14;
          ~(x IN prob_carrier p)
          ==> (x IN prob_carrier p /\ real_le (g x) v) =
              (x IN prob_carrier p /\
               x IN prob_carrier p /\
               real_le (g x) v) [15]
          proof
            assume ~(x IN prob_carrier p) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3,12,16;
          (x IN prob_carrier p /\ real_le (g x) v) =
          (x IN prob_carrier p /\
           x IN prob_carrier p /\
           real_le (g x) v) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN prob_carrier p")),6,5,4,3,12,13,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,12,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN s")),6,5,4,3,9,11;
      {x | x IN prob_carrier p /\
           real_le (if x IN s then f x else g x) v} =
      s INTER {x | x IN prob_carrier p /\ real_le (f x) v} UNION
      (prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ real_le (g x) v} [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_INTER; IN_DIFF; IN_ELIM_THM]),6,5,4,3,8;
      {x | x IN prob_carrier p /\ real_le (f x) v} IN G [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [measurable_wrt]),6,5,4,3;
      sub_sigma_algebra p G /\
      s IN G /\
      {x | x IN prob_carrier p /\ real_le (f x) v} IN G [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,19;
      ?p'.
          sub_sigma_algebra p' G /\
          s IN G /\
          {x | x IN prob_carrier p /\ real_le (f x) v} IN G [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A prob_space")),6,5,4,3,20;
      s INTER {x | x IN prob_carrier p /\ real_le (f x) v} IN G [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER),6,5,4,3,21;
      sub_sigma_algebra p G /\ s IN G [23]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,3;
      prob_carrier p DIFF s IN G [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL),6,5,4,3,23;
      {x | x IN prob_carrier p /\ real_le (g x) v} IN G [25]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [measurable_wrt]),6,5,4,3;
      prob_carrier p DIFF s IN G /\
      {x | x IN prob_carrier p /\ real_le (g x) v} IN G [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,24,25;
      sub_sigma_algebra p G /\
      prob_carrier p DIFF s IN G /\
      {x | x IN prob_carrier p /\ real_le (g x) v} IN G [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,26;
      ?p'.
          sub_sigma_algebra p' G /\
          prob_carrier p DIFF s IN G /\
          {x | x IN prob_carrier p /\ real_le (g x) v} IN G [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A prob_space")),6,5,4,3,27;
      (prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ real_le (g x) v} IN
      G [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER),6,5,4,3,28;
      s INTER {x | x IN prob_carrier p /\ real_le (f x) v} IN G /\
      (prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ real_le (g x) v} IN
      G [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,22,29;
      sub_sigma_algebra p G /\
      s INTER {x | x IN prob_carrier p /\ real_le (f x) v} IN G /\
      (prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ real_le (g x) v} IN
      G [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,3,30;
      ?p'.
          sub_sigma_algebra p' G /\
          s INTER {x | x IN prob_carrier p /\ real_le (f x) v} IN G /\
          (prob_carrier p DIFF s) INTER
          {x | x IN prob_carrier p /\ real_le (g x) v} IN
          G [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A prob_space")),6,5,4,3,31;
      s INTER {x | x IN prob_carrier p /\ real_le (f x) v} UNION
      (prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ real_le (g x) v} IN
      G [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_UNION),6,5,4,3,32;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ (if x IN s then f x else g x) <= v} =\n     (s INTER {x | x IN prob_carrier p /\\ (f:A->real) x <= v}) UNION\n     ((prob_carrier p DIFF s) INTER\n      {x | x IN prob_carrier p /\\ (g:A->real) x <= v})")
  SUBST1_TAC),6,5,4,3,18,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [measurable_wrt]),6,5,4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* Indicator function of intersection = product of indicators *)
let INDICATOR_FN_INTER = Miz3_inline.prove
 (`!a b (x:A). indicator_fn (a INTER b) x =
                indicator_fn a x * indicator_fn b x`,
  ("@binding:Probability/martingales.ml:930:4:INDICATOR_FN_INTER:0", {miz|!(a :A->bool) b x.
    indicator_fn ((a :A->bool) INTER b) x =
    real_mul (indicator_fn (a :A->bool) x) (indicator_fn b x) [1]
proof
  let a b be A->bool;
  let x be A;
  x IN a
  ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
      real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
      (if x IN b then (real_of_num 1) else (real_of_num 0)) [2]
  proof
    assume x IN a [3];
    x IN b
    ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [4]
    proof
      assume x IN b [5];
      (real_of_num 1) = real_mul (real_of_num 1) (real_of_num 1) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,5;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,6;
    ~(x IN b)
    ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [7]
    proof
      assume ~(x IN b) [8];
      (real_of_num 0) = real_mul (real_of_num 1) (real_of_num 0) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),3,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN b")),3,4,7;
  ~(x IN a)
  ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
      real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
      (if x IN b then (real_of_num 1) else (real_of_num 0)) [10]
  proof
    assume ~(x IN a) [11];
    x IN b
    ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [12]
    proof
      assume x IN b [13];
      (real_of_num 0) = real_mul (real_of_num 0) (real_of_num 1) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),11,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,13,14;
    ~(x IN b)
    ==> (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [15]
    proof
      assume ~(x IN b) [16];
      (real_of_num 0) = real_mul (real_of_num 0) (real_of_num 0) [17]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),11,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),11,16,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN b")),11,12,15;
  (if x IN a /\ x IN b then (real_of_num 1) else (real_of_num 0)) =
  real_mul (if x IN a then (real_of_num 1) else (real_of_num 0))
  (if x IN b then (real_of_num 1) else (real_of_num 0)) [18]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(x:A) IN a")),2,10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [indicator_fn; IN_INTER]),18;
|miz}));;

(* Functions equal on carrier have same measurability *)
let MEASURABLE_WRT_EQ_ON_CARRIER = Miz3_inline.prove
 (`!p:A prob_space G f g.
     measurable_wrt p G g /\
     (!x. x IN prob_carrier p ==> f x = g x)
     ==> measurable_wrt p G f`,
  ("@binding:Probability/martingales.ml:938:4:MEASURABLE_WRT_EQ_ON_CARRIER:0", {miz|!(p:(A)prob_space) G f g. (measurable_wrt p G g /\ (forall x. x IN prob_carrier p ==> f x = g x)
==> measurable_wrt p G f)
proof
  let p be (A)prob_space;
  let G be (A->bool)->bool;
  let f g be A->real;
  assume measurable_wrt p G g /\ (forall x. x IN prob_carrier p ==> f x = g x) [hyp];
  forall v. {x | x IN prob_carrier p /\ f x <= v} IN G [sufficient]
  proof
    let v be real;
    {x | x IN prob_carrier p /\ f x <= v} =
    {x | x IN prob_carrier p /\ g x <= v} [first]
    proof
      forall x.
          x IN prob_carrier p /\ f x <= v <=> x IN prob_carrier p /\ g x <= v [sufficient2]
      proof
        let x be A;
        now [forward]
          assume x IN prob_carrier p /\ f x <= v [hyp2];
          thus x IN prob_carrier p /\ g x <= v by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp2;
        end;
        now [backward]
          assume x IN prob_carrier p /\ g x <= v [hyp3];
          thus x IN prob_carrier p /\ f x <= v by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp3;
        end;
      qed by EQ_TAC, forward, backward;
    qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient2;
    {x | x IN prob_carrier p /\ g x <= v} IN G [second] by ASM_MESON_TAC [measurable_wrt], hyp;
  qed by SUBGOAL_THEN
    `{x:A | x IN prob_carrier p /\ f x <= v} =
       {x | x IN prob_carrier p /\ (g:A->real) x <= v}`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [measurable_wrt], sufficient;
|miz}));;

(* Stopped process is measurable w.r.t. the filtration *)
let STOPPED_PROCESS_MEASURABLE_WRT = Miz3_inline.prove
 (`!p:A prob_space FF X tau.
     adapted p FF X /\ stopping_time p FF tau /\ filtration p FF
     ==> !n. measurable_wrt p (FF n) (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:955:4:STOPPED_PROCESS_MEASURABLE_WRT:0", {miz|!(p :(A)prob_space) FF X tau.
    adapted (p :(A)prob_space) FF X /\
    stopping_time (p :(A)prob_space) FF tau /\
    filtration (p :(A)prob_space) FF
    ==> (!n.
             measurable_wrt (p :(A)prob_space) (FF n)
             (stopped_process X tau n)) [1]
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  filtration p FF
  ==> stopping_time p FF tau
  ==> adapted p FF X
  ==> (!n. measurable_wrt p (FF n) (stopped_process X tau n)) [2]
  proof
    assume filtration p FF [3];
    assume stopping_time p FF tau [4];
    assume adapted p FF X [5];
    stopped_process X tau 0 = X 0 [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,3;
    measurable_wrt p (FF 0) (X 0) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [adapted]),5,4,3;
    measurable_wrt p (FF 0) (stopped_process X tau 0) [8] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "stopped_process (X:num->A->real) (tau:A->num) 0 = X 0")
  SUBST1_TAC),5,4,3,6,7;
    !n.
    measurable_wrt p (FF n) (stopped_process X tau n)
    ==> measurable_wrt p (FF (SUC n)) (stopped_process X tau (SUC n)) [9]
    proof
      let n be num;
      assume measurable_wrt p (FF n) (stopped_process X tau n) [10];
      sub_sigma_algebra p (FF (SUC n)) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [filtration]),5,4,3,10;
      sub_sigma_algebra p (FF (SUC n))
      ==> sub_sigma_algebra p (FF (SUC n)) /\
          {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) /\
          measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x) /\
          measurable_wrt p (FF (SUC n)) (\x. stopped_process X tau n x) [12]
      proof
        assume sub_sigma_algebra p (FF (SUC n)) [13];
        {y | y IN prob_carrier p /\ tau y > n} IN FF n [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,3,10,13;
        {y | y IN prob_carrier p /\ tau y > n} IN FF n
        ==> {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) [15]
        proof
          assume {y | y IN prob_carrier p /\ tau y > n} IN FF n [16];
          n <= SUC n [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),5,4,3,10,13;
          n <= SUC n ==> FF n SUBSET FF (SUC n) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration]),5,4,3,10,13;
          FF n SUBSET FF (SUC n) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n <= SUC n") MP_TAC),5,4,3,10,13,17,18;
          (!x. x IN FF n ==> x IN FF (SUC n))
          ==> {y | y IN prob_carrier p /\ tau y > n} IN FF n
          ==> {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC []),5,4,3,10,13;
          FF n SUBSET FF (SUC n)
          ==> {y | y IN prob_carrier p /\ tau y > n} IN FF n
          ==> {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),5,4,3,10,13,20;
          {y | y IN prob_carrier p /\ tau y > n} IN FF n
          ==> {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) [22] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)")
  MP_TAC),5,4,3,10,13,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "{y:A | y IN prob_carrier p /\\ (tau:A->num) y > n} IN\n        (FF:num->(A->bool)->bool) n")),5,4,3,10,13,16,22;
        {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ (tau:A->num) y > n} IN\n        (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,3,10,13,14,15;
        (!n. measurable_wrt p (FF n) (X n))
        ==> measurable_wrt p (FF (SUC n)) (X (SUC n)) [24]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (DISCH_THEN ((o) ACCEPT_TAC (SPEC (parse_term "SUC n")))),4,3,10,13;
        adapted p FF X ==> measurable_wrt p (FF (SUC n)) (X (SUC n)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [adapted]),4,3,10,13,24;
        measurable_wrt p (FF (SUC n)) (X (SUC n)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "adapted (p:A prob_space) (FF:num->(A->bool)->bool)\n        (X:num->A->real)")),5,4,3,10,13,25;
        measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV ETA_CONV)),5,4,3,10,13,26;
        n <= SUC n [28]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,4,10,13;
        (n <= SUC n ==> FF n SUBSET FF (SUC n))
        ==> FF n SUBSET FF (SUC n) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),5,4,10,13,28;
        (!m n. m <= n ==> FF m SUBSET FF n) ==> FF n SUBSET FF (SUC n) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "SUC n"]))),5,4,10,13,29;
        (!n. sub_sigma_algebra p (FF n)) /\
        (!m n. m <= n ==> FF m SUBSET FF n)
        ==> FF n SUBSET FF (SUC n) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),5,4,10,13,30;
        filtration p FF ==> FF n SUBSET FF (SUC n) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [filtration]),5,4,10,13,31;
        FF n SUBSET FF (SUC n) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")),5,4,3,10,13,32;
        measurable_wrt p (FF n) (stopped_process X tau n) /\
        FF n SUBSET FF (SUC n) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,13,33;
        ?G1.
            measurable_wrt p G1 (stopped_process X tau n) /\
            G1 SUBSET FF (SUC n) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool) n")),5,4,3,10,13,34;
        measurable_wrt p (FF (SUC n)) (stopped_process X tau n) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_WRT_MONO),5,4,3,10,13,35;
        measurable_wrt p (FF (SUC n)) (\x. stopped_process X tau n x) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV ETA_CONV)),5,4,3,10,13,36;
        {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) /\
        measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x) /\
        measurable_wrt p (FF (SUC n)) (\x. stopped_process X tau n x) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,10,13,23,27,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,13,38;
      sub_sigma_algebra p (FF (SUC n)) /\
      {y | y IN prob_carrier p /\ tau y > n} IN FF (SUC n) /\
      measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x) /\
      measurable_wrt p (FF (SUC n)) (\x. stopped_process X tau n x) [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sub_sigma_algebra (p:A prob_space) (FF (SUC n):(A->bool)->bool)")
  ASSUME_TAC),5,4,3,10,11,12;
      measurable_wrt p (FF (SUC n))
      (\x.
           if x IN {y | y IN prob_carrier p /\ tau y > n}
           then X (SUC n) x
           else stopped_process X tau n x) [40]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_WRT_IF),5,4,3,10,39;
      !x.
          x IN prob_carrier p
          ==> stopped_process X tau (SUC n) x =
              (\x.
                   if x IN {y | y IN prob_carrier p /\ tau y > n}
                   then X (SUC n) x
                   else stopped_process X tau n x)
              x [41]
      proof
        let x be A;
        x IN prob_carrier p
        ==> stopped_process X tau (SUC n) x =
            (\x.
                 if x IN {y | y IN prob_carrier p /\ tau y > n}
                 then X (SUC n) x
                 else stopped_process X tau n x)
            x [42]
        proof
          assume x IN prob_carrier p [43];
          tau x > n
          ==> X (MIN (SUC n) (tau x)) x =
              (if tau x > n then X (SUC n) x else X (MIN n (tau x)) x) [44]
          proof
            assume tau x > n [45];
            (if SUC n <= tau x then SUC n else tau x) = SUC n [46]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,10,43,45;
            MIN (SUC n) (tau x) = SUC n [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),5,4,3,10,43,45,46;
            X (SUC n) x = X (SUC n) x [48]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REFL_TAC),5,4,3,10,43,45;
            X (MIN (SUC n) (tau x)) x = X (SUC n) x [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC),5,4,3,10,43,45,47,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,43,45,49;
          ~(tau x > n)
          ==> X (MIN (SUC n) (tau x)) x =
              (if tau x > n then X (SUC n) x else X (MIN n (tau x)) x) [50]
          proof
            assume ~(tau x > n) [51];
            (if SUC n <= tau x then SUC n else tau x) =
            (if n <= tau x then n else tau x) [52]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,10,43,51;
            MIN (SUC n) (tau x) = MIN n (tau x) [53]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),5,4,3,10,43,51,52;
            X (MIN n (tau x)) x = X (MIN n (tau x)) x [54]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REFL_TAC),5,4,3,10,43,51;
            X (MIN (SUC n) (tau x)) x = X (MIN n (tau x)) x [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = MIN n (tau x)")
  SUBST1_TAC),5,4,3,10,43,51,53,54;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,43,51,55;
          X (MIN (SUC n) (tau x)) x =
          (if tau x > n then X (SUC n) x else X (MIN n (tau x)) x) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(tau:A->num) x > n")),5,4,3,10,43,44,50;
          X (MIN (SUC n) (tau x)) x =
          (if x IN prob_carrier p /\ tau x > n
           then X (SUC n) x
           else X (MIN n (tau x)) x) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,10,43,56;
          stopped_process X tau (SUC n) x =
          (if x IN {y | y IN prob_carrier p /\ tau y > n}
           then X (SUC n) x
           else stopped_process X tau n x) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [stopped_process; IN_ELIM_THM]),5,4,3,10,43,57;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,10,43,58;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,10,42;
      measurable_wrt p (FF (SUC n))
      (\x.
           if x IN {y | y IN prob_carrier p /\ tau y > n}
           then X (SUC n) x
           else stopped_process X tau n x) /\
      (!x.
           x IN prob_carrier p
           ==> stopped_process X tau (SUC n) x =
               (\x.
                    if x IN {y | y IN prob_carrier p /\ tau y > n}
                    then X (SUC n) x
                    else stopped_process X tau n x)
               x) [59]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,10,40,41;
      ?g.
          measurable_wrt p (FF (SUC n)) g /\
          (!x.
               x IN prob_carrier p
               ==> stopped_process X tau (SUC n) x = g x) [60]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x:A. if x IN {y | y IN prob_carrier p /\\ (tau:A->num) y > n}\n     then (X:num->A->real) (SUC n) x\n     else stopped_process X tau n x")),5,4,3,10,59;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_WRT_EQ_ON_CARRIER),5,4,3,10,60;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),5,4,3,8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* Stopped process of a simple adapted process is simple adapted *)
let SIMPLE_ADAPTED_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau.
     simple_adapted p FF X /\ stopping_time p FF tau /\ filtration p FF
     ==> simple_adapted p FF (stopped_process X tau)`,
  ("@binding:Probability/martingales.ml:1018:4:SIMPLE_ADAPTED_STOPPED_PROCESS:0", {miz|!(p:(A)prob_space) FF X tau. (simple_adapted p FF X /\ stopping_time p FF tau /\ filtration p FF
==> simple_adapted p FF (stopped_process X tau))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  assume simple_adapted p FF X /\ stopping_time p FF tau /\ filtration p FF [hyp];
  forall n. simple_rv p (X n) [fact]
  proof
    let n be num;
    random_variable p (X n) /\ FINITE {X n x | x IN prob_carrier p} [sufficient7]
    proof
      thus random_variable p (X n)
      proof
        exists G. sub_sigma_algebra p G /\ measurable_wrt p G (X n) [sufficient8]
        proof
          take FF n;
          thus sub_sigma_algebra p (FF n) by ASM_MESON_TAC [filtration], hyp;
          thus measurable_wrt p (FF n) (X n) by ASM_MESON_TAC [simple_adapted; adapted], hyp;
        end;
      qed by MATCH_MP_TAC MEASURABLE_WRT_IMP_RV, sufficient8;
      thus FINITE {X n x | x IN prob_carrier p} by ASM_MESON_TAC [simple_adapted], hyp;
    end;
  qed by REWRITE_TAC [simple_rv], sufficient7;
  forall n. simple_rv p (stopped_process X tau n) [fact2]
  proof
    exists FF.
        (forall n. simple_rv p (X n)) /\
        stopping_time p FF tau /\
        filtration p FF [sufficient6] by (EXISTS_TAC `FF:num->(A->bool)->bool` THEN ASM_REWRITE_TAC []), hyp, fact;
  qed by MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS, sufficient6;
  adapted p FF (stopped_process X tau) /\
  (forall n. FINITE {stopped_process X tau n x | x IN prob_carrier p}) [sufficient]
  proof
    thus adapted p FF (stopped_process X tau)
    proof
      adapted p FF X /\ stopping_time p FF tau /\ filtration p FF [sufficient5]
      proof
        thus adapted p FF X by ASM_MESON_TAC [simple_adapted; adapted], hyp, fact, fact2;
        thus stopping_time p FF tau /\ filtration p FF by ASM_REWRITE_TAC [], hyp;
      end;
      forall n. measurable_wrt p (FF n) (stopped_process X tau n) [sufficient4] by MATCH_MP_TAC STOPPED_PROCESS_MEASURABLE_WRT, sufficient5;
    qed by REWRITE_TAC [adapted], sufficient4;
    thus forall n. FINITE {stopped_process X tau n x | x IN prob_carrier p}
    proof
      let n be num;
      simple_rv p (stopped_process X tau n)
      ==> FINITE {stopped_process X tau n x | x IN prob_carrier p} [sufficient3] by (REWRITE_TAC [simple_rv] THEN MESON_TAC []), hyp, fact;
      (forall n. simple_rv p (stopped_process X tau n))
      ==> FINITE {stopped_process X tau n x | x IN prob_carrier p} [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `n:num`)), hyp, fact, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact2;
  end;
qed by REWRITE_TAC [simple_adapted], sufficient;
|miz}));;

(* Stopped process of a simple_submartingale is a simple_submartingale *)
let SIMPLE_SUBMARTINGALE_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
     ==> simple_submartingale p FF (stopped_process X tau)`,
  ("@binding:Probability/martingales.ml:1052:4:SIMPLE_SUBMARTINGALE_STOPPED_PROCESS:0", {miz|!(p :(A)prob_space) FF X tau N.
    simple_submartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> simple_submartingale (p :(A)prob_space) FF
        (stopped_process X tau) [1]
proof
  !N (p :(A)prob_space) FF X tau.
      simple_submartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> simple_submartingale (p :(A)prob_space) FF
          (stopped_process X tau) [2]
  proof
    let N be num;
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let X be num->A->real;
    let tau be A->num;
    bounded_stopping_time p FF tau N
    ==> simple_submartingale p FF X
    ==> simple_submartingale p FF (stopped_process X tau) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume simple_submartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4;
      filtration p FF
      ==> simple_submartingale p FF (stopped_process X tau) [7]
      proof
        assume filtration p FF [8];
        simple_adapted p FF X [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,8;
        simple_adapted p FF X
        ==> simple_submartingale p FF (stopped_process X tau) [10]
        proof
          assume simple_adapted p FF X [11];
          !n. simple_rv p (X n) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,8,11;
          (!n. simple_rv p (X n))
          ==> simple_submartingale p FF (stopped_process X tau) [13]
          proof
            assume !n. simple_rv p (X n) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> simple_submartingale p FF (stopped_process X tau) [16]
            proof
              assume stopping_time p FF tau [17];
              simple_adapted p FF X /\
              stopping_time p FF tau /\
              filtration p FF [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17;
              simple_adapted p FF (stopped_process X tau) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_ADAPTED_STOPPED_PROCESS),5,4,8,11,14,17,18;
              simple_adapted p FF (stopped_process X tau)
              ==> simple_submartingale p FF (stopped_process X tau) [20]
              proof
                assume simple_adapted p FF (stopped_process X tau) [21];
                (!n. simple_rv p (X n)) /\
                stopping_time p FF tau /\
                filtration p FF [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21;
                ?FF.
                    (!n. simple_rv p (X n)) /\
                    stopping_time p FF tau /\
                    filtration p FF [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "FF:num->(A->bool)->bool")),5,4,8,11,14,17,21,22;
                !n. simple_rv p (stopped_process X tau n) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS),5,4,8,11,14,17,21,23;
                (!n. simple_rv p (stopped_process X tau n))
                ==> simple_submartingale p FF (stopped_process X tau) [25]
                proof
                  assume !n. simple_rv p (stopped_process X tau n) [26];
                  !n a.
                      a IN FF n
                      ==> real_le
                          (simple_expectation p
                          (\x.
                               real_mul (stopped_process X tau n x)
                               (indicator_fn a x)))
                          (simple_expectation p
                          (\x.
                               real_mul
                               (stopped_process X tau (SUC n) x)
                               (indicator_fn a x))) [27]
                  proof
                    let n be num;
                    let a be A->bool;
                    a IN FF n
                    ==> real_le
                        (simple_expectation p
                        (\x.
                             real_mul (stopped_process X tau n x)
                             (indicator_fn a x)))
                        (simple_expectation p
                        (\x.
                             real_mul (stopped_process X tau (SUC n) x)
                             (indicator_fn a x))) [28]
                    proof
                      assume a IN FF n [29];
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n [30]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,8,11,14,17,21,26,29;
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n
                      ==> real_le
                          (simple_expectation p
                          (\x.
                               real_mul (stopped_process X tau n x)
                               (indicator_fn a x)))
                          (simple_expectation p
                          (\x.
                               real_mul
                               (stopped_process X tau (SUC n) x)
                               (indicator_fn a x))) [31]
                      proof
                        assume {y | y IN prob_carrier p /\ tau y > n} IN
                               FF n [32];
                        sub_sigma_algebra p (FF n) [33]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration]),5,4,8,11,14,17,21,26,29,32;
                        sub_sigma_algebra p (FF n)
                        ==> real_le
                            (simple_expectation p
                            (\x.
                                 real_mul (stopped_process X tau n x)
                                 (indicator_fn a x)))
                            (simple_expectation p
                            (\x.
                                 real_mul
                                 (stopped_process X tau (SUC n) x)
                                 (indicator_fn a x))) [34]
                        proof
                          assume sub_sigma_algebra p (FF n) [35];
                          !B.
                              a INTER
                              {y | y IN prob_carrier p /\ tau y > n} =
                              B
                              ==> real_le
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau (SUC n)
                                       x)
                                       (indicator_fn a x))) [36]
                          proof
                            let B be A->bool;
                            assume a INTER
                                   {y | y IN prob_carrier p /\
                                        tau y > n} =
                                   B [37];
                            sub_sigma_algebra p (FF n) /\
                            a IN FF n /\
                            {y | y IN prob_carrier p /\ tau y > n} IN
                            FF n [38]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37;
                            ?p'.
                                sub_sigma_algebra p' (FF n) /\
                                a IN FF n /\
                                {y | y IN prob_carrier p /\ tau y > n} IN
                                FF n [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A prob_space")),5,4,8,11,14,17,21,26,29,32,35,37,38;
                            a INTER
                            {y | y IN prob_carrier p /\ tau y > n} IN
                            FF n [40]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER),5,4,8,11,14,17,21,26,29,32,35,37,39;
                            B IN FF n [41]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),5,4,8,11,14,17,21,26,29,32,35,37,40;
                            B IN FF n
                            ==> real_le
                                (simple_expectation p
                                (\x.
                                     real_mul
                                     (stopped_process X tau n x)
                                     (indicator_fn a x)))
                                (simple_expectation p
                                (\x.
                                     real_mul
                                     (stopped_process X tau (SUC n) x)
                                     (indicator_fn a x))) [42]
                            proof
                              assume B IN FF n [43];
                              !x.
                                  x IN prob_carrier p
                                  ==> (\x.
                                           real_mul
                                           (stopped_process X tau
                                            (SUC n)
                                           x)
                                           (indicator_fn a x))
                                      x =
                                      (\x.
                                           real_add
                                           (real_mul
                                            (stopped_process X tau n x)
                                           (indicator_fn a x))
                                           (real_mul
                                            (real_sub (X (SUC n) x)
                                            (X n x))
                                           (indicator_fn B x)))
                                      x [44]
                              proof
                                let x be A;
                                x IN prob_carrier p
                                ==> (\x.
                                         real_mul
                                         (stopped_process X tau (SUC n)
                                         x)
                                         (indicator_fn a x))
                                    x =
                                    (\x.
                                         real_add
                                         (real_mul
                                          (stopped_process X tau n x)
                                         (indicator_fn a x))
                                         (real_mul
                                          (real_sub (X (SUC n) x)
                                          (X n x))
                                         (indicator_fn B x)))
                                    x [45]
                                proof
                                  assume x IN prob_carrier p [46];
                                  tau x > n
                                  ==> real_sub
                                      (stopped_process X tau (SUC n) x)
                                      (stopped_process X tau n x) =
                                      real_sub (X (SUC n) x) (X n x)
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ T
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [47]
                                  proof
                                    assume tau x > n [48];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,48;
                                  ~(tau x > n)
                                  ==> real_sub
                                      (stopped_process X tau (SUC n) x)
                                      (stopped_process X tau n x) =
                                      (real_of_num 0)
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ F
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [49]
                                  proof
                                    assume ~(tau x > n) [50];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,50;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ tau x > n
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [51]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,47,49;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\
                                          x IN prob_carrier p /\
                                          tau x > n
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [52]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,46,51;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (indicator_fn a x) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (indicator_fn a x))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn
                                       (a INTER
                                        {y | y IN prob_carrier p /\
                                             tau y > n})
                                      x)) [53]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_INTER; IN_ELIM_THM]),5,4,8,11,14,17,21,26,29,32,35,37,43,46,52;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (indicator_fn a x) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (indicator_fn a x))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn B x)) [54]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),5,4,8,11,14,17,21,26,29,32,35,37,43,46,53;
                                  real_mul
                                  (stopped_process X tau (SUC n) x)
                                  (indicator_fn a x) =
                                  real_add
                                  (real_mul (stopped_process X tau n x)
                                  (indicator_fn a x))
                                  (real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn B x)) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,21,26,29,32,35,37,43,46,54;
                                qed
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,46,55;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,45;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (stopped_process X tau (SUC n) x)
                                   (indicator_fn a x)) =
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,26,29,32,35,37,43,44;
                              simple_rv p (stopped_process X tau n) [57]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              sub_sigma_algebra p (FF n) /\ a IN FF n [58]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              ?G. sub_sigma_algebra p G /\ a IN G [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool) n")),5,4,8,11,14,17,21,26,29,32,35,37,43,58;
                              a IN prob_events p [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS),5,4,8,11,14,17,21,26,29,32,35,37,43,59;
                              simple_rv p (indicator_fn a) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),5,4,8,11,14,17,21,26,29,32,35,37,43,60;
                              simple_rv p (stopped_process X tau n) /\
                              simple_rv p (indicator_fn a) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,57,61;
                              simple_rv p
                              (\x. stopped_process X tau n x) /\
                              simple_rv p (\x. indicator_fn a x) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,62;
                              simple_rv p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,63;
                              simple_rv p (X (SUC n)) /\
                              simple_rv p (X n) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              simple_rv p (\x. X (SUC n) x) /\
                              simple_rv p (\x. X n x) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,65;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),5,4,8,11,14,17,21,26,29,32,35,37,43,66;
                              sub_sigma_algebra p (FF n) /\ B IN FF n [68]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              ?G. sub_sigma_algebra p G /\ B IN G [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool) n")),5,4,8,11,14,17,21,26,29,32,35,37,43,68;
                              B IN prob_events p [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS),5,4,8,11,14,17,21,26,29,32,35,37,43,69;
                              simple_rv p (indicator_fn B) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),5,4,8,11,14,17,21,26,29,32,35,37,43,70;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) /\
                              simple_rv p (indicator_fn B) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,67,71;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) /\
                              simple_rv p (\x. indicator_fn B x) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,72;
                              simple_rv p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,73;
                              simple_rv p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)) /\
                              simple_rv p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,64,74;
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)))
                              ==> simple_expectation p
                                  (\x.
                                       real_add
                                       (real_mul
                                        (stopped_process X tau n x)
                                       (indicator_fn a x))
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn B x))) =
                                  real_add
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn B x))) [76]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              (simple_rv p
                               (\x.
                                    real_mul
                                    (stopped_process X tau n x)
                                    (indicator_fn a x)) /\
                               simple_rv p
                               (\x.
                                    real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn B x))
                               ==> simple_expectation p
                                   (\x.
                                        real_add
                                        (real_mul
                                         (stopped_process X tau n x)
                                        (indicator_fn a x))
                                        (real_mul
                                         (real_sub (X (SUC n) x)
                                         (X n x))
                                        (indicator_fn B x))) =
                                   real_add
                                   (simple_expectation p
                                   (\x.
                                        real_mul
                                        (stopped_process X tau n x)
                                        (indicator_fn a x)))
                                   (simple_expectation p
                                   (\x.
                                        real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                        (indicator_fn B x))))
                              ==> simple_expectation p
                                  (\x.
                                       real_add
                                       (real_mul
                                        (stopped_process X tau n x)
                                       (indicator_fn a x))
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn B x))) =
                                  real_add
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn B x))) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,75,76;
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term
          "\\x:A. stopped_process (X:num->A->real) (tau:A->num) n x *\n            indicator_fn (a:A->bool) x";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) *\n            indicator_fn (B:A->bool) x"]
        SIMPLE_EXPECTATION_ADD))),5,4,8,11,14,17,21,26,29,32,35,37,43,77;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (stopped_process X tau (SUC n) x)
                                   (indicator_fn a x)) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n       (\\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *\n            indicator_fn (a:A->bool) x) =\n      simple_expectation p\n       (\\x. stopped_process X tau n x * indicator_fn a x +\n            (X (SUC n) x - X n x) * indicator_fn (B:A->bool) x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,56,78;
                              !x.
                                  x IN prob_carrier p
                                  ==> (\x.
                                           real_mul
                                           (real_sub (X (SUC n) x)
                                           (X n x))
                                           (indicator_fn B x))
                                      x =
                                      (\x.
                                           real_sub
                                           (real_mul (X (SUC n) x)
                                           (indicator_fn B x))
                                           (real_mul (X n x)
                                           (indicator_fn B x)))
                                      x [80]
                              proof
                                let x be A;
                                x IN prob_carrier p
                                ==> (\x.
                                         real_mul
                                         (real_sub (X (SUC n) x)
                                         (X n x))
                                         (indicator_fn B x))
                                    x =
                                    (\x.
                                         real_sub
                                         (real_mul (X (SUC n) x)
                                         (indicator_fn B x))
                                         (real_mul (X n x)
                                         (indicator_fn B x)))
                                    x [81]
                                proof
                                  assume x IN prob_carrier p [82];
                                  !c.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      c =
                                      real_sub
                                      (real_mul (X (SUC n) x) c)
                                      (real_mul (X n x) c) [83]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,82;
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn B x) =
                                  real_sub
                                  (real_mul (X (SUC n) x)
                                  (indicator_fn B x))
                                  (real_mul (X n x) (indicator_fn B x)) [84]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "indicator_fn (B:A->bool) (x:A)"), (parse_term "c:real"))),5,4,8,11,14,17,21,26,29,32,35,37,43,82,83;
                                qed
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,82,84;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,81;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) =
                              simple_expectation p
                              (\x.
                                   real_sub
                                   (real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                                   (real_mul (X n x)
                                   (indicator_fn B x))) [85]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,26,29,32,35,37,43,80;
                              simple_rv p (X (SUC n)) [86]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              simple_rv p (X (SUC n)) /\
                              simple_rv p (indicator_fn B) [87]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,86,71;
                              simple_rv p (\x. X (SUC n) x) /\
                              simple_rv p (\x. indicator_fn B x) [88]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,87;
                              simple_rv p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn B x)) [89]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,88;
                              simple_rv p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                              ==> real_le (real_of_num 0)
                                  (simple_expectation p
                                  (\x.
                                       real_sub
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x))
                                       (real_mul (X n x)
                                       (indicator_fn B x)))) [90]
                              proof
                                assume simple_rv p
                                       (\x.
                                            real_mul (X (SUC n) x)
                                            (indicator_fn B x)) [91];
                                simple_rv p (X n) [92]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,91;
                                simple_rv p (X n) /\
                                simple_rv p (indicator_fn B) [93]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,92,71;
                                simple_rv p (\x. X n x) /\
                                simple_rv p (\x. indicator_fn B x) [94]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,93;
                                simple_rv p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn B x)) [95]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,91,94;
                                simple_rv p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn B x))
                                ==> real_le (real_of_num 0)
                                    (simple_expectation p
                                    (\x.
                                         real_sub
                                         (real_mul (X (SUC n) x)
                                         (indicator_fn B x))
                                         (real_mul (X n x)
                                         (indicator_fn B x)))) [96]
                                proof
                                  assume simple_rv p
                                         (\x.
                                              real_mul (X n x)
                                              (indicator_fn B x)) [97];
                                  simple_rv p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x)) /\
                                  simple_rv p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x)) [98]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97;
                                  simple_expectation p
                                  (\x.
                                       real_sub
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x))
                                       (real_mul (X n x)
                                       (indicator_fn B x))) =
                                  real_sub
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x))) [99]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_SUB),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,98;
                                  !n' s.
                                      s IN FF n'
                                      ==> real_le
                                          (simple_expectation p
                                          (\x.
                                               real_mul (X n' x)
                                               (indicator_fn s x)))
                                          (simple_expectation p
                                          (\x.
                                               real_mul (X (SUC n') x)
                                               (indicator_fn s x))) [100]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97;
                                  (!n' s.
                                       s IN FF n'
                                       ==> real_le
                                           (simple_expectation p
                                           (\x.
                                                real_mul (X n' x)
                                                (indicator_fn s x)))
                                           (simple_expectation p
                                           (\x.
                                                real_mul (X (SUC n') x)
                                                (indicator_fn s x))))
                                  ==> real_le
                                      (simple_expectation p
                                      (\x.
                                           real_mul (X n x)
                                           (indicator_fn B x)))
                                      (simple_expectation p
                                      (\x.
                                           real_mul (X (SUC n) x)
                                           (indicator_fn B x))) [101]
                                  proof
                                    assume !n' s.
                                               s IN FF n'
                                               ==> real_le
                                                   (simple_expectation
                                                    p
                                                   (\x.
                                                        real_mul
                                                        (X n' x)
                                                        (indicator_fn s
                                                        x)))
                                                   (simple_expectation
                                                    p
                                                   (\x.
                                                        real_mul
                                                        (X (SUC n') x)
                                                        (indicator_fn s
                                                        x))) [102];
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,102,43;
                                  real_le
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x))) [103] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n' (s:A->bool). s IN (FF:num->(A->bool)->bool) n' ==>\n     simple_expectation (p:A prob_space)\n       (\\x. (X:num->A->real) n' x * indicator_fn s x) <=\n     simple_expectation p (\\x. X (SUC n') x * indicator_fn s x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,100,101;
                                  real_le (real_of_num 0)
                                  (real_sub
                                   (simple_expectation p
                                   (\x.
                                        real_mul (X (SUC n) x)
                                        (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x)))) [104]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LE]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,103;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x -\n           X n x * indicator_fn B x) =\n     simple_expectation p (\\x. X (SUC n) x * indicator_fn B x) -\n     simple_expectation p (\\x. X n x * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,99,104;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n    (\\x. (X:num->A->real) n x * indicator_fn (B:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,95,96;
                              real_le (real_of_num 0)
                              (simple_expectation p
                              (\x.
                                   real_sub
                                   (real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                                   (real_mul (X n x)
                                   (indicator_fn B x)))) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n    (\\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,89,90;
                              real_le (real_of_num 0)
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. ((X:num->A->real) (SUC n) x - X n x) *\n           indicator_fn (B:A->bool) x) =\n     simple_expectation p (\\x. X (SUC n) x * indicator_fn B x -\n                                X n x * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,85,105;
                              real_le
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (real_add
                               (simple_expectation p
                               (\x.
                                    real_mul
                                    (stopped_process X tau n x)
                                    (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)))) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= c ==> a <= a + c"))),5,4,8,11,14,17,21,26,29,32,35,37,43,106;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *\n           indicator_fn (a:A->bool) x) =\n     simple_expectation p\n      (\\x. stopped_process X tau n x * indicator_fn a x) +\n     simple_expectation p\n      (\\x. (X (SUC n) x - X n x) * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,79,107;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(B:A->bool) IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,41,42;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "B = (a:A->bool) INTER\n    {y | y IN prob_carrier (p:A prob_space) /\\ (tau:A->num) y > n}")),5,4,8,11,14,17,21,26,29,32,35,36;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sub_sigma_algebra (p:A prob_space)\n    ((FF:num->(A->bool)->bool) n)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,33,34;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ (tau:A->num) y > n} IN\n     (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,30,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,8,11,14,17,21,26,28;
                  filtration p FF /\
                  simple_adapted p FF (stopped_process X tau) /\
                  (!n. simple_rv p (stopped_process X tau n)) /\
                  (!n a.
                       a IN FF n
                       ==> real_le
                           (simple_expectation p
                           (\x.
                                real_mul (stopped_process X tau n x)
                                (indicator_fn a x)))
                           (simple_expectation p
                           (\x.
                                real_mul
                                (stopped_process X tau (SUC n) x)
                                (indicator_fn a x)))) [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [simple_submartingale]),5,4,8,11,14,17,21,26,108;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. simple_rv (p:A prob_space)\n    (stopped_process (X:num->A->real) (tau:A->num) n)")
  ASSUME_TAC),5,4,8,11,14,17,21,24,25;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_adapted (p:A prob_space) FF\n    (stopped_process (X:num->A->real) (tau:A->num))")
  ASSUME_TAC),5,4,8,11,14,17,19,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "simple_adapted (p:A prob_space) FF (X:num->A->real)")
  ASSUME_TAC),5,4,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")
  ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Stopped process of a simple_supermartingale is a simple_supermartingale *)
let SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
     ==> simple_supermartingale p FF (stopped_process X tau)`,
  ("@binding:Probability/martingales.ml:1202:4:SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS:0", {miz|!(p :(A)prob_space) FF X tau N.
    simple_supermartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> simple_supermartingale (p :(A)prob_space) FF
        (stopped_process X tau) [1]
proof
  !N (p :(A)prob_space) FF X tau.
      simple_supermartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> simple_supermartingale (p :(A)prob_space) FF
          (stopped_process X tau) [2]
  proof
    let N be num;
    let p be (A)prob_space;
    let FF be num->(A->bool)->bool;
    let X be num->A->real;
    let tau be A->num;
    bounded_stopping_time p FF tau N
    ==> simple_supermartingale p FF X
    ==> simple_supermartingale p FF (stopped_process X tau) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume simple_supermartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4;
      filtration p FF
      ==> simple_supermartingale p FF (stopped_process X tau) [7]
      proof
        assume filtration p FF [8];
        simple_adapted p FF X [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4,8;
        simple_adapted p FF X
        ==> simple_supermartingale p FF (stopped_process X tau) [10]
        proof
          assume simple_adapted p FF X [11];
          !n. simple_rv p (X n) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4,8,11;
          (!n. simple_rv p (X n))
          ==> simple_supermartingale p FF (stopped_process X tau) [13]
          proof
            assume !n. simple_rv p (X n) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> simple_supermartingale p FF (stopped_process X tau) [16]
            proof
              assume stopping_time p FF tau [17];
              simple_adapted p FF X /\
              stopping_time p FF tau /\
              filtration p FF [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17;
              simple_adapted p FF (stopped_process X tau) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_ADAPTED_STOPPED_PROCESS),5,4,8,11,14,17,18;
              simple_adapted p FF (stopped_process X tau)
              ==> simple_supermartingale p FF (stopped_process X tau) [20]
              proof
                assume simple_adapted p FF (stopped_process X tau) [21];
                (!n. simple_rv p (X n)) /\
                stopping_time p FF tau /\
                filtration p FF [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21;
                ?FF.
                    (!n. simple_rv p (X n)) /\
                    stopping_time p FF tau /\
                    filtration p FF [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "FF:num->(A->bool)->bool")),5,4,8,11,14,17,21,22;
                !n. simple_rv p (stopped_process X tau n) [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS),5,4,8,11,14,17,21,23;
                (!n. simple_rv p (stopped_process X tau n))
                ==> simple_supermartingale p FF (stopped_process X tau) [25]
                proof
                  assume !n. simple_rv p (stopped_process X tau n) [26];
                  !n a.
                      a IN FF n
                      ==> real_le
                          (simple_expectation p
                          (\x.
                               real_mul
                               (stopped_process X tau (SUC n) x)
                               (indicator_fn a x)))
                          (simple_expectation p
                          (\x.
                               real_mul (stopped_process X tau n x)
                               (indicator_fn a x))) [27]
                  proof
                    let n be num;
                    let a be A->bool;
                    a IN FF n
                    ==> real_le
                        (simple_expectation p
                        (\x.
                             real_mul (stopped_process X tau (SUC n) x)
                             (indicator_fn a x)))
                        (simple_expectation p
                        (\x.
                             real_mul (stopped_process X tau n x)
                             (indicator_fn a x))) [28]
                    proof
                      assume a IN FF n [29];
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n [30]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE]),5,4,8,11,14,17,21,26,29;
                      {y | y IN prob_carrier p /\ tau y > n} IN FF n
                      ==> real_le
                          (simple_expectation p
                          (\x.
                               real_mul
                               (stopped_process X tau (SUC n) x)
                               (indicator_fn a x)))
                          (simple_expectation p
                          (\x.
                               real_mul (stopped_process X tau n x)
                               (indicator_fn a x))) [31]
                      proof
                        assume {y | y IN prob_carrier p /\ tau y > n} IN
                               FF n [32];
                        sub_sigma_algebra p (FF n) [33]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration]),5,4,8,11,14,17,21,26,29,32;
                        sub_sigma_algebra p (FF n)
                        ==> real_le
                            (simple_expectation p
                            (\x.
                                 real_mul
                                 (stopped_process X tau (SUC n) x)
                                 (indicator_fn a x)))
                            (simple_expectation p
                            (\x.
                                 real_mul (stopped_process X tau n x)
                                 (indicator_fn a x))) [34]
                        proof
                          assume sub_sigma_algebra p (FF n) [35];
                          !B.
                              a INTER
                              {y | y IN prob_carrier p /\ tau y > n} =
                              B
                              ==> real_le
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau (SUC n)
                                       x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x))) [36]
                          proof
                            let B be A->bool;
                            assume a INTER
                                   {y | y IN prob_carrier p /\
                                        tau y > n} =
                                   B [37];
                            sub_sigma_algebra p (FF n) /\
                            a IN FF n /\
                            {y | y IN prob_carrier p /\ tau y > n} IN
                            FF n [38]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37;
                            ?p'.
                                sub_sigma_algebra p' (FF n) /\
                                a IN FF n /\
                                {y | y IN prob_carrier p /\ tau y > n} IN
                                FF n [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:A prob_space")),5,4,8,11,14,17,21,26,29,32,35,37,38;
                            a INTER
                            {y | y IN prob_carrier p /\ tau y > n} IN
                            FF n [40]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER),5,4,8,11,14,17,21,26,29,32,35,37,39;
                            B IN FF n [41]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),5,4,8,11,14,17,21,26,29,32,35,37,40;
                            B IN FF n
                            ==> real_le
                                (simple_expectation p
                                (\x.
                                     real_mul
                                     (stopped_process X tau (SUC n) x)
                                     (indicator_fn a x)))
                                (simple_expectation p
                                (\x.
                                     real_mul
                                     (stopped_process X tau n x)
                                     (indicator_fn a x))) [42]
                            proof
                              assume B IN FF n [43];
                              !x.
                                  x IN prob_carrier p
                                  ==> (\x.
                                           real_mul
                                           (stopped_process X tau
                                            (SUC n)
                                           x)
                                           (indicator_fn a x))
                                      x =
                                      (\x.
                                           real_add
                                           (real_mul
                                            (stopped_process X tau n x)
                                           (indicator_fn a x))
                                           (real_mul
                                            (real_sub (X (SUC n) x)
                                            (X n x))
                                           (indicator_fn B x)))
                                      x [44]
                              proof
                                let x be A;
                                x IN prob_carrier p
                                ==> (\x.
                                         real_mul
                                         (stopped_process X tau (SUC n)
                                         x)
                                         (indicator_fn a x))
                                    x =
                                    (\x.
                                         real_add
                                         (real_mul
                                          (stopped_process X tau n x)
                                         (indicator_fn a x))
                                         (real_mul
                                          (real_sub (X (SUC n) x)
                                          (X n x))
                                         (indicator_fn B x)))
                                    x [45]
                                proof
                                  assume x IN prob_carrier p [46];
                                  tau x > n
                                  ==> real_sub
                                      (stopped_process X tau (SUC n) x)
                                      (stopped_process X tau n x) =
                                      real_sub (X (SUC n) x) (X n x)
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ T
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [47]
                                  proof
                                    assume tau x > n [48];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,48;
                                  ~(tau x > n)
                                  ==> real_sub
                                      (stopped_process X tau (SUC n) x)
                                      (stopped_process X tau n x) =
                                      (real_of_num 0)
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ F
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [49]
                                  proof
                                    assume ~(tau x > n) [50];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,50;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\ tau x > n
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [51]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,46,47,49;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (if x IN a
                                       then (real_of_num 1)
                                       else (real_of_num 0)))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (if x IN a /\
                                          x IN prob_carrier p /\
                                          tau x > n
                                       then (real_of_num 1)
                                       else (real_of_num 0))) [52]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,46,51;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (indicator_fn a x) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (indicator_fn a x))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn
                                       (a INTER
                                        {y | y IN prob_carrier p /\
                                             tau y > n})
                                      x)) [53]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_INTER; IN_ELIM_THM]),5,4,8,11,14,17,21,26,29,32,35,37,43,46,52;
                                  real_sub
                                  (stopped_process X tau (SUC n) x)
                                  (stopped_process X tau n x) =
                                  (if tau x > n
                                   then real_sub (X (SUC n) x) (X n x)
                                   else (real_of_num 0))
                                  ==> real_mul
                                      (stopped_process X tau (SUC n) x)
                                      (indicator_fn a x) =
                                      real_add
                                      (real_mul
                                       (stopped_process X tau n x)
                                      (indicator_fn a x))
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn B x)) [54]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),5,4,8,11,14,17,21,26,29,32,35,37,43,46,53;
                                  real_mul
                                  (stopped_process X tau (SUC n) x)
                                  (indicator_fn a x) =
                                  real_add
                                  (real_mul (stopped_process X tau n x)
                                  (indicator_fn a x))
                                  (real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn B x)) [55]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,21,26,29,32,35,37,43,46,54;
                                qed
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,46,55;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,45;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (stopped_process X tau (SUC n) x)
                                   (indicator_fn a x)) =
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [56]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,26,29,32,35,37,43,44;
                              simple_rv p (stopped_process X tau n) [57]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              sub_sigma_algebra p (FF n) /\ a IN FF n [58]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              ?G. sub_sigma_algebra p G /\ a IN G [59]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool) n")),5,4,8,11,14,17,21,26,29,32,35,37,43,58;
                              a IN prob_events p [60]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS),5,4,8,11,14,17,21,26,29,32,35,37,43,59;
                              simple_rv p (indicator_fn a) [61]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),5,4,8,11,14,17,21,26,29,32,35,37,43,60;
                              simple_rv p (stopped_process X tau n) /\
                              simple_rv p (indicator_fn a) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,57,61;
                              simple_rv p
                              (\x. stopped_process X tau n x) /\
                              simple_rv p (\x. indicator_fn a x) [63]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,62;
                              simple_rv p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,63;
                              simple_rv p (X (SUC n)) /\
                              simple_rv p (X n) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              simple_rv p (\x. X (SUC n) x) /\
                              simple_rv p (\x. X n x) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,65;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_SUB),5,4,8,11,14,17,21,26,29,32,35,37,43,66;
                              sub_sigma_algebra p (FF n) /\ B IN FF n [68]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              ?G. sub_sigma_algebra p G /\ B IN G [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool) n")),5,4,8,11,14,17,21,26,29,32,35,37,43,68;
                              B IN prob_events p [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS),5,4,8,11,14,17,21,26,29,32,35,37,43,69;
                              simple_rv p (indicator_fn B) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),5,4,8,11,14,17,21,26,29,32,35,37,43,70;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) /\
                              simple_rv p (indicator_fn B) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,67,71;
                              simple_rv p
                              (\x. real_sub (X (SUC n) x) (X n x)) /\
                              simple_rv p (\x. indicator_fn B x) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,72;
                              simple_rv p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,73;
                              simple_rv p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)) /\
                              simple_rv p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,64,74;
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)))
                              ==> simple_expectation p
                                  (\x.
                                       real_add
                                       (real_mul
                                        (stopped_process X tau n x)
                                       (indicator_fn a x))
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn B x))) =
                                  real_add
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn B x))) [76]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              (simple_rv p
                               (\x.
                                    real_mul
                                    (stopped_process X tau n x)
                                    (indicator_fn a x)) /\
                               simple_rv p
                               (\x.
                                    real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn B x))
                               ==> simple_expectation p
                                   (\x.
                                        real_add
                                        (real_mul
                                         (stopped_process X tau n x)
                                        (indicator_fn a x))
                                        (real_mul
                                         (real_sub (X (SUC n) x)
                                         (X n x))
                                        (indicator_fn B x))) =
                                   real_add
                                   (simple_expectation p
                                   (\x.
                                        real_mul
                                        (stopped_process X tau n x)
                                        (indicator_fn a x)))
                                   (simple_expectation p
                                   (\x.
                                        real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                        (indicator_fn B x))))
                              ==> simple_expectation p
                                  (\x.
                                       real_add
                                       (real_mul
                                        (stopped_process X tau n x)
                                       (indicator_fn a x))
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn B x))) =
                                  real_add
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (stopped_process X tau n x)
                                       (indicator_fn a x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn B x))) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,75,76;
                              simple_expectation p
                              (\x.
                                   real_add
                                   (real_mul
                                    (stopped_process X tau n x)
                                   (indicator_fn a x))
                                   (real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term
          "\\x:A. stopped_process (X:num->A->real) (tau:A->num) n x *\n            indicator_fn (a:A->bool) x";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) *\n            indicator_fn (B:A->bool) x"]
        SIMPLE_EXPECTATION_ADD))),5,4,8,11,14,17,21,26,29,32,35,37,43,77;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (stopped_process X tau (SUC n) x)
                                   (indicator_fn a x)) =
                              real_add
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))) [79] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n       (\\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *\n            indicator_fn (a:A->bool) x) =\n      simple_expectation p\n       (\\x. stopped_process X tau n x * indicator_fn a x +\n            (X (SUC n) x - X n x) * indicator_fn (B:A->bool) x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,56,78;
                              !x.
                                  x IN prob_carrier p
                                  ==> (\x.
                                           real_mul
                                           (real_sub (X (SUC n) x)
                                           (X n x))
                                           (indicator_fn B x))
                                      x =
                                      (\x.
                                           real_sub
                                           (real_mul (X (SUC n) x)
                                           (indicator_fn B x))
                                           (real_mul (X n x)
                                           (indicator_fn B x)))
                                      x [80]
                              proof
                                let x be A;
                                x IN prob_carrier p
                                ==> (\x.
                                         real_mul
                                         (real_sub (X (SUC n) x)
                                         (X n x))
                                         (indicator_fn B x))
                                    x =
                                    (\x.
                                         real_sub
                                         (real_mul (X (SUC n) x)
                                         (indicator_fn B x))
                                         (real_mul (X n x)
                                         (indicator_fn B x)))
                                    x [81]
                                proof
                                  assume x IN prob_carrier p [82];
                                  !c.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      c =
                                      real_sub
                                      (real_mul (X (SUC n) x) c)
                                      (real_mul (X n x) c) [83]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,82;
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn B x) =
                                  real_sub
                                  (real_mul (X (SUC n) x)
                                  (indicator_fn B x))
                                  (real_mul (X n x) (indicator_fn B x)) [84]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "indicator_fn (B:A->bool) (x:A)"), (parse_term "c:real"))),5,4,8,11,14,17,21,26,29,32,35,37,43,82,83;
                                qed
                                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,82,84;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,21,26,29,32,35,37,43,81;
                              simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)) =
                              simple_expectation p
                              (\x.
                                   real_sub
                                   (real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                                   (real_mul (X n x)
                                   (indicator_fn B x))) [85]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),5,4,8,11,14,17,21,26,29,32,35,37,43,80;
                              simple_rv p (X (SUC n)) [86]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43;
                              simple_rv p (X (SUC n)) /\
                              simple_rv p (indicator_fn B) [87]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,86,71;
                              simple_rv p (\x. X (SUC n) x) /\
                              simple_rv p (\x. indicator_fn B x) [88]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,87;
                              simple_rv p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn B x)) [89]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,88;
                              simple_rv p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                              ==> real_le
                                  (simple_expectation p
                                  (\x.
                                       real_sub
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x))
                                       (real_mul (X n x)
                                       (indicator_fn B x))))
                                  (real_of_num 0) [90]
                              proof
                                assume simple_rv p
                                       (\x.
                                            real_mul (X (SUC n) x)
                                            (indicator_fn B x)) [91];
                                simple_rv p (X n) [92]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,91;
                                simple_rv p (X n) /\
                                simple_rv p (indicator_fn B) [93]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,92,71;
                                simple_rv p (\x. X n x) /\
                                simple_rv p (\x. indicator_fn B x) [94]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,93;
                                simple_rv p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn B x)) [95]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,8,11,14,17,21,26,29,32,35,37,43,91,94;
                                simple_rv p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn B x))
                                ==> real_le
                                    (simple_expectation p
                                    (\x.
                                         real_sub
                                         (real_mul (X (SUC n) x)
                                         (indicator_fn B x))
                                         (real_mul (X n x)
                                         (indicator_fn B x))))
                                    (real_of_num 0) [96]
                                proof
                                  assume simple_rv p
                                         (\x.
                                              real_mul (X n x)
                                              (indicator_fn B x)) [97];
                                  simple_rv p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x)) /\
                                  simple_rv p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x)) [98]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97;
                                  simple_expectation p
                                  (\x.
                                       real_sub
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x))
                                       (real_mul (X n x)
                                       (indicator_fn B x))) =
                                  real_sub
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x))) [99]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_SUB),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,98;
                                  !n' s.
                                      s IN FF n'
                                      ==> real_le
                                          (simple_expectation p
                                          (\x.
                                               real_mul (X (SUC n') x)
                                               (indicator_fn s x)))
                                          (simple_expectation p
                                          (\x.
                                               real_mul (X n' x)
                                               (indicator_fn s x))) [100]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [simple_supermartingale]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97;
                                  (!n' s.
                                       s IN FF n'
                                       ==> real_le
                                           (simple_expectation p
                                           (\x.
                                                real_mul (X (SUC n') x)
                                                (indicator_fn s x)))
                                           (simple_expectation p
                                           (\x.
                                                real_mul (X n' x)
                                                (indicator_fn s x))))
                                  ==> real_le
                                      (simple_expectation p
                                      (\x.
                                           real_mul (X (SUC n) x)
                                           (indicator_fn B x)))
                                      (simple_expectation p
                                      (\x.
                                           real_mul (X n x)
                                           (indicator_fn B x))) [101]
                                  proof
                                    assume !n' s.
                                               s IN FF n'
                                               ==> real_le
                                                   (simple_expectation
                                                    p
                                                   (\x.
                                                        real_mul
                                                        (X (SUC n') x)
                                                        (indicator_fn s
                                                        x)))
                                                   (simple_expectation
                                                    p
                                                   (\x.
                                                        real_mul
                                                        (X n' x)
                                                        (indicator_fn s
                                                        x))) [102];
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,102,43;
                                  real_le
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x))) [103] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n' (s:A->bool). s IN (FF:num->(A->bool)->bool) n' ==>\n     simple_expectation (p:A prob_space)\n       (\\x. (X:num->A->real) (SUC n') x * indicator_fn s x) <=\n     simple_expectation p (\\x. X n' x * indicator_fn s x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,100,101;
                                  real_le
                                  (real_sub
                                   (simple_expectation p
                                   (\x.
                                        real_mul (X (SUC n) x)
                                        (indicator_fn B x)))
                                  (simple_expectation p
                                  (\x.
                                       real_mul (X n x)
                                       (indicator_fn B x))))
                                  (real_of_num 0) [104]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "a - b <= &0 <=> a <= b")]),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,103;
                                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x -\n           X n x * indicator_fn B x) =\n     simple_expectation p (\\x. X (SUC n) x * indicator_fn B x) -\n     simple_expectation p (\\x. X n x * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,97,99,104;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n    (\\x. (X:num->A->real) n x * indicator_fn (B:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,91,95,96;
                              real_le
                              (simple_expectation p
                              (\x.
                                   real_sub
                                   (real_mul (X (SUC n) x)
                                   (indicator_fn B x))
                                   (real_mul (X n x)
                                   (indicator_fn B x))))
                              (real_of_num 0) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_rv (p:A prob_space)\n    (\\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,89,90;
                              real_le
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x)))
                              (real_of_num 0) [106] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. ((X:num->A->real) (SUC n) x - X n x) *\n           indicator_fn (B:A->bool) x) =\n     simple_expectation p (\\x. X (SUC n) x * indicator_fn B x -\n                                X n x * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,85,105;
                              real_le
                              (real_add
                               (simple_expectation p
                               (\x.
                                    real_mul
                                    (stopped_process X tau n x)
                                    (indicator_fn a x)))
                              (simple_expectation p
                              (\x.
                                   real_mul
                                   (real_sub (X (SUC n) x) (X n x))
                                   (indicator_fn B x))))
                              (simple_expectation p
                              (\x.
                                   real_mul (stopped_process X tau n x)
                                   (indicator_fn a x))) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "c <= &0 ==> a + c <= a"))),5,4,8,11,14,17,21,26,29,32,35,37,43,106;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *\n           indicator_fn (a:A->bool) x) =\n     simple_expectation p\n      (\\x. stopped_process X tau n x * indicator_fn a x) +\n     simple_expectation p\n      (\\x. (X (SUC n) x - X n x) * indicator_fn B x)")
  SUBST1_TAC),5,4,8,11,14,17,21,26,29,32,35,37,43,79,107;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(B:A->bool) IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,35,37,41,42;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "B = (a:A->bool) INTER\n    {y | y IN prob_carrier (p:A prob_space) /\\ (tau:A->num) y > n}")),5,4,8,11,14,17,21,26,29,32,35,36;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sub_sigma_algebra (p:A prob_space)\n    ((FF:num->(A->bool)->bool) n)")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,32,33,34;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ (tau:A->num) y > n} IN\n     (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,21,26,29,30,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,8,11,14,17,21,26,28;
                  filtration p FF /\
                  simple_adapted p FF (stopped_process X tau) /\
                  (!n. simple_rv p (stopped_process X tau n)) /\
                  (!n a.
                       a IN FF n
                       ==> real_le
                           (simple_expectation p
                           (\x.
                                real_mul
                                (stopped_process X tau (SUC n) x)
                                (indicator_fn a x)))
                           (simple_expectation p
                           (\x.
                                real_mul (stopped_process X tau n x)
                                (indicator_fn a x)))) [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,21,26,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [simple_supermartingale]),5,4,8,11,14,17,21,26,108;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. simple_rv (p:A prob_space)\n    (stopped_process (X:num->A->real) (tau:A->num) n)")
  ASSUME_TAC),5,4,8,11,14,17,21,24,25;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_adapted (p:A prob_space) FF\n    (stopped_process (X:num->A->real) (tau:A->num))")
  ASSUME_TAC),5,4,8,11,14,17,19,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "simple_adapted (p:A prob_space) FF (X:num->A->real)")
  ASSUME_TAC),5,4,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "filtration (p:A prob_space) (FF:num->(A->bool)->bool)")
  ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Stopped process of a simple_martingale is a simple_martingale *)
let SIMPLE_MARTINGALE_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
     simple_martingale p FF X /\ bounded_stopping_time p FF tau N
     ==> simple_martingale p FF (stopped_process X tau)`,
  ("@binding:Probability/martingales.ml:1341:4:SIMPLE_MARTINGALE_STOPPED_PROCESS:0", {miz|!(p:(A)prob_space) FF X tau N. (simple_martingale p FF X /\ bounded_stopping_time p FF tau N
==> simple_martingale p FF (stopped_process X tau))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  let N be num;
  assume simple_martingale p FF X /\ bounded_stopping_time p FF tau N [hyp];
  simple_submartingale p FF (stopped_process X tau) /\
  simple_supermartingale p FF (stopped_process X tau) [sufficient]
  proof
    thus simple_submartingale p FF (stopped_process X tau)
    proof
      simple_submartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient5] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIMPLE_MARTINGALE_IMP_SUBMARTINGALE]), hyp;
      exists N.
          simple_submartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient4] by EXISTS_TAC `N:num`, hyp, sufficient5;
    qed by MATCH_MP_TAC SIMPLE_SUBMARTINGALE_STOPPED_PROCESS, sufficient4;
    thus simple_supermartingale p FF (stopped_process X tau)
    proof
      simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE]), hyp;
      exists N.
          simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient2] by EXISTS_TAC `N:num`, hyp, sufficient3;
    qed by MATCH_MP_TAC SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS, sufficient2;
  end;
qed by REWRITE_TAC [SIMPLE_MARTINGALE_SUB_SUPER], sufficient;
|miz}));;

(* Localized simple_submartingale increasing: E[X_m * 1_a] <= E[X_n * 1_a]
   for a IN FF m and m <= n *)
let SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING = Miz3_inline.prove
 (`!p:A prob_space FF X m n a.
     simple_submartingale p FF X /\ a IN FF m /\ m <= n
     ==> simple_expectation p (\x. X m x * indicator_fn a x) <=
         simple_expectation p (\x. X n x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:1356:4:SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING:0", {miz|!(p:(A)prob_space) FF X m n a. (simple_submartingale p FF X /\ a IN FF m /\ m <= n
==> simple_expectation p (\x. X m x * indicator_fn a x) <=
    simple_expectation p (\x. X n x * indicator_fn a x))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let m n be num;
  let a be A->bool;
  assume simple_submartingale p FF X /\ a IN FF m /\ m <= n [hyp];
  exists k. n = m + k [first]
  proof
    take n - m;
  qed by ASM_ARITH_TAC, hyp;
  now [second]
    let k be num;
    assume n = m + k [hyp2];
    thus simple_expectation p (\x. X m x * indicator_fn a x) <=
    simple_expectation p (\x. X n x * indicator_fn a x)
    proof
      simple_expectation p (\x. X m x * indicator_fn a x) <=
      simple_expectation p (\x. X (m + 0) x * indicator_fn a x) [base] by (REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC), hyp, hyp2;
      now [step]
        let j be num;
        assume simple_expectation p (\x. X m x * indicator_fn a x) <=
        simple_expectation p (\x. X (m + j) x * indicator_fn a x) [hyp3];
        thus simple_expectation p (\x. X m x * indicator_fn a x) <=
        simple_expectation p (\x. X (m + SUC j) x * indicator_fn a x)
        proof
          exists y.
              simple_expectation p (\x. X m x * indicator_fn a x) <= y /\
              y <=
              simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [sufficient4]
          proof
            take simple_expectation p (\x. X (m + j) x * indicator_fn a x);
            thus simple_expectation p (\x. X m x * indicator_fn a x) <=
            simple_expectation p (\x. X (m + j) x * indicator_fn a x) by ASM_REWRITE_TAC [], hyp3;
            thus simple_expectation p (\x. X (m + j) x * indicator_fn a x) <=
            simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x)
            proof
              a IN FF (m + j) [first2]
              proof
                FF m SUBSET FF (m + j) [first3]
                proof
                  (m <= m + j ==> FF m SUBSET FF (m + j)) ==> FF m SUBSET FF (m + j) [sufficient9] by (DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC), hyp, hyp2, hyp3;
                  (forall m n. m <= n ==> FF m SUBSET FF n) ==> FF m SUBSET FF (m + j) [sufficient8] by DISCH_THEN ((o) MP_TAC (SPECL [`m:num`; `m + j:num`])), hyp, hyp2, hyp3, sufficient9;
                  (forall n. sub_sigma_algebra p (FF n)) /\
                  (forall m n. m <= n ==> FF m SUBSET FF n)
                  ==> FF m SUBSET FF (m + j) [sufficient7] by DISCH_THEN ((o) MP_TAC CONJUNCT2), hyp, hyp2, hyp3, sufficient8;
                  ((forall n. sub_sigma_algebra p (FF n)) /\
                   (forall m n. m <= n ==> FF m SUBSET FF n)) /\
                  simple_adapted p FF X /\
                  (forall n. simple_rv p (X n)) /\
                  (forall n a.
                       a IN FF n
                       ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
                           simple_expectation p (\x. X (SUC n) x * indicator_fn a x))
                  ==> FF m SUBSET FF (m + j) [sufficient6] by DISCH_THEN ((o) MP_TAC CONJUNCT1), hyp, hyp2, hyp3, sufficient7;
                  simple_submartingale p FF X ==> FF m SUBSET FF (m + j) [sufficient5] by REWRITE_TAC [simple_submartingale; filtration], sufficient6;
                qed by MATCH_MP_TAC, sufficient5, hyp;
                FF m SUBSET FF (m + j) ==> a IN FF (m + j) [second2]
                proof
                  a IN FF m ==> FF m SUBSET FF (m + j) ==> a IN FF (m + j) [sufficient10] by (REWRITE_TAC [SUBSET] THEN MESON_TAC []), hyp, hyp2, hyp3;
                qed by MATCH_MP_TAC, sufficient10, hyp;
              qed by SUBGOAL_THEN `(FF:num->(A->bool)->bool) m SUBSET FF (m + j)`
                MP_TAC, hyp, hyp2, hyp3, first3, second2;
              a IN FF (m + j)
              ==> simple_expectation p (\x. X (m + j) x * indicator_fn a x) <=
                  simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [second3]
              proof
                assume a IN FF (m + j) [hyp4];
                (forall n a.
                     a IN FF n
                     ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
                         simple_expectation p (\x. X (SUC n) x * indicator_fn a x))
                ==> simple_expectation p (\x. X (m + j) x * indicator_fn a x) <=
                    simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [sufficient13] by (DISCH_THEN
                  ((o) MP_TAC (SPECL [`m + j:num`; `a:A->bool`])) THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4;
                filtration p FF /\
                simple_adapted p FF X /\
                (forall n. simple_rv p (X n)) /\
                (forall n a.
                     a IN FF n
                     ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
                         simple_expectation p (\x. X (SUC n) x * indicator_fn a x))
                ==> simple_expectation p (\x. X (m + j) x * indicator_fn a x) <=
                    simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [sufficient12] by DISCH_THEN ((o) ((o) MP_TAC last) CONJUNCTS), hyp, hyp2, hyp3, hyp4, sufficient13;
                simple_submartingale p FF X
                ==> simple_expectation p (\x. X (m + j) x * indicator_fn a x) <=
                    simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [sufficient11] by REWRITE_TAC [simple_submartingale], sufficient12;
              qed by MATCH_MP_TAC, sufficient11, hyp;
            qed by SUBGOAL_THEN `(a:A->bool) IN (FF:num->(A->bool)->bool) (m + j)`
              (fun th -> MP_TAC th), hyp, hyp2, hyp3, first2, second3;
          end;
          simple_expectation p (\x. X m x * indicator_fn a x) <=
          simple_expectation p (\x. X (SUC (m + j)) x * indicator_fn a x) [sufficient3] by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
        qed by REWRITE_TAC [ADD_CLAUSES], sufficient3;
      end;
      forall j.
          simple_expectation p (\x. X m x * indicator_fn a x) <=
          simple_expectation p (\x. X (m + j) x * indicator_fn a x) [sufficient2] by INDUCT_TAC, base, step;
      simple_expectation p (\x. X m x * indicator_fn a x) <=
      simple_expectation p (\x. X (m + k) x * indicator_fn a x) [sufficient] by SPEC_TAC (`k:num`, `j:num`), hyp, hyp2, sufficient2;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient;
  end;
qed by SUBGOAL_THEN `?k. n = m + k:num` CHOOSE_TAC, hyp, first, second;
|miz}));;

(* Running maximum of a process *)
let running_max = define
  `(running_max (X:num->A->real) 0 x = X 0 x) /\
   (running_max X (SUC n) x = real_max (running_max X n x) (X (SUC n) x))`;;


(* Helper: real_max a b >= c iff a >= c or b >= c *)
let REAL_MAX_GE = Miz3_inline.prove
 (`!a b c:real. real_max a b >= c <=> a >= c \/ b >= c`,
  ("@binding:Probability/martingales.ml:1402:4:REAL_MAX_GE:0", {miz|!a b c. real_ge (real_max a b) c = (real_ge a c \/ real_ge b c) [1]
proof
  let a b c be real;
  real_le a b ==> real_le c b = (real_le c a \/ real_le c b) [2]
  proof
    assume real_le a b [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [REAL_LE_TRANS; REAL_NOT_LE; REAL_LT_IMP_LE]),3;
  ~real_le a b ==> real_le c a = (real_le c a \/ real_le c b) [4]
  proof
    assume ~real_le a b [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [REAL_LE_TRANS; REAL_NOT_LE; REAL_LT_IMP_LE]),5;
  real_le c (if real_le a b then b else a) =
  (real_le c a \/ real_le c b) [6]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_max; real_ge]),6;
|miz}));;


(* Level set {X >= c} is in sub-sigma-algebra when X is measurable_wrt *)
let MEASURABLE_WRT_GE = Miz3_inline.prove
 (`!p:A prob_space G X c.
     sub_sigma_algebra p G /\ measurable_wrt p G X
     ==> {x | x IN prob_carrier p /\ X x >= c} IN G`,
  ("@binding:Probability/martingales.ml:1410:4:MEASURABLE_WRT_GE:0", {miz|!(p:(A)prob_space) G X c. (sub_sigma_algebra p G /\ measurable_wrt p G X
==> {x | x IN prob_carrier p /\ X x >= c} IN G)
proof
  let p be (A)prob_space;
  let G be (A->bool)->bool;
  let X be A->real;
  let c be real;
  assume sub_sigma_algebra p G /\ measurable_wrt p G X [hyp];
  {x | x IN prob_carrier p /\ X x >= c} =
  UNIONS G DIFF {x | x IN prob_carrier p /\ X x < c} [first]
  proof
    UNIONS G = prob_carrier p [first2] by ASM_MESON_TAC [sub_sigma_algebra], hyp;
    {x | x IN prob_carrier p /\ X x >= c} =
    prob_carrier p DIFF {x | x IN prob_carrier p /\ X x < c} [second] by SET_TAC [REAL_ARITH `!x c:real. x >= c <=> ~(x < c)`], hyp;
  qed by SUBGOAL_THEN `UNIONS (G:(A->bool)->bool) = prob_carrier p`
    SUBST1_TAC, hyp, first2, second;
  UNIONS G DIFF {x | x IN prob_carrier p /\ X x < c} IN G [second2]
  proof
    sigma_algebra G /\ {x | x IN prob_carrier p /\ X x < c} IN G [sufficient]
    proof
      thus sigma_algebra G by ASM_MESON_TAC [sub_sigma_algebra], hyp;
      thus {x | x IN prob_carrier p /\ X x < c} IN G
      proof
        sigma_algebra G /\
        {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)} SUBSET
        G /\
        COUNTABLE
        {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)} [sufficient3]
        proof
          thus sigma_algebra G by ASM_MESON_TAC [sub_sigma_algebra], hyp;
          thus {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)} SUBSET
          G /\
          COUNTABLE
          {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)}
          proof
            thus {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)} SUBSET
            G
            proof
              now [sufficient7]
                let s be A->bool;
                thus (exists n. s = {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)})
                ==> s IN G
                proof
                  assume exists n. s = {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} [given];
                  consider n such that s = {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} [given_fact] by MESON_TAC, given;
                  (IN) {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} =
                  (IN) {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} [sufficient13] by (AP_TERM_TAC THEN REWRITE_TAC [EXTENSION; IN_ELIM_THM]), hyp, given_fact;
                  {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G <=>
                  {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G [sufficient12] by AP_THM_TAC, hyp, given_fact, sufficient13;
                  {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G
                  ==> {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G [sufficient11] by MATCH_MP_TAC EQ_IMP, sufficient12;
                  (forall v. {x | x IN prob_carrier p /\ X x <= v} IN G)
                  ==> {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G [sufficient10] by DISCH_THEN ((o) MP_TAC (SPEC `c - inv(&n + &1)`)), hyp, given_fact, sufficient11;
                  measurable_wrt p G X
                  ==> {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G [sufficient9] by REWRITE_TAC [measurable_wrt], sufficient10;
                  {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} IN G [sufficient8] by MATCH_MP_TAC, sufficient9, hyp;
                qed by ASM_REWRITE_TAC [], hyp, given_fact, sufficient8;
              end;
              forall x.
                  (exists n.
                       x = {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)})
                  ==> x IN G [sufficient6] by X_GEN_TAC `s:A->bool`, hyp, sufficient7;
            qed by REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_UNIV], sufficient6;
            thus COUNTABLE
            {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)}
            proof
              COUNTABLE (:num) [sufficient5] by REWRITE_TAC [NUM_COUNTABLE];
              COUNTABLE
              (IMAGE (\n. {x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)})
              (:num)) [sufficient4] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient5;
            qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient4;
          end;
        end;
        UNIONS
        {{x | x IN prob_carrier p /\ X x <= c - inv (&n + &1)} | n IN (:num)} IN
        G [sufficient2] by MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE, sufficient3;
      qed by REWRITE_TAC [OPEN_HALFLINE_AS_UNION], sufficient2;
    end;
  qed by MATCH_MP_TAC SIGMA_ALGEBRA_COMPL, sufficient;
qed by SUBGOAL_THEN
  `{x:A | x IN prob_carrier p /\ X x >= c} =
     UNIONS G DIFF {x | x IN prob_carrier p /\ X x < c}`
  SUBST1_TAC, hyp, first, second2;
|miz}));;

(* {running_max X n >= c} is in FF n for adapted X *)
let RUNNING_MAX_EXCEEDS_IN_FILTRATION = Miz3_inline.prove
 (`!p:A prob_space FF X c n.
     filtration p FF /\ adapted p FF X
     ==> {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF n`,
  ("@binding:Probability/martingales.ml:1444:4:RUNNING_MAX_EXCEEDS_IN_FILTRATION:0", {miz|!(p:(A)prob_space) FF X c n. (filtration p FF /\ adapted p FF X
==> {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF n)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let c be real;
  let n be num;
  assume filtration p FF /\ adapted p FF X [hyp];
  {x | x IN prob_carrier p /\ running_max X 0 x >= c} IN FF 0 [base]
  proof
    sub_sigma_algebra p (FF 0) /\ measurable_wrt p (FF 0) (\x. X 0 x) [sufficient3]
    proof
      thus sub_sigma_algebra p (FF 0) by ASM_MESON_TAC [filtration], hyp;
      thus measurable_wrt p (FF 0) (\x. X 0 x)
      proof
        adapted p FF X ==> measurable_wrt p (FF 0) (X 0) [sufficient5] by (REWRITE_TAC [adapted] THEN DISCH_THEN (fun th -> REWRITE_TAC [th])), hyp;
        measurable_wrt p (FF 0) (X 0) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
      qed by REWRITE_TAC [ETA_AX], sufficient4;
    end;
    {x | x IN prob_carrier p /\ X 0 x >= c} IN FF 0 [sufficient2] by MATCH_MP_TAC MEASURABLE_WRT_GE, sufficient3;
  qed by REWRITE_TAC [running_max], sufficient2;
  now [step2]
    let n be num;
    assume {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF n [hyp2];
    thus {x | x IN prob_carrier p /\ running_max X (SUC n) x >= c} IN FF (SUC n)
    proof
      {x | x IN prob_carrier p /\ running_max X (SUC n) x >= c} =
      {x | x IN prob_carrier p /\ running_max X n x >= c} UNION
      {x | x IN prob_carrier p /\ X (SUC n) x >= c} [first] by (REWRITE_TAC [EXTENSION; IN_UNION; IN_ELIM_THM; running_max; REAL_MAX_GE] THEN MESON_TAC []), hyp, hyp2;
      {x | x IN prob_carrier p /\ running_max X n x >= c} UNION
      {x | x IN prob_carrier p /\ X (SUC n) x >= c} IN
      FF (SUC n) [second]
      proof
        sigma_algebra (FF (SUC n)) /\
        {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF (SUC n) /\
        {x | x IN prob_carrier p /\ X (SUC n) x >= c} IN FF (SUC n) [sufficient6]
        proof
          thus sigma_algebra (FF (SUC n)) by ASM_MESON_TAC [filtration; sub_sigma_algebra], hyp, hyp2;
          thus {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF (SUC n) /\
          {x | x IN prob_carrier p /\ X (SUC n) x >= c} IN FF (SUC n)
          proof
            thus {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF (SUC n)
            proof
              FF n SUBSET FF (SUC n) [first2] by ASM_MESON_TAC [filtration; LE; LE_REFL], hyp, hyp2;
              FF n SUBSET FF (SUC n)
              ==> {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF (SUC n) [second2] by ASM SET_TAC [], hyp, hyp2;
            qed by SUBGOAL_THEN `(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)`
              MP_TAC, hyp, hyp2, first2, second2;
            thus {x | x IN prob_carrier p /\ X (SUC n) x >= c} IN FF (SUC n)
            proof
              sub_sigma_algebra p (FF (SUC n)) /\
              measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x) [sufficient7]
              proof
                thus sub_sigma_algebra p (FF (SUC n)) by ASM_MESON_TAC [filtration], hyp, hyp2;
                thus measurable_wrt p (FF (SUC n)) (\x. X (SUC n) x)
                proof
                  adapted p FF X ==> measurable_wrt p (FF (SUC n)) (X (SUC n)) [sufficient9] by (REWRITE_TAC [adapted] THEN DISCH_THEN (fun th -> REWRITE_TAC [th])), hyp, hyp2;
                  measurable_wrt p (FF (SUC n)) (X (SUC n)) [sufficient8] by MATCH_MP_TAC, sufficient9, hyp;
                qed by REWRITE_TAC [ETA_AX], sufficient8;
              end;
            qed by MATCH_MP_TAC MEASURABLE_WRT_GE, sufficient7;
          end;
        end;
      qed by MATCH_MP_TAC SIGMA_ALGEBRA_UNION, sufficient6;
    qed by SUBGOAL_THEN
      `{x:A | x IN prob_carrier p /\ running_max X (SUC n) x >= c} =
          {x | x IN prob_carrier p /\ running_max X n x >= c} UNION
          {x | x IN prob_carrier p /\ X (SUC n) x >= c}`
      SUBST1_TAC, hyp, hyp2, first, second;
  end;
  forall n. {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF n [sufficient] by INDUCT_TAC, base, step2;
qed by SPEC_TAC (`n:num`, `n:num`), hyp, sufficient;
|miz}));;


(* Indicator of disjoint union decomposes as sum *)
let INDICATOR_FN_DISJOINT_UNION = Miz3_inline.prove
 (`!a b (x:A). DISJOINT a b
     ==> indicator_fn (a UNION b) x = indicator_fn a x + indicator_fn b x`,
  ("@binding:Probability/martingales.ml:1480:4:INDICATOR_FN_DISJOINT_UNION:0", {miz|!(a :A->bool) b x.
    DISJOINT (a :A->bool) b
    ==> indicator_fn ((a :A->bool) UNION b) x =
        real_add (indicator_fn (a :A->bool) x) (indicator_fn b x) [1]
proof
  let a b be A->bool;
  let x be A;
  (!x. ~(x IN a /\ x IN b))
  ==> (if x IN a \/ x IN b then (real_of_num 1) else (real_of_num 0)) =
      real_add (if x IN a then (real_of_num 1) else (real_of_num 0))
      (if x IN b then (real_of_num 1) else (real_of_num 0)) [2]
  proof
    assume !x. ~(x IN a /\ x IN b) [3];
    x IN a
    ==> (if x IN a \/ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_add (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [4]
    proof
      assume x IN a [5];
      x IN b
      ==> (if x IN a \/ x IN b
           then (real_of_num 1)
           else (real_of_num 0)) =
          real_add
          (if x IN a then (real_of_num 1) else (real_of_num 0))
          (if x IN b then (real_of_num 1) else (real_of_num 0)) [6]
      proof
        assume x IN b [7];
        (real_of_num 1) = real_add (real_of_num 1) (real_of_num 1) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),3,5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,7,8;
      ~(x IN b)
      ==> (if x IN a \/ x IN b
           then (real_of_num 1)
           else (real_of_num 0)) =
          real_add
          (if x IN a then (real_of_num 1) else (real_of_num 0))
          (if x IN b then (real_of_num 1) else (real_of_num 0)) [9]
      proof
        assume ~(x IN b) [10];
        (real_of_num 1) = real_add (real_of_num 1) (real_of_num 0) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (TRY REAL_ARITH_TAC),3,5,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN b")),3,5,6,9;
    ~(x IN a)
    ==> (if x IN a \/ x IN b then (real_of_num 1) else (real_of_num 0)) =
    real_add (if x IN a then (real_of_num 1) else (real_of_num 0))
    (if x IN b then (real_of_num 1) else (real_of_num 0)) [12]
    proof
      assume ~(x IN a) [13];
      x IN b
      ==> (if x IN a \/ x IN b
           then (real_of_num 1)
           else (real_of_num 0)) =
          real_add
          (if x IN a then (real_of_num 1) else (real_of_num 0))
          (if x IN b then (real_of_num 1) else (real_of_num 0)) [14]
      proof
        assume x IN b [15];
        (real_of_num 1) = real_add (real_of_num 0) (real_of_num 1) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (TRY REAL_ARITH_TAC),3,13,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,15,16;
      ~(x IN b)
      ==> (if x IN a \/ x IN b
           then (real_of_num 1)
           else (real_of_num 0)) =
          real_add
          (if x IN a then (real_of_num 1) else (real_of_num 0))
          (if x IN b then (real_of_num 1) else (real_of_num 0)) [17]
      proof
        assume ~(x IN b) [18];
        (real_of_num 0) = real_add (real_of_num 0) (real_of_num 0) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (TRY REAL_ARITH_TAC),3,13,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,13,18,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN b")),3,13,14,17;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN a")),3,4,12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [DISJOINT; indicator_fn; IN_UNION; IN_INTER; EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;



(* Doob's maximal inequality - strong form *)
(* c * P(max_{k<=n} X_k >= c) <= E[X_n * 1_{max_{k<=n} X_k >= c}] *)
let SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG = Miz3_inline.prove
 (`!p:A prob_space FF X c n.
     simple_submartingale p FF X /\ &0 < c /\
     (!m x. x IN prob_carrier p ==> &0 <= X m x)
     ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
         simple_expectation p
           (\x. X n x * indicator_fn
                  {y | y IN prob_carrier p /\ running_max X n y >= c} x)`,
  ("@binding:Probability/martingales.ml:1494:4:SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG:0", {miz|!(p :(A)prob_space) FF X c n.
    simple_submartingale (p :(A)prob_space) FF X /\
    real_lt (real_of_num 0) c /\
    (!m x.
         x IN prob_carrier (p :(A)prob_space)
         ==> real_le (real_of_num 0) (X m x))
    ==> real_le
        (real_mul c
        (prob (p :(A)prob_space)
        {x | x IN prob_carrier (p :(A)prob_space) /\
             real_ge (running_max X n x) c}))
        (simple_expectation (p :(A)prob_space)
        (\x.
             real_mul (X n x)
             (indicator_fn
              {y | y IN prob_carrier (p :(A)prob_space) /\
                   real_ge (running_max X n y) c}
             x))) [1]
proof
  !FF (p :(A)prob_space) X c.
      simple_submartingale (p :(A)prob_space) FF X /\
      real_lt (real_of_num 0) c /\
      (!m x.
           x IN prob_carrier (p :(A)prob_space)
           ==> real_le (real_of_num 0) (X m x))
      ==> (!n.
               real_le
               (real_mul c
               (prob (p :(A)prob_space)
               {x | x IN prob_carrier (p :(A)prob_space) /\
                    real_ge (running_max X n x) c}))
               (simple_expectation (p :(A)prob_space)
               (\x.
                    real_mul (X n x)
                    (indicator_fn
                     {y | y IN prob_carrier (p :(A)prob_space) /\
                          real_ge (running_max X n y) c}
                    x)))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    let c be real;
    (!m x. x IN prob_carrier p ==> real_le (real_of_num 0) (X m x))
    ==> real_lt (real_of_num 0) c
    ==> simple_submartingale p FF X
    ==> (!n.
    real_le
    (real_mul c
    (prob p {x | x IN prob_carrier p /\ real_ge (running_max X n x) c}))
    (simple_expectation p
    (\x.
        real_mul (X n x)
        (indicator_fn
         {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
        x)))) [3]
    proof
      assume !m x.
                 x IN prob_carrier p
                 ==> real_le (real_of_num 0) (X m x) [4];
      assume real_lt (real_of_num 0) c [5];
      assume simple_submartingale p FF X [6];
      filtration p FF [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),6,5,4;
      filtration p FF
      ==> (!n.
               real_le
               (real_mul c
               (prob p
               {x | x IN prob_carrier p /\
                    real_ge (running_max X n x) c}))
               (simple_expectation p
               (\x.
                    real_mul (X n x)
                    (indicator_fn
                     {y | y IN prob_carrier p /\
                          real_ge (running_max X n y) c}
                    x)))) [8]
      proof
        assume filtration p FF [9];
        adapted p FF X [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale; simple_adapted]),6,5,4,9;
        adapted p FF X
        ==> (!n.
                 real_le
                 (real_mul c
                 (prob p
                 {x | x IN prob_carrier p /\
                      real_ge (running_max X n x) c}))
                 (simple_expectation p
                 (\x.
                      real_mul (X n x)
                      (indicator_fn
                       {y | y IN prob_carrier p /\
                            real_ge (running_max X n y) c}
                      x)))) [11]
        proof
          assume adapted p FF X [12];
          !n. simple_rv p (X n) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),6,5,4,9,12;
          (!n. simple_rv p (X n))
          ==> (!n.
                   real_le
                   (real_mul c
                   (prob p
                   {x | x IN prob_carrier p /\
                        real_ge (running_max X n x) c}))
                   (simple_expectation p
                   (\x.
                        real_mul (X n x)
                        (indicator_fn
                         {y | y IN prob_carrier p /\
                              real_ge (running_max X n y) c}
                        x)))) [14]
          proof
            assume !n. simple_rv p (X n) [15];
            random_variable p (X 0) [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     ACCEPT_TAC
       (CONJUNCT1 (REWRITE_RULE [simple_rv] (SPEC (parse_term "0") th))))),6,5,4,9,12,15;
            random_variable p (\y. X 0 y) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,16;
            {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
            prob_events p [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RV_PREIMAGE_GE),6,5,4,9,12,15,17;
            {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
            prob_events p
            ==> real_le
                (real_mul c
                (prob p {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
                (simple_expectation p
                (\x.
                     real_mul (X 0 x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                     x))) [19]
            proof
              assume {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
                     prob_events p [20];
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
              prob_events p [21] by ACCEPT_TAC,20;
              simple_rv p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),6,5,4,9,12,15,20,21;
              simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) =
              real_mul c
              (simple_expectation p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c})) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL),6,5,4,9,12,15,20,22;
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
              prob_events p [24] by ACCEPT_TAC,20;
              simple_expectation p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) =
              prob p {y | y IN prob_carrier p /\ real_ge (X 0 y) c} [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR),6,5,4,9,12,15,20,24;
              real_mul c
              (simple_expectation p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c})) =
              real_mul c
              (prob p {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,9,12,15,20,25;
              simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) =
              real_mul c
              (prob p {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [27] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n          (\\x. c * indicator_fn {y | y IN prob_carrier p /\\ X 0 y >= c} x) =\n        c * simple_expectation p\n              (indicator_fn {y | y IN prob_carrier p /\\ X 0 y >= c})")
  SUBST1_TAC),6,5,4,9,12,15,20,23,26;
              real_le
              (real_mul c
              (prob p {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
              (real_mul c
              (prob p {y | y IN prob_carrier p /\ real_ge (X 0 y) c})) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),6,5,4,9,12,15,20;
              real_le
              (real_mul c
              (prob p {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
              (simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. c * indicator_fn {y | y IN prob_carrier p /\\ X 0 y >= c} x) =\n       c * prob p {y | y IN prob_carrier p /\\ X 0 y >= c}")
  SUBST1_TAC),6,5,4,9,12,15,20,27,28;
              simple_rv p (\x. c) [30]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SIMPLE_RV_CONST]),6,5,4,9,12,15,20;
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
              prob_events p [31] by ACCEPT_TAC,20;
              simple_rv p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),6,5,4,9,12,15,20,31;
              simple_rv p (\x. c) /\
              simple_rv p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [33]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,20,30,32;
              simple_rv p (\x. c) /\
              simple_rv p
              (\x.
                   indicator_fn
                   {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,20,33;
              simple_rv p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,9,12,15,20,34;
              simple_rv p (X 0) [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,20;
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c} IN
              prob_events p [37] by ACCEPT_TAC,20;
              simple_rv p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),6,5,4,9,12,15,20,37;
              simple_rv p (X 0) /\
              simple_rv p
              (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (X 0 y) c}) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,20,36,38;
              simple_rv p (\x. X 0 x) /\
              simple_rv p
              (\x.
                   indicator_fn
                   {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,20,39;
              simple_rv p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,9,12,15,20,40;
              !y.
                  y IN prob_carrier p
                  ==> real_le
                      ((\x.
                            real_mul c
                            (indicator_fn
                             {y | y IN prob_carrier p /\
                                  real_ge (X 0 y) c}
                            x))
                      y)
                      ((\x.
                            real_mul (X 0 x)
                            (indicator_fn
                             {y | y IN prob_carrier p /\
                                  real_ge (X 0 y) c}
                            x))
                      y) [42]
              proof
                let y be A;
                y IN prob_carrier p
                ==> real_le
                    ((\x.
                          real_mul c
                          (indicator_fn
                           {y | y IN prob_carrier p /\
                                real_ge (X 0 y) c}
                          x))
                    y)
                    ((\x.
                          real_mul (X 0 x)
                          (indicator_fn
                           {y | y IN prob_carrier p /\
                                real_ge (X 0 y) c}
                          x))
                    y) [43]
                proof
                  assume y IN prob_carrier p [44];
                  y IN prob_carrier p /\ real_ge (X 0 y) c
                  ==> real_le (real_mul c (real_of_num 1))
                      (real_mul (X 0 y) (real_of_num 1)) [45]
                  proof
                    assume y IN prob_carrier p /\ real_ge (X 0 y) c [46];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,9,12,15,20,44,46;
                  ~(y IN prob_carrier p /\ real_ge (X 0 y) c)
                  ==> real_le (real_mul c (real_of_num 0))
                      (real_mul (X 0 y) (real_of_num 0)) [47]
                  proof
                    assume ~(y IN prob_carrier p /\ real_ge (X 0 y) c) [48];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,9,12,15,20,44,48;
                  real_le
                  (real_mul c
                  (if y IN prob_carrier p /\ real_ge (X 0 y) c
                   then (real_of_num 1)
                   else (real_of_num 0)))
                  (real_mul (X 0 y)
                  (if y IN prob_carrier p /\ real_ge (X 0 y) c
                   then (real_of_num 1)
                   else (real_of_num 0))) [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,9,12,15,20,44,45,47;
                  real_le
                  (real_mul c
                  (indicator_fn
                   {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                  y))
                  (real_mul (X 0 y)
                  (indicator_fn
                   {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                  y)) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),6,5,4,9,12,15,20,44,49;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),6,5,4,9,12,15,20,44,50;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),6,5,4,9,12,15,20,43;
              !x.
                  x IN prob_carrier p
                  ==> real_le
                      ((\x.
                            real_mul c
                            (indicator_fn
                             {y | y IN prob_carrier p /\
                                  real_ge (X 0 y) c}
                            x))
                      x)
                      ((\x.
                            real_mul (X 0 x)
                            (indicator_fn
                             {y | y IN prob_carrier p /\
                                  real_ge (X 0 y) c}
                            x))
                      x) [51]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),6,5,4,9,12,15,20,42;
              simple_rv p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) /\
              (!x.
                   x IN prob_carrier p
                   ==> real_le
                       ((\x.
                             real_mul c
                             (indicator_fn
                              {y | y IN prob_carrier p /\
                                   real_ge (X 0 y) c}
                             x))
                       x)
                       ((\x.
                             real_mul (X 0 x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\
                                   real_ge (X 0 y) c}
                             x))
                       x)) [52]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,9,12,15,20,41,51;
              simple_rv p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) /\
              simple_rv p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)) /\
              (!x.
                   x IN prob_carrier p
                   ==> real_le
                       ((\x.
                             real_mul c
                             (indicator_fn
                              {y | y IN prob_carrier p /\
                                   real_ge (X 0 y) c}
                             x))
                       x)
                       ((\x.
                             real_mul (X 0 x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\
                                   real_ge (X 0 y) c}
                             x))
                       x)) [53]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,9,12,15,20,35,52;
              real_le
              (simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)))
              (simple_expectation p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_MONO),6,5,4,9,12,15,20,53;
              real_le
              (real_mul c
              (prob p {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
              (simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x))) /\
              real_le
              (simple_expectation p
              (\x.
                   real_mul c
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x)))
              (simple_expectation p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                   x))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,20,29,54;
              ?y.
                  real_le
                  (real_mul c
                  (prob p
                  {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
                  y /\
                  real_le y
                  (simple_expectation p
                  (\x.
                       real_mul (X 0 x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                       x))) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "simple_expectation (p:A prob_space)\n     (\\x. c * indicator_fn {y | y IN prob_carrier p /\\ X 0 y >= c} x)")),6,5,4,9,12,15,20,55;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,9,12,15,20,56;
            real_le
            (real_mul c
            (prob p {x | x IN prob_carrier p /\ real_ge (X 0 x) c}))
            (simple_expectation p
            (\x.
                 real_mul (X 0 x)
                 (indicator_fn
                  {y | y IN prob_carrier p /\ real_ge (X 0 y) c}
                 x))) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "{y:A | y IN prob_carrier p /\\ X 0 y >= c} IN prob_events p")
  ASSUME_TAC),6,5,4,9,12,15,18,19;
            real_le
            (real_mul c
            (prob p
            {x | x IN prob_carrier p /\ real_ge (running_max X 0 x) c}))
            (simple_expectation p
            (\x.
                 real_mul (X 0 x)
                 (indicator_fn
                  {y | y IN prob_carrier p /\
                       real_ge (running_max X 0 y) c}
                 x))) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [running_max]),6,5,4,9,12,15,57;
            !n.
                real_le
                (real_mul c
                (prob p
                {x | x IN prob_carrier p /\
                     real_ge (running_max X n x) c}))
                (simple_expectation p
                (\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\
                           real_ge (running_max X n y) c}
                     x)))
                ==> real_le
                    (real_mul c
                    (prob p
                    {x | x IN prob_carrier p /\
                         real_ge (running_max X (SUC n) x) c}))
                    (simple_expectation p
                    (\x.
                         real_mul (X (SUC n) x)
                         (indicator_fn
                          {y | y IN prob_carrier p /\
                               real_ge (running_max X (SUC n) y) c}
                         x))) [59]
            proof
              let n be num;
              assume real_le
                     (real_mul c
                     (prob p
                     {x | x IN prob_carrier p /\
                          real_ge (running_max X n x) c}))
                     (simple_expectation p
                     (\x.
                          real_mul (X n x)
                          (indicator_fn
                           {y | y IN prob_carrier p /\
                                real_ge (running_max X n y) c}
                          x))) [60];
              !A_n.
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X n x) c} =
                  A_n
                  ==> real_le (real_mul c (prob p A_n))
                      (simple_expectation p
                      (\x. real_mul (X n x) (indicator_fn A_n x)))
                  ==> real_le
                      (real_mul c
                      (prob p
                      {x | x IN prob_carrier p /\
                           real_ge (running_max X (SUC n) x) c}))
                      (simple_expectation p
                      (\x.
                           real_mul (X (SUC n) x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\
                                 real_ge (running_max X (SUC n) y) c}
                           x))) [61]
              proof
                let A_n be A->bool;
                assume {x | x IN prob_carrier p /\
                            real_ge (running_max X n x) c} =
                       A_n [62];
                assume real_le (real_mul c (prob p A_n))
                       (simple_expectation p
                       (\x. real_mul (X n x) (indicator_fn A_n x))) [63];
                !B.
                    {x | x IN prob_carrier p /\ real_ge (X (SUC n) x) c} DIFF
                    A_n =
                    B
                    ==> real_le
                        (real_mul c
                        (prob p
                        {x | x IN prob_carrier p /\
                             real_ge (running_max X (SUC n) x) c}))
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\
                                   real_ge (running_max X (SUC n) y) c}
                             x))) [64]
                proof
                  let B be A->bool;
                  assume {x | x IN prob_carrier p /\
                              real_ge (X (SUC n) x) c} DIFF
                         A_n =
                         B [65];
                  !z.
                      (z IN
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X (SUC n) x) c}) =
                      (z IN
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X n x) c} UNION
                       {x | x IN prob_carrier p /\
                            real_ge (X (SUC n) x) c} DIFF
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X n x) c}) [66]
                  proof
                    let z be A;
                    z IN prob_carrier p
                    ==> (z IN prob_carrier p /\
                         (real_ge (running_max X n z) c \/
                          real_ge (X (SUC n) z) c)) =
                        (z IN prob_carrier p /\
                         real_ge (running_max X n z) c \/
                         (z IN prob_carrier p /\
                          real_ge (X (SUC n) z) c) /\
                         ~(z IN prob_carrier p /\
                           real_ge (running_max X n z) c)) [67]
                    proof
                      assume z IN prob_carrier p [68];
                      real_ge (running_max X n z) c
                      ==> (real_ge (running_max X n z) c \/
                           real_ge (X (SUC n) z) c) =
                          (real_ge (running_max X n z) c \/
                           real_ge (X (SUC n) z) c /\
                           ~real_ge (running_max X n z) c) [69]
                      proof
                        assume real_ge (running_max X n z) c [70];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,68,70;
                      ~real_ge (running_max X n z) c
                      ==> (real_ge (running_max X n z) c \/
                           real_ge (X (SUC n) z) c) =
                          (real_ge (running_max X n z) c \/
                           real_ge (X (SUC n) z) c /\
                           ~real_ge (running_max X n z) c) [71]
                      proof
                        assume ~real_ge (running_max X n z) c [72];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,68,72;
                      (real_ge (running_max X n z) c \/
                       real_ge (X (SUC n) z) c) =
                      (real_ge (running_max X n z) c \/
                       real_ge (X (SUC n) z) c /\
                       ~real_ge (running_max X n z) c) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "running_max (X:num->A->real) n z >= c")),6,5,4,9,12,15,63,62,65,68,69,71;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,68,73;
                    ~(z IN prob_carrier p)
                    ==> (z IN prob_carrier p /\
                         (real_ge (running_max X n z) c \/
                          real_ge (X (SUC n) z) c)) =
                        (z IN prob_carrier p /\
                         real_ge (running_max X n z) c \/
                         (z IN prob_carrier p /\
                          real_ge (X (SUC n) z) c) /\
                         ~(z IN prob_carrier p /\
                           real_ge (running_max X n z) c)) [74]
                    proof
                      assume ~(z IN prob_carrier p) [75];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,75;
                    (z IN prob_carrier p /\
                     (real_ge (running_max X n z) c \/
                      real_ge (X (SUC n) z) c)) =
                    (z IN prob_carrier p /\
                     real_ge (running_max X n z) c \/
                     (z IN prob_carrier p /\ real_ge (X (SUC n) z) c) /\
                     ~(z IN prob_carrier p /\
                       real_ge (running_max X n z) c)) [76]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(z:A) IN prob_carrier p")),6,5,4,9,12,15,63,62,65,67,74;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_UNION; IN_DIFF; IN_ELIM_THM; running_max; REAL_MAX_GE]),6,5,4,9,12,15,63,62,65,76;
                  !x.
                      (x IN
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X (SUC n) x) c}) =
                      (x IN
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X n x) c} UNION
                       {x | x IN prob_carrier p /\
                            real_ge (X (SUC n) x) c} DIFF
                       {x | x IN prob_carrier p /\
                            real_ge (running_max X n x) c}) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A")),6,5,4,9,12,15,63,62,65,66;
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X (SUC n) x) c} =
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X n x) c} UNION
                  {x | x IN prob_carrier p /\ real_ge (X (SUC n) x) c} DIFF
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X n x) c} [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),6,5,4,9,12,15,63,62,65,77;
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X (SUC n) x) c} =
                  A_n UNION
                  {x | x IN prob_carrier p /\ real_ge (X (SUC n) x) c} DIFF
                  A_n [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A_n"),6,5,4,9,12,15,63,62,65,78;
                  {x | x IN prob_carrier p /\
                       real_ge (running_max X (SUC n) x) c} =
                  A_n UNION B [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),6,5,4,9,12,15,63,62,65,79;
                  DISJOINT A_n
                  ({x | x IN prob_carrier p /\ real_ge (X (SUC n) x) c} DIFF
                   A_n) [81]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),6,5,4,9,12,15,63,62,65;
                  DISJOINT A_n B [82]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),6,5,4,9,12,15,63,62,65,81;
                  DISJOINT A_n B
                  ==> real_le (real_mul c (prob p (A_n UNION B)))
                      (simple_expectation p
                      (\x.
                           real_mul (X (SUC n) x)
                           (indicator_fn (A_n UNION B) x))) [83]
                  proof
                    assume DISJOINT A_n B [84];
                    filtration p FF /\ adapted p FF X [85]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,84;
                    {x | x IN prob_carrier p /\
                         real_ge (running_max X n x) c} IN
                    FF n [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION),6,5,4,9,12,15,63,62,65,84,85;
                    A_n IN FF n [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A_n"),6,5,4,9,12,15,63,62,65,84,86;
                    A_n IN FF n
                    ==> real_le (real_mul c (prob p (A_n UNION B)))
                        (simple_expectation p
                        (\x.
                             real_mul (X (SUC n) x)
                             (indicator_fn (A_n UNION B) x))) [88]
                    proof
                      assume A_n IN FF n [89];
                      A_n IN prob_events p [90]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),6,5,4,9,12,15,63,62,65,84,89;
                      A_n IN prob_events p
                      ==> real_le (real_mul c (prob p (A_n UNION B)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn (A_n UNION B) x))) [91]
                      proof
                        assume A_n IN prob_events p [92];
                        random_variable p (X (SUC n)) [93]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM
  (fun th ->
     ACCEPT_TAC
       (CONJUNCT1 (REWRITE_RULE [simple_rv] (SPEC (parse_term "SUC n") th))))),6,5,4,9,12,15,63,62,65,84,89,92;
                        random_variable p (\x. X (SUC n) x) [94]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,63,62,65,84,89,92,93;
                        {x | x IN prob_carrier p /\
                             real_ge (X (SUC n) x) c} IN
                        prob_events p [95]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RV_PREIMAGE_GE),6,5,4,9,12,15,63,62,65,84,89,92,94;
                        {x | x IN prob_carrier p /\
                             real_ge (X (SUC n) x) c} IN
                        prob_events p /\
                        A_n IN prob_events p [96]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,84,89,92,95;
                        {x | x IN prob_carrier p /\
                             real_ge (X (SUC n) x) c} DIFF
                        A_n IN
                        prob_events p [97]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_DIFF_IN_EVENTS),6,5,4,9,12,15,63,62,65,84,89,92,96;
                        B IN prob_events p [98]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),6,5,4,9,12,15,63,62,65,84,89,92,97;
                        B IN prob_events p
                        ==> real_le (real_mul c (prob p (A_n UNION B)))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn (A_n UNION B) x))) [99]
                        proof
                          assume B IN prob_events p [100];
                          A_n IN prob_events p /\
                          B IN prob_events p /\
                          DISJOINT A_n B [101]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,84,89,92,100;
                          prob p (A_n UNION B) =
                          real_add (prob p A_n) (prob p B) [102]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_ADDITIVE),6,5,4,9,12,15,63,62,65,84,89,92,100,101;
                          !y.
                              y IN prob_carrier p
                              ==> (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn (A_n UNION B) x))
                                  y =
                                  (\x.
                                       real_add
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn A_n x))
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x)))
                                  y [103]
                          proof
                            let y be A;
                            y IN prob_carrier p
                            ==> (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn (A_n UNION B) x))
                                y =
                                (\x.
                                     real_add
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A_n x))
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn B x)))
                                y [104]
                            proof
                              assume y IN prob_carrier p [105];
                              indicator_fn (A_n UNION B) y =
                              real_add (indicator_fn A_n y)
                              (indicator_fn B y) [106]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDICATOR_FN_DISJOINT_UNION),6,5,4,9,12,15,63,62,65,84,89,92,100,105,84;
                              real_mul (X (SUC n) y)
                              (indicator_fn (A_n UNION B) y) =
                              real_mul (X (SUC n) y)
                              (real_add (indicator_fn A_n y)
                              (indicator_fn B y)) [107]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,105,106;
                              real_mul (X (SUC n) y)
                              (indicator_fn (A_n UNION B) y) =
                              real_add
                              (real_mul (X (SUC n) y)
                              (indicator_fn A_n y))
                              (real_mul (X (SUC n) y)
                              (indicator_fn B y)) [108]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_LDISTRIB]),6,5,4,9,12,15,63,62,65,84,89,92,100,105,107;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,105,108;
                          qed
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,104;
                          !x.
                              x IN prob_carrier p
                              ==> (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn (A_n UNION B) x))
                                  x =
                                  (\x.
                                       real_add
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn A_n x))
                                       (real_mul (X (SUC n) x)
                                       (indicator_fn B x)))
                                  x [109]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),6,5,4,9,12,15,63,62,65,84,89,92,100,103;
                          simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn (A_n UNION B) x)) =
                          simple_expectation p
                          (\x.
                               real_add
                               (real_mul (X (SUC n) x)
                               (indicator_fn A_n x))
                               (real_mul (X (SUC n) x)
                               (indicator_fn B x))) [110]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),6,5,4,9,12,15,63,62,65,84,89,92,100,109;
                          simple_rv p (X (SUC n)) [111]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,9,12,15,63,62,65,84,89,92,100;
                          simple_rv p (indicator_fn A_n) [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),6,5,4,9,12,15,63,62,65,84,89,92,100,92;
                          simple_rv p (X (SUC n)) /\
                          simple_rv p (indicator_fn A_n) [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,111,112;
                          simple_rv p (\x. X (SUC n) x) /\
                          simple_rv p (\x. indicator_fn A_n x) [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,63,62,65,84,89,92,100,113;
                          simple_rv p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)) [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,9,12,15,63,62,65,84,89,92,100,114;
                          simple_rv p (indicator_fn B) [116]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),6,5,4,9,12,15,63,62,65,84,89,92,100,100;
                          simple_rv p (X (SUC n)) /\
                          simple_rv p (indicator_fn B) [117]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,111,116;
                          simple_rv p (\x. X (SUC n) x) /\
                          simple_rv p (\x. indicator_fn B x) [118]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,63,62,65,84,89,92,100,117;
                          simple_rv p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x)) [119]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,9,12,15,63,62,65,84,89,92,100,118;
                          simple_rv p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)) /\
                          simple_rv p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x)) [120]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,115,119;
                          simple_expectation p
                          (\x.
                               real_add
                               (real_mul (X (SUC n) x)
                               (indicator_fn A_n x))
                               (real_mul (X (SUC n) x)
                               (indicator_fn B x))) =
                          real_add
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x))) [121]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_ADD),6,5,4,9,12,15,63,62,65,84,89,92,100,120;
                          simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn (A_n UNION B) x)) =
                          real_add
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. X (SUC n) x * indicator_fn (A_n UNION B) x) =\n       simple_expectation p\n         (\\x. X (SUC n) x * indicator_fn A_n x +\n              X (SUC n) x * indicator_fn B x)")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,110,121;
                          simple_submartingale p FF X /\
                          A_n IN FF n /\
                          n <= SUC n [123]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n <= SUC n")]),6,5,4,9,12,15,63,62,65,84,89,92,100;
                          ?FF.
                              simple_submartingale p FF X /\
                              A_n IN FF n /\
                              n <= SUC n [124]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool)")),6,5,4,9,12,15,63,62,65,84,89,92,100,123;
                          real_le
                          (simple_expectation p
                          (\x. real_mul (X n x) (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x))) [125]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING),6,5,4,9,12,15,63,62,65,84,89,92,100,124;
                          real_le
                          (simple_expectation p
                          (\x. real_mul (X n x) (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)))
                          ==> real_le (real_mul c (prob p A_n))
                              (simple_expectation p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn A_n x))) [126]
                          proof
                            assume real_le
                                   (simple_expectation p
                                   (\x.
                                        real_mul (X n x)
                                        (indicator_fn A_n x)))
                                   (simple_expectation p
                                   (\x.
                                        real_mul (X (SUC n) x)
                                        (indicator_fn A_n x))) [127];
                            real_le (real_mul c (prob p A_n))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn A_n x))) [128]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,127,63;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "c * prob (p:A prob_space) A_n <=\n       simple_expectation p (\\x. (X:num->A->real) n x * indicator_fn A_n x)")
  ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,127,63,128;
                          real_le (real_mul c (prob p A_n))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x))) [129] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n         (\\x. (X:num->A->real) n x * indicator_fn A_n x) <=\n       simple_expectation p\n         (\\x. X (SUC n) x * indicator_fn A_n x)")
  ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,125,126;
                          real_le (real_mul c (prob p A_n))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn A_n x)))
                          ==> real_le
                              (real_add (real_mul c (prob p A_n))
                              (real_mul c (prob p B)))
                              (real_add
                               (simple_expectation p
                               (\x.
                                    real_mul (X (SUC n) x)
                                    (indicator_fn A_n x)))
                              (simple_expectation p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn B x)))) [130]
                          proof
                            assume real_le (real_mul c (prob p A_n))
                                   (simple_expectation p
                                   (\x.
                                        real_mul (X (SUC n) x)
                                        (indicator_fn A_n x))) [131];
                            simple_expectation p
                            (\x. real_mul c (indicator_fn B x)) =
                            real_mul c
                            (simple_expectation p (indicator_fn B)) [132]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL),6,5,4,9,12,15,63,62,65,84,89,92,100,131,116;
                            simple_expectation p (indicator_fn B) =
                            prob p B [133]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR),6,5,4,9,12,15,63,62,65,84,89,92,100,131,100;
                            real_mul c
                            (simple_expectation p (indicator_fn B)) =
                            real_mul c (prob p B) [134]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,133;
                            simple_expectation p
                            (\x. real_mul c (indicator_fn B x)) =
                            real_mul c (prob p B) [135] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space) (\\x. c * indicator_fn B x) =\n         c * simple_expectation p (indicator_fn B)")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,132,134;
                            real_le (real_mul c (prob p B))
                            (real_mul c (prob p B)) [136]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),6,5,4,9,12,15,63,62,65,84,89,92,100,131;
                            real_le (real_mul c (prob p B))
                            (simple_expectation p
                            (\x. real_mul c (indicator_fn B x))) [137] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n          (\\x. c * indicator_fn B x) = c * prob p B")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,135,136;
                            simple_rv p (\x. c) [138]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [SIMPLE_RV_CONST]),6,5,4,9,12,15,63,62,65,84,89,92,100,131;
                            simple_rv p (\x. c) /\
                            simple_rv p (indicator_fn B) [139]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,138,116;
                            simple_rv p (\x. c) /\
                            simple_rv p (\x. indicator_fn B x) [140]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),6,5,4,9,12,15,63,62,65,84,89,92,100,131,139;
                            simple_rv p
                            (\x. real_mul c (indicator_fn B x)) [141]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),6,5,4,9,12,15,63,62,65,84,89,92,100,131,140;
                            !y.
                                y IN prob_carrier p
                                ==> real_le
                                    ((\x.
                                          real_mul c (indicator_fn B x))
                                    y)
                                    ((\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn B x))
                                    y) [142]
                            proof
                              let y be A;
                              y IN prob_carrier p
                              ==> real_le
                                  ((\x. real_mul c (indicator_fn B x))
                                  y)
                                  ((\x.
                                        real_mul (X (SUC n) x)
                                        (indicator_fn B x))
                                  y) [143]
                              proof
                                assume y IN prob_carrier p [144];
                                y IN B
                                ==> real_le
                                    (real_mul c (real_of_num 1))
                                    (real_mul (X (SUC n) y)
                                    (real_of_num 1)) [145]
                                proof
                                  assume y IN B [146];
                                  (y IN prob_carrier p /\
                                   real_le c (X (SUC n) y)) /\
                                  ~(y IN A_n)
                                  ==> real_le c (X (SUC n) y) [147]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144;
                                  (y IN prob_carrier p /\
                                   real_ge (X (SUC n) y) c) /\
                                  ~(y IN A_n)
                                  ==> real_le c (X (SUC n) y) [148]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_ge]),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,147;
                                  y IN
                                  {x | x IN prob_carrier p /\
                                       real_ge (X (SUC n) x) c} DIFF
                                  A_n
                                  ==> real_le c (X (SUC n) y) [149]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_ELIM_THM]),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,148;
                                  y IN B ==> real_le c (X (SUC n) y) [150]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "B"),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,149;
                                  real_le c (X (SUC n) y) [151]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(y:A) IN B")),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,146,150;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,146,151;
                                ~(y IN B)
                                ==> real_le
                                    (real_mul c (real_of_num 0))
                                    (real_mul (X (SUC n) y)
                                    (real_of_num 0)) [152]
                                proof
                                  assume ~(y IN B) [153];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,153;
                                real_le
                                (real_mul c
                                (if y IN B
                                 then (real_of_num 1)
                                 else (real_of_num 0)))
                                (real_mul (X (SUC n) y)
                                (if y IN B
                                 then (real_of_num 1)
                                 else (real_of_num 0))) [154]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,145,152;
                                real_le (real_mul c (indicator_fn B y))
                                (real_mul (X (SUC n) y)
                                (indicator_fn B y)) [155]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn]),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,154;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,131,144,155;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,131,143;
                            !x.
                                x IN prob_carrier p
                                ==> real_le
                                    ((\x.
                                          real_mul c (indicator_fn B x))
                                    x)
                                    ((\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn B x))
                                    x) [156]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),6,5,4,9,12,15,63,62,65,84,89,92,100,131,142;
                            simple_rv p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x)) /\
                            (!x.
                                 x IN prob_carrier p
                                 ==> real_le
                                     ((\x.
                                           real_mul c
                                           (indicator_fn B x))
                                     x)
                                     ((\x.
                                           real_mul (X (SUC n) x)
                                           (indicator_fn B x))
                                     x)) [157]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,131,119,156;
                            simple_rv p
                            (\x. real_mul c (indicator_fn B x)) /\
                            simple_rv p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x)) /\
                            (!x.
                                 x IN prob_carrier p
                                 ==> real_le
                                     ((\x.
                                           real_mul c
                                           (indicator_fn B x))
                                     x)
                                     ((\x.
                                           real_mul (X (SUC n) x)
                                           (indicator_fn B x))
                                     x)) [158]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),6,5,4,9,12,15,63,62,65,84,89,92,100,131,141,157;
                            real_le
                            (simple_expectation p
                            (\x. real_mul c (indicator_fn B x)))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x))) [159]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_MONO),6,5,4,9,12,15,63,62,65,84,89,92,100,131,158;
                            real_le (real_mul c (prob p B))
                            (simple_expectation p
                            (\x. real_mul c (indicator_fn B x))) /\
                            real_le
                            (simple_expectation p
                            (\x. real_mul c (indicator_fn B x)))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x))) [160]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,137,159;
                            ?y.
                                real_le (real_mul c (prob p B)) y /\
                                real_le y
                                (simple_expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn B x))) [161]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "simple_expectation (p:A prob_space)\n      (\\x. c * indicator_fn B x)")),6,5,4,9,12,15,63,62,65,84,89,92,100,131,160;
                            real_le (real_mul c (prob p B))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x))) [162]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,9,12,15,63,62,65,84,89,92,100,131,161;
                            real_le (real_mul c (prob p B))
                            (simple_expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn B x)))
                            ==> real_le
                                (real_add (real_mul c (prob p A_n))
                                (real_mul c (prob p B)))
                                (real_add
                                 (simple_expectation p
                                 (\x.
                                      real_mul (X (SUC n) x)
                                      (indicator_fn A_n x)))
                                (simple_expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn B x)))) [163]
                            proof
                              assume real_le (real_mul c (prob p B))
                                     (simple_expectation p
                                     (\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn B x))) [164];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,164;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "c * prob (p:A prob_space) (B:A->bool) <=\n      simple_expectation p (\\x. (X:num->A->real) (SUC n) x * indicator_fn B x)")
  ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,131,162,163;
                          real_le
                          (real_add (real_mul c (prob p A_n))
                          (real_mul c (prob p B)))
                          (real_add
                           (simple_expectation p
                           (\x.
                                real_mul (X (SUC n) x)
                                (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x)))) [165] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "c * prob (p:A prob_space) (A_n:A->bool) <=\n      simple_expectation p (\\x. (X:num->A->real) (SUC n) x * indicator_fn A_n x)")
  ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,129,130;
                          real_le
                          (real_mul c
                          (real_add (prob p A_n) (prob p B)))
                          (real_add
                           (simple_expectation p
                           (\x.
                                real_mul (X (SUC n) x)
                                (indicator_fn A_n x)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn B x)))) [166]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB]),6,5,4,9,12,15,63,62,65,84,89,92,100,165;
                          real_le
                          (real_mul c
                          (real_add (prob p A_n) (prob p B)))
                          (simple_expectation p
                          (\x.
                               real_mul (X (SUC n) x)
                               (indicator_fn (A_n UNION B) x))) [167] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space)\n        (\\x. X (SUC n) x * indicator_fn (A_n UNION B) x) =\n      simple_expectation p (\\x. X (SUC n) x * indicator_fn A_n x) +\n      simple_expectation p (\\x. X (SUC n) x * indicator_fn B x)")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,122,166;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "prob (p:A prob_space) (A_n UNION B) = prob p A_n + prob p B")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,84,89,92,100,102,167;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(B:A->bool) IN prob_events p") ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,92,98,99;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A_n:A->bool) IN prob_events p") ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,89,90,91;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A_n:A->bool) IN FF (n:num)") ASSUME_TAC),6,5,4,9,12,15,63,62,65,84,87,88;
                  real_le (real_mul c (prob p (A_n UNION B)))
                  (simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn (A_n UNION B) x))) [168]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "DISJOINT (A_n:A->bool) B") ASSUME_TAC),6,5,4,9,12,15,63,62,65,82,83;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ running_max X (SUC n) x >= c} =\n      A_n UNION B")
  SUBST1_TAC),6,5,4,9,12,15,63,62,65,80,168;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "B = {x:A | x IN prob_carrier p /\\ X (SUC n) x >= c} DIFF A_n")),6,5,4,9,12,15,63,62,64;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "A_n = {x:A | x IN prob_carrier p /\\ running_max X n x >= c}")),6,5,4,9,12,15,60,61;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),6,5,4,9,12,15,58,59;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC),6,5,4,9,12,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "adapted (p:A prob_space) FF X") ASSUME_TAC),6,5,4,9,10,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "filtration (p:A prob_space) FF") ASSUME_TAC),6,5,4,7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(p :(A)prob_space) FF X c.
      simple_submartingale (p :(A)prob_space) FF X /\
      real_lt (real_of_num 0) c /\
      (!m x.
           x IN prob_carrier (p :(A)prob_space)
           ==> real_le (real_of_num 0) (X m x))
      ==> (!n.
               real_le
               (real_mul c
               (prob (p :(A)prob_space)
               {x | x IN prob_carrier (p :(A)prob_space) /\
                    real_ge (running_max X n x) c}))
               (simple_expectation (p :(A)prob_space)
               (\x.
                    real_mul (X n x)
                    (indicator_fn
                     {y | y IN prob_carrier (p :(A)prob_space) /\
                          real_ge (running_max X n y) c}
                    x)))) [169]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),169;
|miz}));;

(* Doob's maximal inequality *)
let DOOB_MAXIMAL_INEQUALITY = Miz3_inline.prove
 (`!p:A prob_space FF X c n.
     simple_submartingale p FF X /\ &0 < c /\
     (!m x. x IN prob_carrier p ==> &0 <= X m x)
     ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c}
         <= simple_expectation p (X n)`,
  ("@binding:Probability/martingales.ml:1685:4:DOOB_MAXIMAL_INEQUALITY:0", {miz|!(p :(A)prob_space) FF X c n.
    simple_submartingale (p :(A)prob_space) FF X /\
    real_lt (real_of_num 0) c /\
    (!m x.
         x IN prob_carrier (p :(A)prob_space)
         ==> real_le (real_of_num 0) (X m x))
    ==> real_le
        (real_mul c
        (prob (p :(A)prob_space)
        {x | x IN prob_carrier (p :(A)prob_space) /\
             real_ge (running_max X n x) c}))
        (simple_expectation (p :(A)prob_space) (X n)) [1]
proof
  !FF c p X n.
      (!m (x :A).
           (x :A) IN prob_carrier p
           ==> real_le (real_of_num 0) (X m (x :A)))
      ==> real_lt (real_of_num 0) c
      ==> simple_submartingale p FF X
      ==> real_le
          (real_mul c
          (prob p
          {(x :A) | (x :A) IN prob_carrier p /\
                    real_ge (running_max X n (x :A)) c}))
          (simple_expectation p (X n)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let c be real;
    let p be (A)prob_space;
    let X be num->A->real;
    let n be num;
    assume !m x.
               x IN prob_carrier p ==> real_le (real_of_num 0) (X m x) [3];
    assume real_lt (real_of_num 0) c [4];
    assume simple_submartingale p FF X [5];
    simple_submartingale p FF X /\
    real_lt (real_of_num 0) c /\
    (!m x. x IN prob_carrier p ==> real_le (real_of_num 0) (X m x)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),5,4,3;
    ?FF.
    simple_submartingale p FF X /\
    real_lt (real_of_num 0) c /\
    (!m x. x IN prob_carrier p ==> real_le (real_of_num 0) (X m x)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "(FF:num->(A->bool)->bool)")),5,4,3,6;
    real_le
    (real_mul c
    (prob p {x | x IN prob_carrier p /\ real_ge (running_max X n x) c}))
    (simple_expectation p
    (\x.
    real_mul (X n x)
    (indicator_fn {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG),5,4,3,7;
    !n. simple_rv p (X n) [9]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [simple_submartingale]),5,4,3;
    (!n. simple_rv p (X n))
    ==> simple_rv p
    (\x.
    real_mul (X n x)
    (indicator_fn
    {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x)) /\
    simple_rv p (X n) /\
    (!x.
    x IN prob_carrier p
    ==> real_le
       ((\x.
             real_mul (X n x)
             (indicator_fn
              {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
             x))
       x)
       (X n x)) [10]
    proof
      assume !n. simple_rv p (X n) [11];
      simple_rv p (X n) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,11;
      filtration p FF /\ adapted p FF X [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [simple_submartingale; simple_adapted]),5,4,3,11;
      {y | y IN prob_carrier p /\ real_ge (running_max X n y) c} IN
      FF n [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION),5,4,3,11,13;
      {y | y IN prob_carrier p /\ real_ge (running_max X n y) c} IN
      FF n
      ==> {y | y IN prob_carrier p /\ real_ge (running_max X n y) c} IN
          prob_events p [15] by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC
  [simple_submartingale;
  simple_adapted;
  filtration;
  sub_sigma_algebra;
  SUBSET]),5,4,3,11;
      {y | y IN prob_carrier p /\ real_ge (running_max X n y) c} IN
      prob_events p [16] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ running_max X n y >= c} IN\n        (FF:num->(A->bool)->bool) n")
  MP_TAC),5,4,3,11,14,15;
      simple_rv p
      (indicator_fn
      {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_INDICATOR),5,4,3,11,16;
      simple_rv p (X n) /\
      simple_rv p
      (indicator_fn
      {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,11,12,17;
      simple_rv p (\x. X n x) /\
      simple_rv p
      (\x.
           indicator_fn
           {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
           x) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),5,4,3,11,18;
      simple_rv p
      (\x.
           real_mul (X n x)
           (indicator_fn
            {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
           x)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_RV_MUL),5,4,3,11,19;
      !y.
          y IN prob_carrier p
          ==> real_le
              ((\x.
                    real_mul (X n x)
                    (indicator_fn
                     {y | y IN prob_carrier p /\
                          real_ge (running_max X n y) c}
                    x))
              y)
              (X n y) [21]
      proof
        let y be A;
        y IN prob_carrier p
        ==> real_le
            ((\x.
                  real_mul (X n x)
                  (indicator_fn
                   {y | y IN prob_carrier p /\
                        real_ge (running_max X n y) c}
                  x))
            y)
            (X n y) [22]
        proof
          assume y IN prob_carrier p [23];
          y IN prob_carrier p /\ real_ge (running_max X n y) c
          ==> real_le (real_mul (X n y) (real_of_num 1)) (X n y) [24]
          proof
            assume y IN prob_carrier p /\ real_ge (running_max X n y) c [25];
            real_le (X n y) (X n y) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),5,4,3,11,23,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID; REAL_MUL_RZERO]),5,4,3,11,23,25,26;
          ~(y IN prob_carrier p /\ real_ge (running_max X n y) c)
          ==> real_le (real_mul (X n y) (real_of_num 0)) (X n y) [27]
          proof
            assume ~(y IN prob_carrier p /\
                     real_ge (running_max X n y) c) [28];
            (y IN prob_carrier p ==> real_le (real_of_num 0) (X n y))
            ==> real_le (real_of_num 0) (X n y) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,11,23,28;
            real_le (real_of_num 0) (X n y) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "y:A"]))),5,4,3,11,23,28,29;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID; REAL_MUL_RZERO]),5,4,3,11,23,28,30;
          real_le
          (real_mul (X n y)
          (if y IN prob_carrier p /\ real_ge (running_max X n y) c
           then (real_of_num 1)
           else (real_of_num 0)))
          (X n y) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,3,11,23,24,27;
          real_le
          (real_mul (X n y)
          (indicator_fn
           {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
          y))
          (X n y) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,3,11,23,31;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,11,23,32;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC)),5,4,3,11,22;
      !x.
          x IN prob_carrier p
          ==> real_le
              ((\x.
                    real_mul (X n x)
                    (indicator_fn
                     {y | y IN prob_carrier p /\
                          real_ge (running_max X n y) c}
                    x))
              x)
              (X n x) [33]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),5,4,3,11,21;
      simple_rv p (X n) /\
      (!x.
           x IN prob_carrier p
           ==> real_le
               ((\x.
                     real_mul (X n x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\
                           real_ge (running_max X n y) c}
                     x))
               x)
               (X n x)) [34]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,12,33;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),5,4,3,11,20,34;
    simple_rv p
    (\x.
    real_mul (X n x)
    (indicator_fn {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x)) /\
    simple_rv p (X n) /\
    (!x.
    x IN prob_carrier p
    ==> real_le
    ((\x.
         real_mul (X n x)
         (indicator_fn
          {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
         x))
    x)
    (X n x)) [35] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")
  ASSUME_TAC)),5,4,3,9,10;
    real_le
    (simple_expectation p
    (\x.
    real_mul (X n x)
    (indicator_fn {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x)))
    (simple_expectation p (X n)) [36]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_MONO),5,4,3,35;
    real_le
    (real_mul c
    (prob p {x | x IN prob_carrier p /\ real_ge (running_max X n x) c}))
    (simple_expectation p
    (\x.
    real_mul (X n x)
    (indicator_fn {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x))) /\
    real_le
    (simple_expectation p
    (\x.
    real_mul (X n x)
    (indicator_fn {y | y IN prob_carrier p /\ real_ge (running_max X n y) c}
    x)))
    (simple_expectation p (X n)) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,3,8,36;
    ?y.
    real_le
    (real_mul c
    (prob p {x | x IN prob_carrier p /\ real_ge (running_max X n x) c}))
    y /\
    real_le y (simple_expectation p (X n)) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "simple_expectation (p:A prob_space)\n    (\\x. X n x * indicator_fn\n           {y | y IN prob_carrier p /\\ running_max X n y >= c} x)")),5,4,3,37;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,3,38;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))


(* ------------------------------------------------------------------------- *)
(* Generalized Doob theorems using general (integrable) expectation          *)
(* ------------------------------------------------------------------------- *)

(* Fair Games Theorem (Doob Optional Stopping) with general expectation *)
let SIMPLE_DOOB_OPTIONAL_STOPPING = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    simple_martingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) = expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:1731:4:SIMPLE_DOOB_OPTIONAL_STOPPING:0", {miz|!(p:(A)prob_space) FF X tau N. (simple_martingale p FF X /\ bounded_stopping_time p FF tau N
==> (forall n.
         expectation p (stopped_process X tau n) = expectation p (X 0)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  let N be num;
  assume simple_martingale p FF X /\ bounded_stopping_time p FF tau N [hyp];
  let n be num;
  simple_rv p (stopped_process X tau n) /\ simple_rv p (X 0) [first]
  proof
    thus simple_rv p (stopped_process X tau n)
    proof
      (forall n. simple_rv p (X n)) /\
      stopping_time p FF tau /\
      filtration p FF [first2]
      proof
        thus forall n. simple_rv p (X n) by ASM_MESON_TAC [simple_martingale], hyp;
        thus stopping_time p FF tau /\ filtration p FF
        proof
          thus stopping_time p FF tau by ASM_MESON_TAC [bounded_stopping_time], hyp;
          thus filtration p FF by ASM_MESON_TAC [simple_martingale], hyp;
        end;
      end;
      (forall n. simple_rv p (stopped_process X tau n))
      ==> simple_rv p (stopped_process X tau n) [second] by SIMP_TAC [];
      ((forall n. simple_rv p (X n)) /\
       stopping_time p FF tau /\
       filtration p FF
       ==> (forall n. simple_rv p (stopped_process X tau n)))
      ==> simple_rv p (stopped_process X tau n) [sufficient4] by ANTS_TAC, hyp, first2, second;
    qed by MP_TAC
      (ISPECL
         [`p:A prob_space`;
         `FF:num->(A->bool)->bool`;
         `X:num->A->real`;
         `tau:A->num`] SIMPLE_RV_STOPPED_PROCESS), hyp, sufficient4;
    thus simple_rv p (X 0) by ASM_MESON_TAC [simple_martingale], hyp;
  end;
  now [second2]
    assume simple_rv p (stopped_process X tau n) [hyp2];
    assume simple_rv p (X 0) [hyp3];
    thus simple_expectation p (stopped_process X tau n) =
    simple_expectation p (X 0)
    ==> expectation p (stopped_process X tau n) = expectation p (X 0) by ASM_SIMP_TAC [GSYM EXPECTATION_SIMPLE_AGREE], hyp2, hyp3;
  end;
  simple_expectation p (stopped_process X tau n) =
  simple_expectation p (X 0)
  ==> expectation p (stopped_process X tau n) = expectation p (X 0) [sufficient3] by SUBGOAL_THEN
    `simple_rv (p:A prob_space) (stopped_process X tau n) /\
                  simple_rv p (X 0)`
    STRIP_ASSUME_TAC, hyp, first, second2;
  (forall n.
       simple_expectation p (stopped_process X tau n) =
       simple_expectation p (X 0))
  ==> expectation p (stopped_process X tau n) = expectation p (X 0) [sufficient2] by DISCH_THEN ((o) MP_TAC (SPEC `n:num`)), hyp, sufficient3;
  (simple_martingale p FF X /\ bounded_stopping_time p FF tau N
   ==> (forall n.
            simple_expectation p (stopped_process X tau n) =
            simple_expectation p (X 0)))
  ==> expectation p (stopped_process X tau n) = expectation p (X 0) [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [`p:A prob_space`;
     `FF:num->(A->bool)->bool`;
     `X:num->A->real`;
     `tau:A->num`;
     `N:num`] SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED), hyp, sufficient;
|miz}));;

(* Doob Maximal Inequality with general expectation *)
let DOOB_MAXIMAL_INEQUALITY_GENERAL = Miz3_inline.prove
 (`!p:A prob_space FF X c n.
    simple_submartingale p FF X /\
    &0 < c /\
    (!m x. x IN prob_carrier p ==> &0 <= X m x)
    ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
        expectation p (X n)`,
  ("@binding:Probability/martingales.ml:1758:4:DOOB_MAXIMAL_INEQUALITY_GENERAL:0", {miz|!(p:(A)prob_space) FF X c n. (simple_submartingale p FF X /\
&0 < c /\
(forall m x. x IN prob_carrier p ==> &0 <= X m x)
==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
    expectation p (X n))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let c be real;
  let n be num;
  assume simple_submartingale p FF X /\
  &0 < c /\
  (forall m x. x IN prob_carrier p ==> &0 <= X m x) [hyp];
  expectation p (X n) = simple_expectation p (X n) [first]
  proof
    simple_rv p (X n) [sufficient] by ASM_MESON_TAC [simple_submartingale], hyp;
  qed by MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE, sufficient;
  c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
  simple_expectation p (X n) [second]
  proof
    exists FF.
        simple_submartingale p FF X /\
        &0 < c /\
        (forall m x. x IN prob_carrier p ==> &0 <= X m x) [sufficient2] by (EXISTS_TAC `FF:num->(A->bool)->bool` THEN ASM_REWRITE_TAC []), hyp;
  qed by MATCH_MP_TAC DOOB_MAXIMAL_INEQUALITY, sufficient2;
qed by SUBGOAL_THEN
  `expectation (p:A prob_space) ((X:num->A->real) n) =
                simple_expectation p (X n)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ================================================================== *)
(* Wald's Equation: E[S_tau] = mu * E[SUC(tau)]                       *)
(* For bounded stopping times with i.i.d.-like conditional mean       *)
(* ================================================================== *)

(* {tau > n} is in FF n *)
let STOPPING_TIME_GT_IN_FF = Miz3_inline.prove
 (`!p:A prob_space FF (tau:A->num) n.
     filtration p FF /\ stopping_time p FF tau
     ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n`,
  ("@binding:Probability/martingales.ml:1779:4:STOPPING_TIME_GT_IN_FF:0", {miz|!(p:(A)prob_space) FF tau n. (filtration p FF /\ stopping_time p FF tau
==> {x | x IN prob_carrier p /\ tau x > n} IN FF n)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let tau be A->num;
  let n be num;
  assume filtration p FF /\ stopping_time p FF tau [hyp];
  sub_sigma_algebra p (FF n) [fact] by ASM_MESON_TAC [filtration], hyp;
  {x | x IN prob_carrier p /\ tau x <= n} IN FF n [fact2] by ASM_MESON_TAC [stopping_time], hyp, fact;
  UNIONS (FF n) DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n [first] by ASM_MESON_TAC [sub_sigma_algebra; sigma_algebra], hyp, fact, fact2;
  UNIONS (FF n) DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n
  ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n [second]
  proof
    UNIONS (FF n) = prob_carrier p [first2] by ASM_MESON_TAC [sub_sigma_algebra], hyp, fact, fact2;
    prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n
    ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n [second2]
    proof
      (IN) (prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n}) =
      (IN) {x | x IN prob_carrier p /\ tau x > n} [sufficient2] by (AP_TERM_TAC THEN SET_TAC [NOT_LE; GT]), hyp, fact, fact2;
      prob_carrier p DIFF {x | x IN prob_carrier p /\ tau x <= n} IN FF n <=>
      {x | x IN prob_carrier p /\ tau x > n} IN FF n [sufficient] by AP_THM_TAC, hyp, fact, fact2, sufficient2;
    qed by MATCH_MP_TAC (TAUT `a = b ==> a ==> b`), sufficient;
  qed by SUBGOAL_THEN
    `UNIONS ((FF:num->(A->bool)->bool) n) = prob_carrier (p:A prob_space)`
    SUBST1_TAC, hyp, fact, fact2, first2, second2;
qed by SUBGOAL_THEN
  `UNIONS ((FF:num->(A->bool)->bool) n) DIFF {x:A | x IN prob_carrier p /\ (tau:A->num) x <= n} IN FF n`
  MP_TAC, hyp, fact, fact2, first, second;
|miz}));;

(* Transfer simple_rv via equality on carrier *)
let SIMPLE_RV_EQ_ON_CARRIER = Miz3_inline.prove
 (`!p:A prob_space f g.
     simple_rv p g /\ (!x. x IN prob_carrier p ==> f x = g x)
     ==> simple_rv p f`,
  ("@binding:Probability/martingales.ml:1796:4:SIMPLE_RV_EQ_ON_CARRIER:0", {miz|!(p:(A)prob_space) f g. (simple_rv p g /\ (forall x. x IN prob_carrier p ==> f x = g x)
==> simple_rv p f)
proof
  let p be (A)prob_space;
  let f g be A->real;
  assume simple_rv p g /\ (forall x. x IN prob_carrier p ==> f x = g x) [hyp];
  random_variable p f /\ FINITE {f x | x IN prob_carrier p} [sufficient]
  proof
    thus random_variable p f
    proof
      now [sufficient6]
        let v be real;
        thus {x | x IN prob_carrier p /\ f x <= v} IN prob_events p
        proof
          {x | x IN prob_carrier p /\ f x <= v} =
          {x | x IN prob_carrier p /\ g x <= v} [first2]
          proof
            forall x.
                x IN prob_carrier p /\ f x <= v <=> x IN prob_carrier p /\ g x <= v [sufficient7]
            proof
              let x be A;
              now [forward2]
                assume x IN prob_carrier p /\ f x <= v [hyp6];
                thus x IN prob_carrier p /\ g x <= v by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp6;
              end;
              now [backward2]
                assume x IN prob_carrier p /\ g x <= v [hyp7];
                thus x IN prob_carrier p /\ f x <= v by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []), hyp, hyp7;
              end;
            qed by EQ_TAC, forward2, backward2;
          qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient7;
          {x | x IN prob_carrier p /\ g x <= v} IN prob_events p [second2] by ASM_MESON_TAC [simple_rv; random_variable], hyp;
        qed by SUBGOAL_THEN
          `{x:A | x IN prob_carrier p /\ f x <= v} = {x | x IN prob_carrier p /\ g x <= v}`
          SUBST1_TAC, hyp, first2, second2;
      end;
      forall a. {x | x IN prob_carrier p /\ f x <= a} IN prob_events p [sufficient5] by X_GEN_TAC `v:real`, hyp, sufficient6;
    qed by REWRITE_TAC [random_variable], sufficient5;
    thus FINITE {f x | x IN prob_carrier p}
    proof
      {f x | x IN prob_carrier p} = {g x | x IN prob_carrier p} [first]
      proof
        forall x.
            (exists x'. x' IN prob_carrier p /\ x = f x') <=>
            (exists x'. x' IN prob_carrier p /\ x = g x') [sufficient2]
        proof
          let x be real;
          (exists x'. x' IN prob_carrier p /\ x = f x')
          ==> (exists x'. x' IN prob_carrier p /\ x = g x') [forward]
          proof
            now [sufficient3]
              let x' be A;
              assume x' IN prob_carrier p [hyp2];
              assume x = f x' [hyp3];
              thus exists x'. x' IN prob_carrier p /\ x = g x'
              proof
                take x';
              qed by ASM_MESON_TAC [], hyp, hyp2, hyp3;
            end;
          qed by STRIP_TAC, hyp, sufficient3;
          (exists x'. x' IN prob_carrier p /\ x = g x')
          ==> (exists x'. x' IN prob_carrier p /\ x = f x') [backward]
          proof
            now [sufficient4]
              let x' be A;
              assume x' IN prob_carrier p [hyp4];
              assume x = g x' [hyp5];
              thus exists x'. x' IN prob_carrier p /\ x = f x'
              proof
                take x';
              qed by ASM_MESON_TAC [], hyp, hyp4, hyp5;
            end;
          qed by STRIP_TAC, hyp, sufficient4;
        qed by EQ_TAC, forward, backward;
      qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient2;
      FINITE {g x | x IN prob_carrier p} [second] by ASM_MESON_TAC [simple_rv], hyp;
    qed by SUBGOAL_THEN
      `{f x:real | x:A IN prob_carrier p} = {g x | x IN prob_carrier p}`
      SUBST1_TAC, hyp, first, second;
  end;
qed by REWRITE_TAC [simple_rv], sufficient;
|miz}));;

(* Pointwise identity: sum up to random index = sum with indicators *)
let SUM_RANDOM_INDEX = Miz3_inline.prove
 (`!f (tau:B->num) M (x:B).
     tau x <= M
     ==> sum(0..tau x) (\i. f i) =
         sum(0..M) (\i. f i * (if i <= tau x then &1 else &0))`,
  ("@binding:Probability/martingales.ml:1810:4:SUM_RANDOM_INDEX:0", {miz|!f (tau:B->num) M x. (tau x <= M
==> sum (0..tau x) (\i. f i) =
    sum (0..M) (\i. f i * (if i <= tau x then &1 else &0)))
proof
  let f be num->real;
  let tau be B->num;
  let M be num;
  let x be B;
  assume tau x <= M [hyp];
  0..M = (0..tau x) UNION (tau x + 1..M) [first]
  proof
    now [sufficient2]
      let i be num;
      thus 0 <= i /\ i <= M <=> 0 <= i /\ i <= tau x \/ tau x + 1 <= i /\ i <= M by ASM_ARITH_TAC, hyp;
    end;
    forall x'.
        0 <= x' /\ x' <= M <=>
        0 <= x' /\ x' <= tau x \/ tau x + 1 <= x' /\ x' <= M [sufficient] by X_GEN_TAC `i:num`, hyp, sufficient2;
  qed by REWRITE_TAC [EXTENSION; IN_UNION; IN_NUMSEG], sufficient;
  sum (0..tau x) (\i. f i) =
  sum ((0..tau x) UNION (tau x + 1..M))
  (\i. f i * (if i <= tau x then &1 else &0)) [second]
  proof
    DISJOINT (0..tau x) (tau x + 1..M) [fact]
    proof
      now [sufficient12]
        let i be num;
        thus ~((0 <= i /\ i <= tau x) /\ tau x + 1 <= i /\ i <= M) by ASM_ARITH_TAC;
      end;
      forall x'. ~((0 <= x' /\ x' <= tau x) /\ tau x + 1 <= x' /\ x' <= M) [sufficient11] by X_GEN_TAC `i:num`, hyp, sufficient12;
    qed by REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG; NOT_IN_EMPTY], sufficient11;
    sum (0..tau x) (\i. f i * (if i <= tau x then &1 else &0)) =
    sum (0..tau x) (\i. f i) [first2]
    proof
      now [sufficient6]
        let x' be num;
        assume 0 <= x' [hyp2];
        assume x' <= tau x [hyp3];
        thus f x' * (if x' <= tau x then &1 else &0) = f x' by SUBGOAL_THEN `x':num <= tau (x:B)`
          (fun th -> REWRITE_TAC [th; REAL_MUL_RID]), hyp, fact, hyp2, hyp3, hyp3;
      end;
      forall x'.
          0 <= x' /\ x' <= tau x
          ==> f x' * (if x' <= tau x then &1 else &0) = f x' [sufficient5] by REPEAT STRIP_TAC, hyp, fact, sufficient6;
      forall x'.
          x' IN 0..tau x
          ==> (\i. f i * (if i <= tau x then &1 else &0)) x' = (\i. f i) x' [sufficient4] by REWRITE_TAC [IN_NUMSEG], sufficient5;
    qed by MATCH_MP_TAC SUM_EQ, sufficient4;
    sum (0..tau x) (\i. f i) =
    sum (0..tau x) (\i. f i) +
    sum (tau x + 1..M) (\i. f i * (if i <= tau x then &1 else &0)) [second2]
    proof
      sum (tau x + 1..M) (\i. f i * (if i <= tau x then &1 else &0)) = &0 [first3]
      proof
        now [sufficient9]
          let x' be num;
          assume tau x + 1 <= x' [hyp4];
          assume x' <= M [hyp5];
          thus f x' * (if x' <= tau x then &1 else &0) = &0
          proof
            ~(x' <= tau x) [sufficient10] by ASM_ARITH_TAC, hyp4;
          qed by SUBGOAL_THEN `~(x':num <= tau (x:B))`
            (fun th -> REWRITE_TAC [th; REAL_MUL_RZERO]), hyp, fact, hyp4, hyp5, sufficient10;
        end;
        forall x'.
            tau x + 1 <= x' /\ x' <= M
            ==> f x' * (if x' <= tau x then &1 else &0) = &0 [sufficient8] by REPEAT STRIP_TAC, hyp, fact, sufficient9;
        forall x'.
            x' IN tau x + 1..M
            ==> (\i. f i * (if i <= tau x then &1 else &0)) x' = &0 [sufficient7] by REWRITE_TAC [IN_NUMSEG], sufficient8;
      qed by MATCH_MP_TAC SUM_EQ_0, sufficient7;
      sum (0..tau x) (\i. f i) = sum (0..tau x) (\i. f i) + &0 [second3] by REAL_ARITH_TAC, hyp, fact;
    qed by SUBGOAL_THEN
      `sum ((tau (x:B) + 1)..M) (\i. f i * (if i <= tau x then &1 else &0)) = &0`
      SUBST1_TAC, hyp, fact, first3, second3;
    sum (0..tau x) (\i. f i) =
    sum (0..tau x) (\i. f i * (if i <= tau x then &1 else &0)) +
    sum (tau x + 1..M) (\i. f i * (if i <= tau x then &1 else &0)) [sufficient3] by SUBGOAL_THEN
      `sum (0..tau (x:B)) (\i. f i * (if i <= tau x then &1 else &0)) = sum (0..tau x) (\i. f i)`
      SUBST1_TAC, hyp, fact, first2, second2;
  qed by ASM_SIMP_TAC [SUM_UNION; FINITE_NUMSEG], hyp, fact, sufficient3;
qed by SUBGOAL_THEN `0..M = (0..(tau (x:B))) UNION (((tau x) + 1)..M)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* {i <= tau} is in prob_events *)
let STOPPING_TIME_GE_EVENT = Miz3_inline.prove
 (`!p:A prob_space FF (tau:A->num) i.
     filtration p FF /\ stopping_time p FF tau
     ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p`,
  ("@binding:Probability/martingales.ml:1830:4:STOPPING_TIME_GE_EVENT:0", {miz|!(p :(A)prob_space) FF tau i.
    filtration (p :(A)prob_space) FF /\
    stopping_time (p :(A)prob_space) FF tau
    ==> {x | x IN prob_carrier (p :(A)prob_space) /\ i <= tau x} IN
        prob_events (p :(A)prob_space) [1]
proof
  let p be (A)prob_space;
  !FF tau i.
      filtration p FF /\ stopping_time p FF tau
      ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p [2]
  proof
    let FF be num->(A->bool)->bool;
    !tau i.
    filtration p FF /\ stopping_time p FF tau
    ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p [3]
    proof
      let tau be A->num;
      stopping_time p FF tau
      ==> filtration p FF
      ==> {x | x IN prob_carrier p /\ 0 <= tau x} IN prob_events p [4]
      proof
        assume stopping_time p FF tau [5];
        assume filtration p FF [6];
        {x | x IN prob_carrier p /\ 0 <= tau x} = prob_carrier p [7]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EXTENSION; IN_ELIM_THM; LE_0]),6,5;
        prob_carrier p IN prob_events p [8]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [PROB_CARRIER_IN_EVENTS]),6,5;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "{x:A | x IN prob_carrier p /\\ 0 <= tau x} = prob_carrier p")
  SUBST1_TAC),6,5,7,8;
      filtration p FF /\ stopping_time p FF tau
      ==> {x | x IN prob_carrier p /\ 0 <= tau x} IN prob_events p [9]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
      !i.
          (filtration p FF /\ stopping_time p FF tau
           ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p)
          ==> filtration p FF /\ stopping_time p FF tau
          ==> {x | x IN prob_carrier p /\ SUC i <= tau x} IN
              prob_events p [10]
      proof
        let i be num;
        assume filtration p FF /\ stopping_time p FF tau
               ==> {x | x IN prob_carrier p /\ i <= tau x} IN
                   prob_events p [11];
        stopping_time p FF tau
        ==> filtration p FF
        ==> {x | x IN prob_carrier p /\ SUC i <= tau x} IN
            prob_events p [12]
        proof
          assume stopping_time p FF tau [13];
          assume filtration p FF [14];
          !x.
              (x IN prob_carrier p /\ SUC i <= tau x) =
              (x IN prob_carrier p /\ tau x > i) [15]
          proof
            let x be A;
            x IN prob_carrier p
            ==> (x IN prob_carrier p /\ SUC i <= tau x) =
                (x IN prob_carrier p /\ tau x > i) [16]
            proof
              assume x IN prob_carrier p [17];
              (SUC i <= tau x) = (i < tau x) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),11,14,13,17;
              (SUC i <= tau x) = (tau x > i) [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GT]),11,14,13,17,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),11,14,13,17,19;
            ~(x IN prob_carrier p)
            ==> (x IN prob_carrier p /\ SUC i <= tau x) =
                (x IN prob_carrier p /\ tau x > i) [20]
            proof
              assume ~(x IN prob_carrier p) [21];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),11,14,13,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN prob_carrier p")),11,14,13,16,20;
          {x | x IN prob_carrier p /\ SUC i <= tau x} =
          {x | x IN prob_carrier p /\ tau x > i} [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),11,14,13,15;
          {x | x IN prob_carrier p /\ tau x > i} IN FF i
          ==> {x | x IN prob_carrier p /\ tau x > i} IN prob_events p [23]
          proof
            assume {x | x IN prob_carrier p /\ tau x > i} IN FF i [24];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),11,14,13,24;
          (filtration p FF /\ stopping_time p FF tau
           ==> {x | x IN prob_carrier p /\ tau x > i} IN FF i)
          ==> {x | x IN prob_carrier p /\ tau x > i} IN prob_events p [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),11,14,13,23;
          {x | x IN prob_carrier p /\ tau x > i} IN prob_events p [26] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "FF:num->(A->bool)->bool";
     parse_term "tau:A->num";
     parse_term "i:num"] STOPPING_TIME_GT_IN_FF)),11,14,13,25;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ SUC i <= tau x} = {x | x IN prob_carrier p /\\ tau x > i}")
  SUBST1_TAC),11,14,13,22,26;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),11,12;
    qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* {SUC n <= tau} is in FF n *)
let STOPPING_TIME_SUC_GE_IN_FF = Miz3_inline.prove
 (`!p:A prob_space FF (tau:A->num) n.
     filtration p FF /\ stopping_time p FF tau
     ==> {x | x IN prob_carrier p /\ SUC n <= tau x} IN FF n`,
  ("@binding:Probability/martingales.ml:1846:4:STOPPING_TIME_SUC_GE_IN_FF:0", {miz|!(p :(A)prob_space) FF tau n.
    filtration (p :(A)prob_space) FF /\
    stopping_time (p :(A)prob_space) FF tau
    ==> {x | x IN prob_carrier (p :(A)prob_space) /\ SUC n <= tau x} IN
        FF n [1]
proof
  !(p :(A)prob_space) tau FF n.
      stopping_time (p :(A)prob_space) FF tau
      ==> filtration (p :(A)prob_space) FF
      ==> {x | x IN prob_carrier (p :(A)prob_space) /\ SUC n <= tau x} IN
          FF n [2]
  proof
    let p be (A)prob_space;
    let tau be A->num;
    let FF be num->(A->bool)->bool;
    let n be num;
    assume stopping_time p FF tau [3];
    assume filtration p FF [4];
    !x.
    (x IN prob_carrier p /\ SUC n <= tau x) =
    (x IN prob_carrier p /\ tau x > n) [5]
    proof
      let x be A;
      x IN prob_carrier p
      ==> (x IN prob_carrier p /\ SUC n <= tau x) =
          (x IN prob_carrier p /\ tau x > n) [6]
      proof
        assume x IN prob_carrier p [7];
        (SUC n <= tau x) = (n < tau x) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,7;
        (SUC n <= tau x) = (tau x > n) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GT]),4,3,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,9;
      ~(x IN prob_carrier p)
      ==> (x IN prob_carrier p /\ SUC n <= tau x) =
          (x IN prob_carrier p /\ tau x > n) [10]
      proof
        assume ~(x IN prob_carrier p) [11];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN prob_carrier p")),4,3,6,10;
    {x | x IN prob_carrier p /\ SUC n <= tau x} =
    {x | x IN prob_carrier p /\ tau x > n} [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),4,3,5;
    filtration p FF /\ stopping_time p FF tau [13]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    {x | x IN prob_carrier p /\ tau x > n} IN FF n [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC STOPPING_TIME_GT_IN_FF),4,3,13;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ SUC n <= tau x} = {x | x IN prob_carrier p /\\ tau x > n}")
  SUBST1_TAC),4,3,12,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* E[X_i * 1_{i<=tau}] = mu * P(i <= tau) *)
let WALD_TERM_EXPECTATION = Miz3_inline.prove
 (`!p:A prob_space FF (X:num->A->real) (tau:A->num) (M:num) (mu:real) i.
     filtration p FF /\
     (!n. n <= M ==> simple_rv p (X n)) /\
     (!n. n <= M ==> simple_expectation p (X n) = mu) /\
     (!n. n <= M ==> !a. a IN FF n ==>
       simple_expectation p (\x. X (SUC n) x * indicator_fn a x) = mu * prob p a) /\
     bounded_stopping_time p FF tau M /\
     i <= M
     ==> simple_expectation p
           (\x. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
         mu * prob p {y | y IN prob_carrier p /\ i <= tau y}`,
  ("@binding:Probability/martingales.ml:1857:4:WALD_TERM_EXPECTATION:0", {miz|!(p :(A)prob_space) FF X tau M mu i.
    filtration (p :(A)prob_space) FF /\
    (!n. n <= M ==> simple_rv (p :(A)prob_space) (X n)) /\
    (!n. n <= M ==> simple_expectation (p :(A)prob_space) (X n) = mu) /\
    (!n.
         n <= M
         ==> (!a.
                  a IN FF n
                  ==> simple_expectation (p :(A)prob_space)
                      (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                      real_mul mu (prob (p :(A)prob_space) a))) /\
    bounded_stopping_time (p :(A)prob_space) FF tau M /\
    i <= M
    ==> simple_expectation (p :(A)prob_space)
        (\x.
             real_mul (X i x)
             (indicator_fn
              {y | y IN prob_carrier (p :(A)prob_space) /\ i <= tau y}
             x)) =
        real_mul mu
        (prob (p :(A)prob_space)
        {y | y IN prob_carrier (p :(A)prob_space) /\ i <= tau y}) [1]
proof
  !FF M i X mu (p :(A)prob_space) tau.
      filtration (p :(A)prob_space) FF /\
      (!n. n <= M ==> simple_rv (p :(A)prob_space) (X n)) /\
      (!n. n <= M ==> simple_expectation (p :(A)prob_space) (X n) = mu) /\
      (!n.
           n <= M
           ==> (!a.
                    a IN FF n
                    ==> simple_expectation (p :(A)prob_space)
                        (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                        real_mul mu (prob (p :(A)prob_space) a))) /\
      bounded_stopping_time (p :(A)prob_space) FF tau M /\
      i <= M
      ==> simple_expectation (p :(A)prob_space)
          (\x.
               real_mul (X i x)
               (indicator_fn
                {y | y IN prob_carrier (p :(A)prob_space) /\ i <= tau y}
               x)) =
          real_mul mu
          (prob (p :(A)prob_space)
          {y | y IN prob_carrier (p :(A)prob_space) /\ i <= tau y}) [2]
  proof
    let FF be num->(A->bool)->bool;
    let M i be num;
    let X be num->A->real;
    let mu be real;
    let p be (A)prob_space;
    let tau be A->num;
    i <= M
    ==> bounded_stopping_time p FF tau M
    ==> (!n.
    n <= M
    ==> (!a.
            a IN FF n
            ==> simple_expectation p
                (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                real_mul mu (prob p a)))
    ==> (!n. n <= M ==> simple_expectation p (X n) = mu)
    ==> (!n. n <= M ==> simple_rv p (X n))
    ==> filtration p FF
    ==> simple_expectation p
    (\x.
    real_mul (X i x)
    (indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
    real_mul mu (prob p {y | y IN prob_carrier p /\ i <= tau y}) [3]
    proof
      assume i <= M [4];
      assume bounded_stopping_time p FF tau M [5];
      assume !n.
                 n <= M
                 ==> (!a.
                          a IN FF n
                          ==> simple_expectation p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn a x)) =
                              real_mul mu (prob p a)) [6];
      assume !n. n <= M ==> simple_expectation p (X n) = mu [7];
      assume !n. n <= M ==> simple_rv p (X n) [8];
      assume filtration p FF [9];
      stopping_time p FF tau [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),9,8,7,6,5,4;
      stopping_time p FF tau
      ==> simple_expectation p
          (\x.
               real_mul (X i x)
               (indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
          real_mul mu (prob p {y | y IN prob_carrier p /\ i <= tau y}) [11]
      proof
        assume stopping_time p FF tau [12];
        (?n. i = SUC n)
        ==> simple_expectation p
            (\x.
                 real_mul (X i x)
                 (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                 x)) =
            real_mul mu
            (prob p {y | y IN prob_carrier p /\ i <= tau y}) [13]
        proof
          assume ?n. i = SUC n [14];
          !n.
              i = SUC n
              ==> simple_expectation p
                  (\x.
                       real_mul (X i x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ i <= tau y}
                       x)) =
                  real_mul mu
                  (prob p {y | y IN prob_carrier p /\ i <= tau y}) [15]
          proof
            let n be num;
            assume i = SUC n [16];
            SUC n <= M ==> n <= M [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),9,8,7,6,5,12,16;
            i <= M ==> n <= M [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,12,16,17;
            n <= M [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(i:num) <= M")),9,8,7,6,5,4,12,16,18;
            n <= M
            ==> simple_expectation p
                (\x.
                     real_mul (X (SUC n) x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ SUC n <= tau y}
                     x)) =
                real_mul mu
                (prob p {y | y IN prob_carrier p /\ SUC n <= tau y}) [20]
            proof
              assume n <= M [21];
              filtration p FF /\ stopping_time p FF tau [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),9,8,7,6,5,4,12,16,21;
              {y | y IN prob_carrier p /\ SUC n <= tau y} IN FF n [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC STOPPING_TIME_SUC_GE_IN_FF),9,8,7,6,5,4,12,16,21,22;
              {y | y IN prob_carrier p /\ SUC n <= tau y} IN FF n
              ==> simple_expectation p
                  (\x.
                       real_mul (X (SUC n) x)
                       (indicator_fn
                        {y | y IN prob_carrier p /\ SUC n <= tau y}
                       x)) =
                  real_mul mu
                  (prob p {y | y IN prob_carrier p /\ SUC n <= tau y}) [24]
              proof
                assume {y | y IN prob_carrier p /\ SUC n <= tau y} IN
                       FF n [25];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),9,8,7,6,5,4,12,16,21,25;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ SUC n <= (tau:A->num) y} IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),9,8,7,6,5,4,12,16,21,23,24;
            simple_expectation p
            (\x.
                 real_mul (X (SUC n) x)
                 (indicator_fn
                  {y | y IN prob_carrier p /\ SUC n <= tau y}
                 x)) =
            real_mul mu
            (prob p {y | y IN prob_carrier p /\ SUC n <= tau y}) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n:num <= M") ASSUME_TAC),9,8,7,6,5,4,12,16,19,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,4,12,16,26;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_TAC (parse_term "n:num"))),9,8,7,6,5,4,12,14,15;
        ~(?n. i = SUC n)
        ==> simple_expectation p
            (\x.
                 real_mul (X i x)
                 (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                 x)) =
            real_mul mu
            (prob p {y | y IN prob_carrier p /\ i <= tau y}) [27]
        proof
          assume ~(?n. i = SUC n) [28];
          i = 0 [29]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [num_CASES]),9,8,7,6,5,4,12,28;
          ~(?n. 0 = SUC n)
          ==> stopping_time p FF tau
          ==> 0 <= M
          ==> simple_expectation p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ 0 <= tau y}
                   x)) =
              real_mul mu
              (prob p {y | y IN prob_carrier p /\ 0 <= tau y}) [30]
          proof
            assume ~(?n. 0 = SUC n) [31];
            assume stopping_time p FF tau [32];
            assume 0 <= M [33];
            !x.
                x IN prob_carrier p
                ==> real_mul (X 0 x)
                    (indicator_fn
                     {y | y IN prob_carrier p /\ 0 <= tau y}
                    x) =
                    X 0 x [34]
            proof
              let x be A;
              x IN prob_carrier p
              ==> real_mul (X 0 x)
                  (indicator_fn {y | y IN prob_carrier p /\ 0 <= tau y}
                  x) =
                  X 0 x [35]
              proof
                assume x IN prob_carrier p [36];
                real_mul (X 0 x)
                (if x IN prob_carrier p
                 then (real_of_num 1)
                 else (real_of_num 0)) =
                X 0 x [37]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_RID]),9,8,7,6,5,33,32,31,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM; LE_0]),9,8,7,6,5,33,32,31,36,37;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,8,7,6,5,33,32,31,35;
            (!x.
                 x IN prob_carrier p
                 ==> real_mul (X 0 x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ 0 <= tau y}
                     x) =
                     X 0 x)
            ==> simple_expectation p
                (\x.
                     real_mul (X 0 x)
                     (indicator_fn
                      {y | y IN prob_carrier p /\ 0 <= tau y}
                     x)) =
                real_mul mu
                (prob p {y | y IN prob_carrier p /\ 0 <= tau y}) [38]
            proof
              assume !x.
                         x IN prob_carrier p
                         ==> real_mul (X 0 x)
                             (indicator_fn
                              {y | y IN prob_carrier p /\ 0 <= tau y}
                             x) =
                             X 0 x [39];
              !x.
                  x IN prob_carrier p
                  ==> (\x.
                           real_mul (X 0 x)
                           (indicator_fn
                            {y | y IN prob_carrier p /\ 0 <= tau y}
                           x))
                      x =
                      X 0 x [40]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ETA_AX])),9,8,7,6,5,33,32,31,39;
              simple_expectation p
              (\x.
                   real_mul (X 0 x)
                   (indicator_fn
                    {y | y IN prob_carrier p /\ 0 <= tau y}
                   x)) =
              simple_expectation p (X 0) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIMPLE_EXPECTATION_EXT),9,8,7,6,5,33,32,31,39,40;
              {y | y IN prob_carrier p /\ 0 <= tau y} = prob_carrier p [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EXTENSION; IN_ELIM_THM; LE_0]),9,8,7,6,5,33,32,31,39;
              prob p (prob_carrier p) = (real_of_num 1) [43]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [PROB_SPACE]),9,8,7,6,5,33,32,31,39;
              prob p {y | y IN prob_carrier p /\ 0 <= tau y} =
              (real_of_num 1) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{y:A | y IN prob_carrier p /\\ 0 <= (tau:A->num) y} = prob_carrier p")
  SUBST1_TAC),9,8,7,6,5,33,32,31,39,42,43;
              simple_expectation p (X 0) = mu [45]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_0]),9,8,7,6,5,33,32,31,39;
              simple_expectation p (X 0) = real_mul mu (real_of_num 1) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID; ETA_AX]),9,8,7,6,5,33,32,31,39,45;
              simple_expectation p (X 0) =
              real_mul mu
              (prob p {y | y IN prob_carrier p /\ 0 <= tau y}) [47] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prob (p:A prob_space) {y | y IN prob_carrier p /\\ 0 <= (tau:A->num) y} = &1")
  SUBST1_TAC),9,8,7,6,5,33,32,31,39,44,46;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "simple_expectation (p:A prob_space) (\\x. (X:num->A->real) 0 x *\n     indicator_fn {y | y IN prob_carrier p /\\ 0 <= tau y} x) = simple_expectation p (X 0)")
  SUBST1_TAC),9,8,7,6,5,33,32,31,39,41,47;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x:A. x IN prob_carrier p ==>\n     (X:num->A->real) 0 x * indicator_fn {y | y IN prob_carrier p /\\ 0 <= (tau:A->num) y} x = X 0 x")
  ASSUME_TAC),9,8,7,6,5,33,32,31,34,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "i = 0") SUBST_ALL_TAC),9,8,7,6,5,4,12,28,29,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?n. i = SUC n")),9,8,7,6,5,4,12,13,27;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),9,8,7,6,5,4,10,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Sum of indicators = SUC(tau) *)
let INDICATOR_SUM_STOPPING_TIME = Miz3_inline.prove
 (`!p:A prob_space (tau:A->num) M x.
     x IN prob_carrier p /\ tau x <= M
     ==> sum(0..M) (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) = &(SUC(tau x))`,
  ("@binding:Probability/martingales.ml:1893:4:INDICATOR_SUM_STOPPING_TIME:0", {miz|!p tau M (x :A).
    (x :A) IN prob_carrier p /\ tau (x :A) <= M
    ==> sum (0..M)
        (\i.
             indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
             (x :A)) =
        (real_of_num (SUC (tau (x :A)))) [1]
proof
  !M p tau (x :A).
      (x :A) IN prob_carrier p /\ tau (x :A) <= M
      ==> sum (0..M)
          (\i.
               indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
               (x :A)) =
          (real_of_num (SUC (tau (x :A)))) [2]
  proof
    let M be num;
    let p be (A)prob_space;
    let tau be A->num;
    let x be A;
    tau x <= M
    ==> x IN prob_carrier p
    ==> sum (0..M) (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
    (real_of_num (SUC (tau x))) [3]
    proof
      assume tau x <= M [4];
      assume x IN prob_carrier p [5];
      !i.
          (0 <= i /\ i <= M) =
          (0 <= i /\ i <= tau x \/ tau x + 1 <= i /\ i <= M) [6]
      proof
        let i be num;
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,4;
      !x'.
          (0 <= x' /\ x' <= M) =
          (0 <= x' /\ x' <= tau x \/ tau x + 1 <= x' /\ x' <= M) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,6;
      0..M = (0..tau x) UNION (tau x + 1..M) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_NUMSEG]),5,4,7;
      !i. ~((0 <= i /\ i <= tau x) /\ tau x + 1 <= i /\ i <= M) [9]
      proof
        let i be num;
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),5,4;
      !x'. ~((0 <= x' /\ x' <= tau x) /\ tau x + 1 <= x' /\ x' <= M) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "i:num")),5,4,9;
      DISJOINT (0..tau x) (tau x + 1..M) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG; NOT_IN_EMPTY]),5,4,10;
      DISJOINT (0..tau x) (tau x + 1..M)
      ==> sum ((0..tau x) UNION (tau x + 1..M))
          (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
          (real_of_num (SUC (tau x))) [12]
      proof
        assume DISJOINT (0..tau x) (tau x + 1..M) [13];
        !x'.
            x' <= tau x
            ==> 0 <= x'
            ==> indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x =
                (real_of_num 1) [14]
        proof
          let x' be num;
          assume x' <= tau x [15];
          assume 0 <= x' [16];
          (if x IN prob_carrier p /\ x' <= tau x
           then (real_of_num 1)
           else (real_of_num 0)) =
          (real_of_num 1) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,13,16,15,5;
          ~(x IN prob_carrier p)
          ==> (if x IN prob_carrier p /\ x' <= tau x
               then (real_of_num 1)
               else (real_of_num 0)) =
              (real_of_num 1) [18]
          proof
            assume ~(x IN prob_carrier p) [19];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,13,16,15,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,13,16,15,17;
        !x'.
            0 <= x' /\ x' <= tau x
            ==> indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x =
                (real_of_num 1) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,13,14;
        !x'.
            x' IN 0..tau x
            ==> (\i.
                     indicator_fn
                     {y | y IN prob_carrier p /\ i <= tau y}
                     x)
                x' =
                (\i. (real_of_num 1)) x' [21]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG])),5,4,13,20;
        sum (0..tau x)
        (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
        sum (0..tau x) (\i. (real_of_num 1)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),5,4,13,21;
        !x'.
            x' <= M
            ==> tau x + 1 <= x'
            ==> indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x =
                (real_of_num 0) [23]
        proof
          let x' be num;
          assume x' <= M [24];
          assume tau x + 1 <= x' [25];
          x IN prob_carrier p /\ x' <= tau x
          ==> (real_of_num 1) = (real_of_num 0) [26]
          proof
            assume x IN prob_carrier p /\ x' <= tau x [27];
            x' <= tau x ==> (real_of_num 1) = (real_of_num 0) [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,13,25,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),5,4,13,25,24,27,28;
          ~(x IN prob_carrier p /\ x' <= tau x)
          ==> (real_of_num 0) = (real_of_num 0) [29]
          proof
            assume ~(x IN prob_carrier p /\ x' <= tau x) [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REWRITE_TAC []),5,4,13,25,24,30;
          (if x IN prob_carrier p /\ x' <= tau x
           then (real_of_num 1)
           else (real_of_num 0)) =
          (real_of_num 0) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,13,25,24,26,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,13,25,24,31;
        !x'.
            tau x + 1 <= x' /\ x' <= M
            ==> indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x =
                (real_of_num 0) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,13,23;
        !x'.
            x' IN tau x + 1..M
            ==> (\i.
                     indicator_fn
                     {y | y IN prob_carrier p /\ i <= tau y}
                     x)
                x' =
                (real_of_num 0) [33]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG])),5,4,13,32;
        sum (tau x + 1..M)
        (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
        (real_of_num 0) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_0),5,4,13,33;
        (real_of_num (tau x + 1)) =
        real_add (real_of_num (tau x)) (real_of_num 1) [35]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),5,4,13;
        real_mul (real_of_num (tau x + 1)) (real_of_num 1) =
        (real_of_num (SUC (tau x))) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID; GSYM REAL_OF_NUM_SUC]),5,4,13,35;
        real_add (sum (0..tau x) (\i. (real_of_num 1))) (real_of_num 0) =
        (real_of_num (SUC (tau x))) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_RID; SUM_CONST_NUMSEG; SUB_0]),5,4,13,36;
        real_add (sum (0..tau x) (\i. (real_of_num 1)))
        (sum (tau x + 1..M)
        (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
        (real_of_num (SUC (tau x))) [38] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum ((tau (x:A) + 1)..M) (\\i. indicator_fn {y:A | y IN prob_carrier p /\\ i <= (tau:A->num) y} x) = &0")
  SUBST1_TAC),5,4,13,34,37;
        real_add
        (sum (0..tau x)
        (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
        (sum (tau x + 1..M)
        (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
        (real_of_num (SUC (tau x))) [39] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum (0..tau (x:A)) (\\i. indicator_fn {y:A | y IN prob_carrier p /\\ i <= (tau:A->num) y} x) = sum (0..tau x) (\\i. &1)")
  SUBST1_TAC),5,4,13,22,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [SUM_UNION; FINITE_NUMSEG]),5,4,13,39;
      sum ((0..tau x) UNION (tau x + 1..M))
      (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
      (real_of_num (SUC (tau x))) [40] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "DISJOINT (0..tau (x:A)) ((tau x + 1)..M)")
  ASSUME_TAC),5,4,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "0..M = (0..tau (x:A)) UNION ((tau x + 1)..M)")
  SUBST1_TAC),5,4,8,40;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Wald's Equation *)
let WALD_EQUATION = Miz3_inline.prove
 (`!p:A prob_space FF (X:num->A->real) (tau:A->num) (M:num) (mu:real).
     filtration p FF /\
     (!n. n <= M ==> simple_rv p (X n)) /\
     (!n. n <= M ==> simple_expectation p (X n) = mu) /\
     (!n. n <= M ==> !a. a IN FF n ==>
       simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
       mu * prob p a) /\
     bounded_stopping_time p FF tau M
     ==> simple_expectation p (\x. sum(0..tau x) (\i. X i x)) =
         mu * simple_expectation p (\x. &(SUC(tau x)))`,
  ("@binding:Probability/martingales.ml:1919:4:WALD_EQUATION:0", {miz|!(p:(A)prob_space) FF X tau M mu. (filtration p FF /\
(forall n. n <= M ==> simple_rv p (X n)) /\
(forall n. n <= M ==> simple_expectation p (X n) = mu) /\
(forall n.
     n <= M
     ==> (forall a.
              a IN FF n
              ==> simple_expectation p
                  (\x. X (SUC n) x * indicator_fn a x) =
                  mu * prob p a)) /\
bounded_stopping_time p FF tau M
==> simple_expectation p (\x. sum (0..tau x) (\i. X i x)) =
    mu * simple_expectation p (\x. &(SUC (tau x))))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  let M be num;
  let mu be real;
  assume filtration p FF /\
  (forall n. n <= M ==> simple_rv p (X n)) /\
  (forall n. n <= M ==> simple_expectation p (X n) = mu) /\
  (forall n.
       n <= M
       ==> (forall a.
                a IN FF n
                ==> simple_expectation p
                    (\x. X (SUC n) x * indicator_fn a x) =
                    mu * prob p a)) /\
  bounded_stopping_time p FF tau M [hyp];
  stopping_time p FF tau /\
  (forall x. x IN prob_carrier p ==> tau x <= M) [first]
  proof
    bounded_stopping_time p FF tau M
    ==> stopping_time p FF tau /\
        (forall x. x IN prob_carrier p ==> tau x <= M) [sufficient] by REWRITE_TAC [bounded_stopping_time];
  qed by MATCH_MP_TAC, sufficient, hyp;
  now [second]
    assume stopping_time p FF tau [hyp2];
    assume forall x. x IN prob_carrier p ==> tau x <= M [hyp3];
    thus simple_expectation p (\x. sum (0..tau x) (\i. X i x)) =
    mu * simple_expectation p (\x. &(SUC (tau x)))
    proof
      forall i. {y | y IN prob_carrier p /\ i <= tau y} IN prob_events p [fact]
      proof
        let i be num;
        (filtration p FF /\ stopping_time p FF tau
         ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p)
        ==> {y | y IN prob_carrier p /\ i <= tau y} IN prob_events p [sufficient32] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `FF:num->(A->bool)->bool`;
           `tau:A->num`;
           `i:num`] STOPPING_TIME_GE_EVENT), hyp, hyp2, hyp3, sufficient32;
      forall i.
          i <= M
          ==> simple_rv p
              (\x.
                   X i x *
                   indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [fact2]
      proof
        let i be num;
        assume i <= M [hyp13];
        simple_rv p (X i) /\
        simple_rv p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}) [sufficient30]
        proof
          thus simple_rv p (X i) by ASM_SIMP_TAC [], hyp, hyp2, hyp3, fact, hyp13;
          thus simple_rv p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})
          proof
            {y | y IN prob_carrier p /\ i <= tau y} IN prob_events p [sufficient31] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, hyp13;
          qed by MATCH_MP_TAC SIMPLE_RV_INDICATOR, sufficient31;
        end;
        (simple_rv p (X i) /\
         simple_rv p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})
         ==> simple_rv p
             (\x.
                  X i x *
                  indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
        ==> simple_rv p
            (\x.
                 X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [sufficient29] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, hyp3, fact, hyp13, sufficient30;
      qed by MP_TAC
        (ISPECL
           [`p:A prob_space`;
           `(X:num->A->real) i`;
           `indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y}`]
           SIMPLE_RV_MUL), hyp, hyp2, hyp3, fact, hyp13, sufficient29;
      forall x.
          x IN prob_carrier p
          ==> sum (0..tau x) (\i. X i x) =
              sum (0..M)
              (\i.
                   X i x *
                   indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [fact3]
      proof
        let x be A;
        assume x IN prob_carrier p [hyp10];
        tau x <= M [fact5] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, fact, fact2, hyp10;
        now [sufficient27]
          let x' be num;
          assume 0 <= x' [hyp11];
          assume x' <= M [hyp12];
          thus X x' x * (if x' <= tau x then &1 else &0) =
          X x' x * indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x
          proof
            (if x' <= tau x then &1 else &0) =
            indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x [sufficient28] by (REWRITE_TAC [indicator_fn; IN_ELIM_THM] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fact, fact2, hyp10, fact5, hyp11, hyp12;
          qed by AP_TERM_TAC, sufficient28;
        end;
        forall x'.
            0 <= x' /\ x' <= M
            ==> X x' x * (if x' <= tau x then &1 else &0) =
                X x' x *
                indicator_fn {y | y IN prob_carrier p /\ x' <= tau y} x [sufficient26] by REPEAT STRIP_TAC, hyp, hyp2, hyp3, fact, fact2, hyp10, fact5, sufficient27;
        forall x'.
            x' IN 0..M
            ==> (\i. X i x * (if i <= tau x then &1 else &0)) x' =
                (\i.
                     X i x *
                     indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)
                x' [sufficient25] by REWRITE_TAC [IN_NUMSEG], sufficient26;
        sum (0..M) (\i. X i x * (if i <= tau x then &1 else &0)) =
        sum (0..M)
        (\i. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [sufficient24] by MATCH_MP_TAC SUM_EQ, sufficient25;
        sum (0..tau x) (\i. X i x) =
        sum (0..M) (\i. X i x * (if i <= tau x then &1 else &0))
        ==> sum (0..tau x) (\i. X i x) =
            sum (0..M)
            (\i.
                 X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [sufficient23] by DISCH_THEN (fun th -> REWRITE_TAC [th]), hyp, hyp2, hyp3, fact, fact2, hyp10, fact5, sufficient24;
        (tau x <= M
         ==> sum (0..tau x) (\i. (\i. X i x) i) =
             sum (0..M) (\i. (\i. X i x) i * (if i <= tau x then &1 else &0)))
        ==> sum (0..tau x) (\i. X i x) =
            sum (0..M)
            (\i.
                 X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [sufficient22] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, fact2, hyp10, fact5, sufficient23;
      qed by MP_TAC
        (ISPECL
           [`\i. (X:num->A->real) i x`;
           `tau:A->num`;
           `M:num`;
           `x:A`] SUM_RANDOM_INDEX), hyp, hyp2, hyp3, fact, fact2, hyp10, fact5, sufficient22;
      simple_expectation p (\x. sum (0..tau x) (\i. X i x)) =
      simple_expectation p
      (\x.
           sum (0..M)
           (\i.
                X i x *
                indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) [first2]
      proof
        forall x.
            x IN prob_carrier p
            ==> (\x. sum (0..tau x) (\i. X i x)) x =
                (\x.
                     sum (0..M)
                     (\i.
                          X i x *
                          indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                          x))
                x [sufficient2] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3;
      qed by MATCH_MP_TAC SIMPLE_EXPECTATION_EXT, sufficient2;
      simple_expectation p
      (\x.
           sum (0..M)
           (\i.
                X i x *
                indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
      mu * simple_expectation p (\x. &(SUC (tau x))) [second2]
      proof
        simple_expectation p
        (\x.
             sum (0..M)
             (\i.
                  X i x *
                  indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
        sum (0..M)
        (\i.
             simple_expectation p
             (\x.
                  X i x *
                  indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) [first3]
        proof
          ((forall i.
                i <= M
                ==> simple_rv p
                    (\x.
                         X i x *
                         indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
           ==> simple_expectation p
               (\x.
                    sum (0..M)
                    (\i.
                         X i x *
                         indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
               sum (0..M)
               (\i.
                    simple_expectation p
                    (\x.
                         X i x *
                         indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)))
          ==> simple_expectation p
              (\x.
                   sum (0..M)
                   (\i.
                        X i x *
                        indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
              sum (0..M)
              (\i.
                   simple_expectation p
                   (\x.
                        X i x *
                        indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) [sufficient4] by (DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fact, fact2, fact3;
          ((forall i.
                i <= M
                ==> simple_rv p
                    ((\i x.
                          X i x *
                          indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)
                    i))
           ==> simple_expectation p
               (\x.
                    sum (0..M)
                    (\i.
                         (\i x.
                              X i x *
                              indicator_fn
                              {y | y IN prob_carrier p /\ i <= tau y}
                              x)
                         i
                         x)) =
               sum (0..M)
               (\i.
                    simple_expectation p
                    ((\i x.
                          X i x *
                          indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)
                    i)))
          ==> simple_expectation p
              (\x.
                   sum (0..M)
                   (\i.
                        X i x *
                        indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
              sum (0..M)
              (\i.
                   simple_expectation p
                   (\x.
                        X i x *
                        indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) [sufficient3] by REWRITE_TAC [], sufficient4;
        qed by MP_TAC
          (ISPECL
             [`p:A prob_space`;
             `\i (x:A). (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x`;
             `M:num`] SIMPLE_EXPECTATION_SUM_NUMSEG), hyp, hyp2, hyp3, fact, fact2, fact3, sufficient3;
        sum (0..M)
        (\i.
             simple_expectation p
             (\x.
                  X i x *
                  indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
        mu * simple_expectation p (\x. &(SUC (tau x))) [second3]
        proof
          forall i.
              i <= M
              ==> simple_expectation p
                  (\x.
                       X i x *
                       indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
                  mu * prob p {y | y IN prob_carrier p /\ i <= tau y} [fact4]
          proof
            let i be num;
            assume i <= M [hyp9];
            (filtration p FF /\
             (forall n. n <= M ==> simple_rv p (X n)) /\
             (forall n. n <= M ==> simple_expectation p (X n) = mu) /\
             (forall n.
                  n <= M
                  ==> (forall a.
                           a IN FF n
                           ==> simple_expectation p
                               (\x. X (SUC n) x * indicator_fn a x) =
                               mu * prob p a)) /\
             bounded_stopping_time p FF tau M /\
             i <= M
             ==> simple_expectation p
                 (\x.
                      X i x *
                      indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
                 mu * prob p {y | y IN prob_carrier p /\ i <= tau y})
            ==> simple_expectation p
                (\x.
                     X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
                mu * prob p {y | y IN prob_carrier p /\ i <= tau y} [sufficient21] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3, hyp9;
          qed by MP_TAC
            (ISPECL
               [`p:A prob_space`;
               `FF:num->(A->bool)->bool`;
               `X:num->A->real`;
               `tau:A->num`;
               `M:num`;
               `mu:real`;
               `i:num`] WALD_TERM_EXPECTATION), hyp, hyp2, hyp3, fact, fact2, fact3, hyp9, sufficient21;
          sum (0..M)
          (\i.
               simple_expectation p
               (\x.
                    X i x *
                    indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
          sum (0..M) (\i. mu * prob p {y | y IN prob_carrier p /\ i <= tau y}) [first4]
          proof
            forall x.
                0 <= x /\ x <= M
                ==> simple_expectation p
                    (\x'.
                         X x x' *
                         indicator_fn {y | y IN prob_carrier p /\ x <= tau y} x') =
                    mu * prob p {y | y IN prob_carrier p /\ x <= tau y} [sufficient6]
            proof
              let x be num;
              assume 0 <= x /\ x <= M [hyp4];
            qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp4;
            forall x.
                x IN 0..M
                ==> (\i.
                         simple_expectation p
                         (\x.
                              X i x *
                              indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                              x))
                    x =
                    (\i. mu * prob p {y | y IN prob_carrier p /\ i <= tau y}) x [sufficient5] by REWRITE_TAC [IN_NUMSEG], sufficient6;
          qed by MATCH_MP_TAC SUM_EQ, sufficient5;
          sum (0..M) (\i. mu * prob p {y | y IN prob_carrier p /\ i <= tau y}) =
          mu * simple_expectation p (\x. &(SUC (tau x))) [second4]
          proof
            sum (0..M) (\i. prob p {y | y IN prob_carrier p /\ i <= tau y}) =
            sum (0..M)
            (\i.
                 simple_expectation p
                 (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [first5]
            proof
              forall x.
                  0 <= x /\ x <= M
                  ==> prob p {y | y IN prob_carrier p /\ x <= tau y} =
                      simple_expectation p
                      (indicator_fn {y | y IN prob_carrier p /\ x <= tau y}) [sufficient10]
              proof
                let x be num;
                assume 0 <= x /\ x <= M [hyp5];
                {y | y IN prob_carrier p /\ x <= tau y} IN prob_events p [sufficient12] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp5;
                simple_expectation p
                (indicator_fn {y | y IN prob_carrier p /\ x <= tau y}) =
                prob p {y | y IN prob_carrier p /\ x <= tau y} [sufficient11] by MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR, sufficient12;
              qed by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp5, sufficient11;
              forall x.
                  x IN 0..M
                  ==> (\i. prob p {y | y IN prob_carrier p /\ i <= tau y}) x =
                      (\i.
                           simple_expectation p
                           (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}))
                      x [sufficient9] by REWRITE_TAC [IN_NUMSEG], sufficient10;
            qed by MATCH_MP_TAC SUM_EQ, sufficient9;
            sum (0..M)
            (\i.
                 simple_expectation p
                 (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) =
            simple_expectation p (\x. &(SUC (tau x))) [second5]
            proof
              simple_expectation p (\x. &(SUC (tau x))) =
              simple_expectation p
              (\x.
                   sum (0..M)
                   (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) [first6]
              proof
                forall x.
                    x IN prob_carrier p
                    ==> (\x. &(SUC (tau x))) x =
                        (\x.
                             sum (0..M)
                             (\i.
                                  indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                                  x))
                        x [sufficient14]
                proof
                  let x be A;
                  assume x IN prob_carrier p [hyp6];
                  (x IN prob_carrier p /\ tau x <= M
                   ==> sum (0..M)
                       (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
                       &(SUC (tau x)))
                  ==> (\x.
                           sum (0..M)
                           (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
                      x =
                      (\x. &(SUC (tau x))) x [sufficient16] by ASM_SIMP_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp6;
                  (\x.
                       sum (0..M)
                       (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
                  x =
                  (\x. &(SUC (tau x))) x [sufficient15] by MP_TAC
                    (ISPECL
                       [`p:A prob_space`;
                       `tau:A->num`;
                       `M:num`;
                       `x:A`] INDICATOR_SUM_STOPPING_TIME), hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp6, sufficient16;
                qed by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp6, sufficient15;
              qed by MATCH_MP_TAC SIMPLE_EXPECTATION_EXT, sufficient14;
              simple_expectation p
              (\x.
                   sum (0..M)
                   (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
              sum (0..M)
              (\i.
                   simple_expectation p
                   (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [second6]
              proof
                forall i.
                    i <= M
                    ==> simple_rv p
                        (\x. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) [first7]
                proof
                  let i be num;
                  assume i <= M [hyp7];
                  exists g.
                      simple_rv p g /\
                      (forall x.
                           x IN prob_carrier p
                           ==> (\x.
                                    indicator_fn {y | y IN prob_carrier p /\ i <= tau y}
                                    x)
                               x =
                               g x) [sufficient19]
                  proof
                    take indicator_fn {y | y IN prob_carrier p /\ i <= tau y};
                    thus simple_rv p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})
                    proof
                      {y | y IN prob_carrier p /\ i <= tau y} IN prob_events p [sufficient20] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, fact, fact2, fact3, fact4, hyp7;
                    qed by MATCH_MP_TAC SIMPLE_RV_INDICATOR, sufficient20;
                    thus forall x.
                        x IN prob_carrier p
                        ==> (\x. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) x =
                            indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x
                    proof
                      let x be A;
                      assume x IN prob_carrier p [hyp8];
                    qed by REWRITE_TAC [];
                  end;
                qed by MATCH_MP_TAC SIMPLE_RV_EQ_ON_CARRIER, sufficient19;
                simple_expectation p
                (\x.
                     sum (0..M)
                     (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
                sum (0..M)
                (\i.
                     simple_expectation p
                     (\x. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
                ==> simple_expectation p
                    (\x.
                         sum (0..M)
                         (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
                    sum (0..M)
                    (\i.
                         simple_expectation p
                         (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [second7] by REWRITE_TAC [ETA_AX];
                ((forall i.
                      i <= M
                      ==> simple_rv p
                          (\x. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))
                 ==> simple_expectation p
                     (\x.
                          sum (0..M)
                          (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
                     sum (0..M)
                     (\i.
                          simple_expectation p
                          (\x. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)))
                ==> simple_expectation p
                    (\x.
                         sum (0..M)
                         (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
                    sum (0..M)
                    (\i.
                         simple_expectation p
                         (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [sufficient18] by ANTS_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, first7, second7;
                ((forall i.
                      i <= M
                      ==> simple_rv p
                          ((\i x.
                                indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)
                          i))
                 ==> simple_expectation p
                     (\x.
                          sum (0..M)
                          (\i.
                               (\i x.
                                    indicator_fn
                                    {y | y IN prob_carrier p /\ i <= tau y}
                                    x)
                               i
                               x)) =
                     sum (0..M)
                     (\i.
                          simple_expectation p
                          ((\i x.
                                indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)
                          i)))
                ==> simple_expectation p
                    (\x.
                         sum (0..M)
                         (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x)) =
                    sum (0..M)
                    (\i.
                         simple_expectation p
                         (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [sufficient17] by REWRITE_TAC [], sufficient18;
              qed by MP_TAC
                (ISPECL
                   [`p:A prob_space`;
                   `\i (x:A). indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y} x`;
                   `M:num`] SIMPLE_EXPECTATION_SUM_NUMSEG), hyp, hyp2, hyp3, fact, fact2, fact3, fact4, sufficient17;
              simple_expectation p (\x. &(SUC (tau x))) =
              sum (0..M)
              (\i.
                   simple_expectation p
                   (indicator_fn {y | y IN prob_carrier p /\ i <= tau y})) [sufficient13] by SUBGOAL_THEN
                `simple_expectation (p:A prob_space) (\x. &(SUC((tau:A->num) x))) =
                  simple_expectation p (\x. sum(0..M) (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))`
                SUBST1_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, first6, second6;
            qed by CONV_TAC SYM_CONV, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, sufficient13;
            sum (0..M) (\i. prob p {y | y IN prob_carrier p /\ i <= tau y}) =
            simple_expectation p (\x. &(SUC (tau x))) [sufficient8] by SUBGOAL_THEN
              `sum(0..M) (\i. prob (p:A prob_space) {y | y IN prob_carrier p /\ i <= (tau:A->num) y}) =
                sum(0..M) (\i. simple_expectation p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}))`
              SUBST1_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, first5, second5;
            mu * sum (0..M) (\i. prob p {y | y IN prob_carrier p /\ i <= tau y}) =
            mu * simple_expectation p (\x. &(SUC (tau x))) [sufficient7] by AP_TERM_TAC, sufficient8;
          qed by REWRITE_TAC [SUM_LMUL], sufficient7;
        qed by SUBGOAL_THEN
          `sum(0..M) (\i. simple_expectation (p:A prob_space) (\x. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)) =
            sum(0..M) (\i. mu * prob p {y | y IN prob_carrier p /\ i <= tau y})`
          SUBST1_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, fact4, first4, second4;
      qed by SUBGOAL_THEN
        `simple_expectation (p:A prob_space) (\x. sum(0..M) (\i. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)) =
          sum(0..M) (\i. simple_expectation p (\x. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))`
        SUBST1_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, first3, second3;
    qed by SUBGOAL_THEN
      `simple_expectation (p:A prob_space) (\x. sum(0..tau x) (\i. (X:num->A->real) i x)) =
        simple_expectation p (\x. sum(0..M) (\i. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x))`
      SUBST1_TAC, hyp, hyp2, hyp3, fact, fact2, fact3, first2, second2;
  end;
qed by SUBGOAL_THEN
  `stopping_time (p:A prob_space) FF (tau:A->num) /\ (!x. x IN prob_carrier p ==> tau x <= M)`
  STRIP_ASSUME_TAC, hyp, first, second;
|miz}));;

(* ========================================================================= *)
(* BACKWARD (REVERSED) SIMPLE_MARTINGALES                                           *)
(* A backward simple_martingale uses a decreasing filtration FF_n >= FF_{n+1}       *)
(* with E[X_n | FF_{n+1}] = X_{n+1}.                                        *)
(* ========================================================================= *)

let decreasing_filtration = new_definition
  `decreasing_filtration (p:A prob_space) (FF:num->(A->bool)->bool) <=>
   (!n. sub_sigma_algebra p (FF n)) /\
   (!m n. m <= n ==> FF n SUBSET FF m)`;;

let simple_backward_martingale = new_definition
  `simple_backward_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   decreasing_filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF (SUC n) ==>
     simple_expectation p (\x. X n x * indicator_fn a x) =
     simple_expectation p (\x. X (SUC n) x * indicator_fn a x))`;;

(* ========================================================================= *)
(* GENERAL (INTEGRABLE) MARTINGALE DEFINITIONS                                *)
(* These use integrable + expectation instead of simple_rv + simple_expectation *)
(* Every simple_martingale is a martingale (bridge lemmas below).              *)
(* ========================================================================= *)

let martingale = new_definition
  `martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X (SUC n) x * indicator_fn a x) =
         expectation p (\x. X n x * indicator_fn a x))`;;

let submartingale = new_definition
  `submartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X n x * indicator_fn a x) <=
         expectation p (\x. X (SUC n) x * indicator_fn a x))`;;

let supermartingale = new_definition
  `supermartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
         expectation p (\x. X n x * indicator_fn a x))`;;

let backward_martingale = new_definition
  `backward_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   decreasing_filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF (SUC n) ==>
     expectation p (\x. X n x * indicator_fn a x) =
     expectation p (\x. X (SUC n) x * indicator_fn a x))`;;

(* --- Infrastructure lemma --- *)

let EXPECTATION_CARRIER_INDICATOR = Miz3_inline.prove
 (`!p:A prob_space f. integrable p f
   ==> expectation p (\x. f x * indicator_fn (prob_carrier p) x) =
       expectation p f`,
  ("@binding:Probability/martingales.ml:2067:4:EXPECTATION_CARRIER_INDICATOR:0", {miz|!(p:(A)prob_space) f. (integrable p f
==> expectation p (\x. f x * indicator_fn (prob_carrier p) x) =
    expectation p f)
proof
  let p be (A)prob_space;
  let f be A->real;
  assume integrable p f [hyp];
  nn_expectation p (\x. max (f x * indicator_fn (prob_carrier p) x) (&0)) =
  nn_expectation p (\x. max (f x) (&0)) [first]
  proof
    forall x.
        x IN prob_carrier p
        ==> (\x. max (f x * indicator_fn (prob_carrier p) x) (&0)) x =
            (\x. max (f x) (&0)) x [sufficient2]
    proof
      let x be A;
      assume x IN prob_carrier p [hyp2];
    qed by (REWRITE_TAC [indicator_fn; IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_MUL_RID]), hyp, hyp2;
  qed by MATCH_MP_TAC NN_EXPECTATION_EXT, sufficient2;
  nn_expectation p (\x. max (f x) (&0)) -
  nn_expectation p
  (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) =
  nn_expectation p (\x. max (f x) (&0)) -
  nn_expectation p (\x. max (--f x) (&0)) [second]
  proof
    nn_expectation p
    (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) =
    nn_expectation p (\x. max (--f x) (&0)) [first2]
    proof
      forall x.
          x IN prob_carrier p
          ==> (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) x =
              (\x. max (--f x) (&0)) x [sufficient3]
      proof
        let x be A;
        assume x IN prob_carrier p [hyp3];
      qed by (REWRITE_TAC [indicator_fn; IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_MUL_RID]), hyp, hyp3;
    qed by MATCH_MP_TAC NN_EXPECTATION_EXT, sufficient3;
    nn_expectation p (\x. max (f x) (&0)) -
    nn_expectation p (\x. max (--f x) (&0)) =
    nn_expectation p (\x. max (f x) (&0)) -
    nn_expectation p (\x. max (--f x) (&0)) [second2] by REWRITE_TAC [];
  qed by SUBGOAL_THEN
    `nn_expectation (p:A prob_space)
      (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) =
      nn_expectation p (\x. max (--f x) (&0))`
    SUBST1_TAC, hyp, first2, second2;
  nn_expectation p (\x. max (f x * indicator_fn (prob_carrier p) x) (&0)) -
  nn_expectation p
  (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) =
  nn_expectation p (\x. max (f x) (&0)) -
  nn_expectation p (\x. max (--f x) (&0)) [sufficient] by SUBGOAL_THEN
    `nn_expectation (p:A prob_space)
      (\x. max (f x * indicator_fn (prob_carrier p) x) (&0)) =
      nn_expectation p (\x. max (f x) (&0))`
    SUBST1_TAC, hyp, first, second;
qed by REWRITE_TAC [expectation], sufficient;
|miz}));;

(* --- Bridge lemmas: simple => general --- *)

let SIMPLE_IMP_MARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X. simple_martingale p FF X ==> martingale p FF X`,
  ("@binding:Probability/martingales.ml:2087:4:SIMPLE_IMP_MARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_martingale p FF X ==> martingale p FF X)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  filtration p FF /\
  (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
  (forall n. simple_rv p (X n)) /\
  (forall n a.
       a IN FF n
       ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
           simple_expectation p (\x. X n x * indicator_fn a x))
  ==> filtration p FF /\
      adapted p FF X /\
      (forall n. integrable p (X n)) /\
      (forall n a.
           a IN FF n
           ==> expectation p (\x. X (SUC n) x * indicator_fn a x) =
               expectation p (\x. X n x * indicator_fn a x)) [sufficient]
  proof
    assume filtration p FF /\
    (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
             simple_expectation p (\x. X n x * indicator_fn a x)) [hyp];
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF n
         ==> expectation p (\x. X (SUC n) x * indicator_fn a x) =
             expectation p (\x. X n x * indicator_fn a x)) [sufficient2]
    proof
      thus forall n. integrable p (X n)
      proof
        let n be num;
        simple_rv p (X n) [sufficient8] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC INTEGRABLE_SIMPLE, sufficient8;
      thus forall n a.
          a IN FF n
          ==> expectation p (\x. X (SUC n) x * indicator_fn a x) =
              expectation p (\x. X n x * indicator_fn a x)
      proof
        let n be num;
        let a be A->bool;
        assume a IN FF n [hyp2];
        a IN prob_events p [fact]
        proof
          exists G. sub_sigma_algebra p G /\ a IN G [sufficient5]
          proof
            take FF n;
            filtration p FF ==> sub_sigma_algebra p (FF n) [sufficient7] by (REWRITE_TAC [filtration] THEN MESON_TAC []), hyp, hyp2;
            sub_sigma_algebra p (FF n) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS, sufficient5;
        simple_rv p (\x. X (SUC n) x * indicator_fn a x) /\
        simple_rv p (\x. X n x * indicator_fn a x) [first]
        proof
          thus simple_rv p (\x. X (SUC n) x * indicator_fn a x)
          proof
            simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. indicator_fn a x) [sufficient4] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient4;
          thus simple_rv p (\x. X n x * indicator_fn a x)
          proof
            simple_rv p (\x. X n x) /\ simple_rv p (\x. indicator_fn a x) [sufficient3] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient3;
        end;
        now [second]
          assume simple_rv p (\x. X (SUC n) x * indicator_fn a x) [hyp3];
          assume simple_rv p (\x. X n x * indicator_fn a x) [hyp4];
          thus expectation p (\x. X (SUC n) x * indicator_fn a x) =
          expectation p (\x. X n x * indicator_fn a x) by ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE], hyp, hyp2, fact, hyp3, hyp4;
        end;
      qed by SUBGOAL_THEN
        `simple_rv (p:A prob_space)
          (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
          simple_rv p (\x. X n x * indicator_fn a x)`
        STRIP_ASSUME_TAC, hyp, hyp2, fact, first, second;
    end;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [simple_martingale; martingale; simple_adapted], sufficient;
|miz}));;

let SIMPLE_IMP_SUBMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X. simple_submartingale p FF X ==> submartingale p FF X`,
  ("@binding:Probability/martingales.ml:2107:4:SIMPLE_IMP_SUBMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_submartingale p FF X ==> submartingale p FF X)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  filtration p FF /\
  (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
  (forall n. simple_rv p (X n)) /\
  (forall n a.
       a IN FF n
       ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
           simple_expectation p (\x. X (SUC n) x * indicator_fn a x))
  ==> filtration p FF /\
      adapted p FF X /\
      (forall n. integrable p (X n)) /\
      (forall n a.
           a IN FF n
           ==> expectation p (\x. X n x * indicator_fn a x) <=
               expectation p (\x. X (SUC n) x * indicator_fn a x)) [sufficient]
  proof
    assume filtration p FF /\
    (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
             simple_expectation p (\x. X (SUC n) x * indicator_fn a x)) [hyp];
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF n
         ==> expectation p (\x. X n x * indicator_fn a x) <=
             expectation p (\x. X (SUC n) x * indicator_fn a x)) [sufficient2]
    proof
      thus forall n. integrable p (X n)
      proof
        let n be num;
        simple_rv p (X n) [sufficient8] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC INTEGRABLE_SIMPLE, sufficient8;
      thus forall n a.
          a IN FF n
          ==> expectation p (\x. X n x * indicator_fn a x) <=
              expectation p (\x. X (SUC n) x * indicator_fn a x)
      proof
        let n be num;
        let a be A->bool;
        assume a IN FF n [hyp2];
        a IN prob_events p [fact]
        proof
          exists G. sub_sigma_algebra p G /\ a IN G [sufficient5]
          proof
            take FF n;
            filtration p FF ==> sub_sigma_algebra p (FF n) [sufficient7] by (REWRITE_TAC [filtration] THEN MESON_TAC []), hyp, hyp2;
            sub_sigma_algebra p (FF n) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS, sufficient5;
        simple_rv p (\x. X (SUC n) x * indicator_fn a x) /\
        simple_rv p (\x. X n x * indicator_fn a x) [first]
        proof
          thus simple_rv p (\x. X (SUC n) x * indicator_fn a x)
          proof
            simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. indicator_fn a x) [sufficient4] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient4;
          thus simple_rv p (\x. X n x * indicator_fn a x)
          proof
            simple_rv p (\x. X n x) /\ simple_rv p (\x. indicator_fn a x) [sufficient3] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient3;
        end;
        now [second]
          assume simple_rv p (\x. X (SUC n) x * indicator_fn a x) [hyp3];
          assume simple_rv p (\x. X n x * indicator_fn a x) [hyp4];
          thus expectation p (\x. X n x * indicator_fn a x) <=
          expectation p (\x. X (SUC n) x * indicator_fn a x) by ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE], hyp, hyp2, fact, hyp3, hyp4;
        end;
      qed by SUBGOAL_THEN
        `simple_rv (p:A prob_space)
          (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
          simple_rv p (\x. X n x * indicator_fn a x)`
        STRIP_ASSUME_TAC, hyp, hyp2, fact, first, second;
    end;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [simple_submartingale; submartingale; simple_adapted], sufficient;
|miz}));;

let SIMPLE_IMP_SUPERMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X. simple_supermartingale p FF X ==> supermartingale p FF X`,
  ("@binding:Probability/martingales.ml:2127:4:SIMPLE_IMP_SUPERMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_supermartingale p FF X ==> supermartingale p FF X)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  filtration p FF /\
  (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
  (forall n. simple_rv p (X n)) /\
  (forall n a.
       a IN FF n
       ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) <=
           simple_expectation p (\x. X n x * indicator_fn a x))
  ==> filtration p FF /\
      adapted p FF X /\
      (forall n. integrable p (X n)) /\
      (forall n a.
           a IN FF n
           ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
               expectation p (\x. X n x * indicator_fn a x)) [sufficient]
  proof
    assume filtration p FF /\
    (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) <=
             simple_expectation p (\x. X n x * indicator_fn a x)) [hyp];
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF n
         ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
             expectation p (\x. X n x * indicator_fn a x)) [sufficient2]
    proof
      thus forall n. integrable p (X n)
      proof
        let n be num;
        simple_rv p (X n) [sufficient8] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC INTEGRABLE_SIMPLE, sufficient8;
      thus forall n a.
          a IN FF n
          ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
              expectation p (\x. X n x * indicator_fn a x)
      proof
        let n be num;
        let a be A->bool;
        assume a IN FF n [hyp2];
        a IN prob_events p [fact]
        proof
          exists G. sub_sigma_algebra p G /\ a IN G [sufficient5]
          proof
            take FF n;
            filtration p FF ==> sub_sigma_algebra p (FF n) [sufficient7] by (REWRITE_TAC [filtration] THEN MESON_TAC []), hyp, hyp2;
            sub_sigma_algebra p (FF n) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS, sufficient5;
        simple_rv p (\x. X (SUC n) x * indicator_fn a x) /\
        simple_rv p (\x. X n x * indicator_fn a x) [first]
        proof
          thus simple_rv p (\x. X (SUC n) x * indicator_fn a x)
          proof
            simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. indicator_fn a x) [sufficient4] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient4;
          thus simple_rv p (\x. X n x * indicator_fn a x)
          proof
            simple_rv p (\x. X n x) /\ simple_rv p (\x. indicator_fn a x) [sufficient3] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient3;
        end;
        now [second]
          assume simple_rv p (\x. X (SUC n) x * indicator_fn a x) [hyp3];
          assume simple_rv p (\x. X n x * indicator_fn a x) [hyp4];
          thus expectation p (\x. X (SUC n) x * indicator_fn a x) <=
          expectation p (\x. X n x * indicator_fn a x) by ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE], hyp, hyp2, fact, hyp3, hyp4;
        end;
      qed by SUBGOAL_THEN
        `simple_rv (p:A prob_space)
          (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
          simple_rv p (\x. X n x * indicator_fn a x)`
        STRIP_ASSUME_TAC, hyp, hyp2, fact, first, second;
    end;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [simple_supermartingale; supermartingale; simple_adapted], sufficient;
|miz}));;

let SIMPLE_IMP_BACKWARD_MARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X.
     simple_backward_martingale p FF X ==> backward_martingale p FF X`,
  ("@binding:Probability/martingales.ml:2147:4:SIMPLE_IMP_BACKWARD_MARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (simple_backward_martingale p FF X ==> backward_martingale p FF X)
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  decreasing_filtration p FF /\
  (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
  (forall n. simple_rv p (X n)) /\
  (forall n a.
       a IN FF (SUC n)
       ==> simple_expectation p (\x. X n x * indicator_fn a x) =
           simple_expectation p (\x. X (SUC n) x * indicator_fn a x))
  ==> decreasing_filtration p FF /\
      adapted p FF X /\
      (forall n. integrable p (X n)) /\
      (forall n a.
           a IN FF (SUC n)
           ==> expectation p (\x. X n x * indicator_fn a x) =
               expectation p (\x. X (SUC n) x * indicator_fn a x)) [sufficient]
  proof
    assume decreasing_filtration p FF /\
    (adapted p FF X /\ (forall n. FINITE {X n x | x IN prob_carrier p})) /\
    (forall n. simple_rv p (X n)) /\
    (forall n a.
         a IN FF (SUC n)
         ==> simple_expectation p (\x. X n x * indicator_fn a x) =
             simple_expectation p (\x. X (SUC n) x * indicator_fn a x)) [hyp];
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF (SUC n)
         ==> expectation p (\x. X n x * indicator_fn a x) =
             expectation p (\x. X (SUC n) x * indicator_fn a x)) [sufficient2]
    proof
      thus forall n. integrable p (X n)
      proof
        let n be num;
        simple_rv p (X n) [sufficient8] by ASM_REWRITE_TAC [], hyp;
      qed by MATCH_MP_TAC INTEGRABLE_SIMPLE, sufficient8;
      thus forall n a.
          a IN FF (SUC n)
          ==> expectation p (\x. X n x * indicator_fn a x) =
              expectation p (\x. X (SUC n) x * indicator_fn a x)
      proof
        let n be num;
        let a be A->bool;
        assume a IN FF (SUC n) [hyp2];
        a IN prob_events p [fact]
        proof
          exists G. sub_sigma_algebra p G /\ a IN G [sufficient5]
          proof
            take FF (SUC n);
            decreasing_filtration p FF ==> sub_sigma_algebra p (FF (SUC n)) [sufficient7] by (REWRITE_TAC [decreasing_filtration] THEN MESON_TAC []), hyp, hyp2;
            sub_sigma_algebra p (FF (SUC n)) [sufficient6] by MATCH_MP_TAC, sufficient7, hyp;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS, sufficient5;
        simple_rv p (\x. X (SUC n) x * indicator_fn a x) /\
        simple_rv p (\x. X n x * indicator_fn a x) [first]
        proof
          thus simple_rv p (\x. X (SUC n) x * indicator_fn a x)
          proof
            simple_rv p (\x. X (SUC n) x) /\ simple_rv p (\x. indicator_fn a x) [sufficient4] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient4;
          thus simple_rv p (\x. X n x * indicator_fn a x)
          proof
            simple_rv p (\x. X n x) /\ simple_rv p (\x. indicator_fn a x) [sufficient3] by (REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]), hyp, hyp2, fact;
          qed by MATCH_MP_TAC SIMPLE_RV_MUL, sufficient3;
        end;
        now [second]
          assume simple_rv p (\x. X (SUC n) x * indicator_fn a x) [hyp3];
          assume simple_rv p (\x. X n x * indicator_fn a x) [hyp4];
          thus expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X (SUC n) x * indicator_fn a x) by ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE], hyp, hyp2, fact, hyp3, hyp4;
        end;
      qed by SUBGOAL_THEN
        `simple_rv (p:A prob_space)
          (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
          simple_rv p (\x. X n x * indicator_fn a x)`
        STRIP_ASSUME_TAC, hyp, hyp2, fact, first, second;
    end;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [simple_backward_martingale; backward_martingale; simple_adapted], sufficient;
|miz}));;

(* --- Structural relationships --- *)

let MARTINGALE_IMP_SUBMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X.
     martingale p FF X ==> submartingale p FF X`,
  ("@binding:Probability/martingales.ml:2170:4:MARTINGALE_IMP_SUBMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (martingale p FF X ==> submartingale p FF X) by (REWRITE_TAC [martingale; submartingale] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

let MARTINGALE_IMP_SUPERMARTINGALE = Miz3_inline.prove
 (`!p:A prob_space FF X.
     martingale p FF X ==> supermartingale p FF X`,
  ("@binding:Probability/martingales.ml:2176:4:MARTINGALE_IMP_SUPERMARTINGALE:0", {miz|!(p:(A)prob_space) FF X. (martingale p FF X ==> supermartingale p FF X) by (REWRITE_TAC [martingale; supermartingale] THEN MESON_TAC [REAL_LE_REFL]);
|miz}));;

let MARTINGALE_SUB_SUPER = Miz3_inline.prove
 (`!p:A prob_space FF X.
     martingale p FF X <=>
     submartingale p FF X /\ supermartingale p FF X`,
  ("@binding:Probability/martingales.ml:2182:4:MARTINGALE_SUB_SUPER:0", {miz|!(p:(A)prob_space) FF X. (martingale p FF X <=> submartingale p FF X /\ supermartingale p FF X) by (REWRITE_TAC [martingale; submartingale; supermartingale] THEN MESON_TAC [REAL_LE_ANTISYM; REAL_LE_REFL]);
|miz}));;

(* --- Expectation monotonicity/constancy --- *)

let SUBMARTINGALE_EXPECTATION_MONO = Miz3_inline.prove
 (`!p:A prob_space FF X. submartingale p FF X
     ==> !n. expectation p (X n) <= expectation p (X (SUC n))`,
  ("@binding:Probability/martingales.ml:2191:4:SUBMARTINGALE_EXPECTATION_MONO:0", {miz|!(p:(A)prob_space) FF X. (submartingale p FF X
==> (forall n. expectation p (X n) <= expectation p (X (SUC n))))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  filtration p FF /\
  adapted p FF X /\
  (forall n. integrable p (X n)) /\
  (forall n a.
       a IN FF n
       ==> expectation p (\x. X n x * indicator_fn a x) <=
           expectation p (\x. X (SUC n) x * indicator_fn a x))
  ==> (forall n. expectation p (X n) <= expectation p (X (SUC n))) [sufficient]
  proof
    assume filtration p FF /\
    adapted p FF X /\
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF n
         ==> expectation p (\x. X n x * indicator_fn a x) <=
             expectation p (\x. X (SUC n) x * indicator_fn a x)) [hyp];
    filtration p FF [part] by MESON_TAC, hyp;
    adapted p FF X [part2] by MESON_TAC, hyp;
    forall n. integrable p (X n) [part3] by MESON_TAC, hyp;
    forall n a.
        a IN FF n
        ==> expectation p (\x. X n x * indicator_fn a x) <=
            expectation p (\x. X (SUC n) x * indicator_fn a x) [part4] by MESON_TAC, hyp;
    let n be num;
    prob_carrier p IN FF n [fact]
    proof
      filtration p FF ==> prob_carrier p IN FF n [sufficient6] by (REWRITE_TAC [filtration; sub_sigma_algebra; sigma_algebra] THEN MESON_TAC []), part2, part3, part4;
    qed by MATCH_MP_TAC, sufficient6, part;
    prob_carrier p IN FF n
    ==> expectation p (\x. X n x * indicator_fn (prob_carrier p) x) <=
        expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) [fact2] by SPECL [`n:num`; `prob_carrier (p:A prob_space)`], part4;
    expectation p (\x. X n x * indicator_fn (prob_carrier p) x) =
    expectation p (X n) [first]
    proof
      integrable p (X n) [sufficient4] by ASM_REWRITE_TAC [], part3;
    qed by MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR, sufficient4;
    expectation p (X n) <=
    expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x)
    ==> expectation p (X n) <= expectation p (X (SUC n)) [second]
    proof
      expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) =
      expectation p (X (SUC n)) [first2]
      proof
        integrable p (X (SUC n)) [sufficient5] by ASM_REWRITE_TAC [], part3;
      qed by MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR, sufficient5;
      expectation p (X n) <= expectation p (X (SUC n))
      ==> expectation p (X n) <= expectation p (X (SUC n)) [second2] by REAL_ARITH_TAC, part, part2, part3, fact;
    qed by SUBGOAL_THEN
      `expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x * indicator_fn (prob_carrier p) x) =
        expectation p (X (SUC n))`
      SUBST1_TAC, part, part2, part3, fact, first2, second2;
    expectation p (\x. X n x * indicator_fn (prob_carrier p) x) <=
    expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x)
    ==> expectation p (X n) <= expectation p (X (SUC n)) [sufficient3] by SUBGOAL_THEN
      `expectation (p:A prob_space)
        (\x. (X:num->A->real) n x * indicator_fn (prob_carrier p) x) =
        expectation p (X n)`
      SUBST1_TAC, part, part2, part3, fact, first, second;
    (prob_carrier p IN FF n
     ==> expectation p (\x. X n x * indicator_fn (prob_carrier p) x) <=
         expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x))
    ==> expectation p (X n) <= expectation p (X (SUC n)) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, fact, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact2;
qed by REWRITE_TAC [submartingale], sufficient;
|miz}));;

let SUBMARTINGALE_EXPECTATION_INCREASING = Miz3_inline.prove
 (`!p:A prob_space FF X. submartingale p FF X
     ==> !m n. m <= n ==> expectation p (X m) <= expectation p (X n)`,
  ("@binding:Probability/martingales.ml:2213:4:SUBMARTINGALE_EXPECTATION_INCREASING:0", {miz|!(p :(A)prob_space) FF X.
    submartingale (p :(A)prob_space) FF X
    ==> (!m n.
             m <= n
             ==> real_le (expectation (p :(A)prob_space) (X m))
                 (expectation (p :(A)prob_space) (X n))) [1]
proof
  !FF m n (p :(A)prob_space) X.
      m <= n
      ==> submartingale (p :(A)prob_space) FF X
      ==> real_le (expectation (p :(A)prob_space) (X m))
          (expectation (p :(A)prob_space) (X n)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let m n be num;
    let p be (A)prob_space;
    let X be num->A->real;
    assume m <= n [3];
    assume submartingale p FF X [4];
    (!n. real_le (expectation p (X n)) (expectation p (X (SUC n))))
    ==> real_le (expectation p (X m)) (expectation p (X n)) [5]
    proof
      assume !n.
                 real_le (expectation p (X n))
                 (expectation p (X (SUC n))) [6];
      n = m + n - m [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),4,3,6;
      ?k. n = m + k [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n - m:num")),4,3,6,7;
      !k.
          (!n.
               real_le (expectation p (X n))
               (expectation p (X (SUC n))))
          ==> m <= m + k
          ==> real_le (expectation p (X m)) (expectation p (X (m + k))) [9]
      proof
        let k be num;
        assume !n.
                   real_le (expectation p (X n))
                   (expectation p (X (SUC n))) [10];
        assume m <= m + k [11];
        real_le (expectation p (X m)) (expectation p (X (m + 0))) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),4,10;
        !k.
            real_le (expectation p (X m)) (expectation p (X (m + k)))
            ==> real_le (expectation p (X m))
                (expectation p (X (m + SUC k))) [13]
        proof
          let k be num;
          assume real_le (expectation p (X m))
                 (expectation p (X (m + k))) [14];
          real_le (expectation p (X m)) (expectation p (X (m + k))) /\
          real_le (expectation p (X (m + k)))
          (expectation p (X (SUC (m + k)))) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,10,14;
          ?y.
              real_le (expectation p (X m)) y /\
              real_le y (expectation p (X (SUC (m + k)))) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "expectation (p:A prob_space) ((X:num->A->real) (m + k))")),4,10,14,15;
          real_le (expectation p (X m))
          (expectation p (X (SUC (m + k)))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,10,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,10,14,17;
        !k. real_le (expectation p (X m)) (expectation p (X (m + k))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,10,12,13;
        real_le (expectation p (X m)) (expectation p (X (m + k))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),4,10,18;
        m <= m + k
        ==> real_le (expectation p (X m)) (expectation p (X (m + k))) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,10,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= m + k")),4,11,10,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC)),4,3,6,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SUBMARTINGALE_EXPECTATION_MONO))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUPERMARTINGALE_EXPECTATION_MONO = Miz3_inline.prove
 (`!p:A prob_space FF X. supermartingale p FF X
     ==> !n. expectation p (X (SUC n)) <= expectation p (X n)`,
  ("@binding:Probability/martingales.ml:2229:4:SUPERMARTINGALE_EXPECTATION_MONO:0", {miz|!(p:(A)prob_space) FF X. (supermartingale p FF X
==> (forall n. expectation p (X (SUC n)) <= expectation p (X n)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  filtration p FF /\
  adapted p FF X /\
  (forall n. integrable p (X n)) /\
  (forall n a.
       a IN FF n
       ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
           expectation p (\x. X n x * indicator_fn a x))
  ==> (forall n. expectation p (X (SUC n)) <= expectation p (X n)) [sufficient]
  proof
    assume filtration p FF /\
    adapted p FF X /\
    (forall n. integrable p (X n)) /\
    (forall n a.
         a IN FF n
         ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
             expectation p (\x. X n x * indicator_fn a x)) [hyp];
    filtration p FF [part] by MESON_TAC, hyp;
    adapted p FF X [part2] by MESON_TAC, hyp;
    forall n. integrable p (X n) [part3] by MESON_TAC, hyp;
    forall n a.
        a IN FF n
        ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
            expectation p (\x. X n x * indicator_fn a x) [part4] by MESON_TAC, hyp;
    let n be num;
    prob_carrier p IN FF n [fact]
    proof
      filtration p FF ==> prob_carrier p IN FF n [sufficient6] by (REWRITE_TAC [filtration; sub_sigma_algebra; sigma_algebra] THEN MESON_TAC []), part2, part3, part4;
    qed by MATCH_MP_TAC, sufficient6, part;
    prob_carrier p IN FF n
    ==> expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) <=
        expectation p (\x. X n x * indicator_fn (prob_carrier p) x) [fact2] by SPECL [`n:num`; `prob_carrier (p:A prob_space)`], part4;
    expectation p (\x. X n x * indicator_fn (prob_carrier p) x) =
    expectation p (X n) [first]
    proof
      integrable p (X n) [sufficient4] by ASM_REWRITE_TAC [], part3;
    qed by MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR, sufficient4;
    expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) <=
    expectation p (X n)
    ==> expectation p (X (SUC n)) <= expectation p (X n) [second]
    proof
      expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) =
      expectation p (X (SUC n)) [first2]
      proof
        integrable p (X (SUC n)) [sufficient5] by ASM_REWRITE_TAC [], part3;
      qed by MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR, sufficient5;
      expectation p (X (SUC n)) <= expectation p (X n)
      ==> expectation p (X (SUC n)) <= expectation p (X n) [second2] by REAL_ARITH_TAC, part, part2, part3, fact;
    qed by SUBGOAL_THEN
      `expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x * indicator_fn (prob_carrier p) x) =
        expectation p (X (SUC n))`
      SUBST1_TAC, part, part2, part3, fact, first2, second2;
    expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) <=
    expectation p (\x. X n x * indicator_fn (prob_carrier p) x)
    ==> expectation p (X (SUC n)) <= expectation p (X n) [sufficient3] by SUBGOAL_THEN
      `expectation (p:A prob_space)
        (\x. (X:num->A->real) n x * indicator_fn (prob_carrier p) x) =
        expectation p (X n)`
      SUBST1_TAC, part, part2, part3, fact, first, second;
    (prob_carrier p IN FF n
     ==> expectation p (\x. X (SUC n) x * indicator_fn (prob_carrier p) x) <=
         expectation p (\x. X n x * indicator_fn (prob_carrier p) x))
    ==> expectation p (X (SUC n)) <= expectation p (X n) [sufficient2] by ASM_REWRITE_TAC [], part, part2, part3, fact, sufficient3;
  qed by MATCH_MP_TAC, sufficient2, fact2;
qed by REWRITE_TAC [supermartingale], sufficient;
|miz}));;

let SUPERMARTINGALE_EXPECTATION_DECREASING = Miz3_inline.prove
 (`!p:A prob_space FF X. supermartingale p FF X
     ==> !m n. m <= n ==> expectation p (X n) <= expectation p (X m)`,
  ("@binding:Probability/martingales.ml:2251:4:SUPERMARTINGALE_EXPECTATION_DECREASING:0", {miz|!(p :(A)prob_space) FF X.
    supermartingale (p :(A)prob_space) FF X
    ==> (!m n.
             m <= n
             ==> real_le (expectation (p :(A)prob_space) (X n))
                 (expectation (p :(A)prob_space) (X m))) [1]
proof
  !FF n m (p :(A)prob_space) X.
      m <= n
      ==> supermartingale (p :(A)prob_space) FF X
      ==> real_le (expectation (p :(A)prob_space) (X n))
          (expectation (p :(A)prob_space) (X m)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let n m be num;
    let p be (A)prob_space;
    let X be num->A->real;
    assume m <= n [3];
    assume supermartingale p FF X [4];
    (!n. real_le (expectation p (X (SUC n))) (expectation p (X n)))
    ==> real_le (expectation p (X n)) (expectation p (X m)) [5]
    proof
      assume !n.
                 real_le (expectation p (X (SUC n)))
                 (expectation p (X n)) [6];
      n = m + n - m [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),4,3,6;
      ?k. n = m + k [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n - m:num")),4,3,6,7;
      !k.
          (!n.
               real_le (expectation p (X (SUC n)))
               (expectation p (X n)))
          ==> m <= m + k
          ==> real_le (expectation p (X (m + k))) (expectation p (X m)) [9]
      proof
        let k be num;
        assume !n.
                   real_le (expectation p (X (SUC n)))
                   (expectation p (X n)) [10];
        assume m <= m + k [11];
        real_le (expectation p (X (m + 0))) (expectation p (X m)) [12]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),4,10;
        !k.
            real_le (expectation p (X (m + k))) (expectation p (X m))
            ==> real_le (expectation p (X (m + SUC k)))
                (expectation p (X m)) [13]
        proof
          let k be num;
          assume real_le (expectation p (X (m + k)))
                 (expectation p (X m)) [14];
          real_le (expectation p (X (SUC (m + k))))
          (expectation p (X (m + k))) /\
          real_le (expectation p (X (m + k))) (expectation p (X m)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,10,14;
          ?y.
              real_le (expectation p (X (SUC (m + k)))) y /\
              real_le y (expectation p (X m)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "expectation (p:A prob_space) ((X:num->A->real) (m + k))")),4,10,14,15;
          real_le (expectation p (X (SUC (m + k))))
          (expectation p (X m)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,10,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),4,10,14,17;
        !k. real_le (expectation p (X (m + k))) (expectation p (X m)) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,10,12,13;
        real_le (expectation p (X (m + k))) (expectation p (X m)) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),4,10,18;
        m <= m + k
        ==> real_le (expectation p (X (m + k))) (expectation p (X m)) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,10,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= m + k")),4,11,10,20;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC)),4,3,6,8,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP SUPERMARTINGALE_EXPECTATION_MONO))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MARTINGALE_EXPECTATION_CONST = Miz3_inline.prove
 (`!p:A prob_space FF X. martingale p FF X
     ==> !m n. expectation p (X m) = expectation p (X n)`,
  ("@binding:Probability/martingales.ml:2267:4:MARTINGALE_EXPECTATION_CONST:0", {miz|!(p:(A)prob_space) FF X. (martingale p FF X
==> (forall m n. expectation p (X m) = expectation p (X n)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  assume martingale p FF X [hyp];
  let m n be num;
  submartingale p FF X [fact] by MATCH_MP MARTINGALE_IMP_SUBMARTINGALE, hyp;
  supermartingale p FF X [fact2] by MATCH_MP MARTINGALE_IMP_SUPERMARTINGALE, hyp;
  (forall m n. m <= n ==> expectation p (X n) <= expectation p (X m))
  ==> (forall m n. m <= n ==> expectation p (X m) <= expectation p (X n))
  ==> expectation p (X m) = expectation p (X n) [sufficient4]
  proof
    assume forall m n. m <= n ==> expectation p (X n) <= expectation p (X m) [hyp2];
    assume forall m n. m <= n ==> expectation p (X m) <= expectation p (X n) [hyp3];
    now [first]
      assume m <= n [hyp4];
      thus expectation p (X m) = expectation p (X n) by (REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp4;
    end;
    now [second]
      assume n <= m [hyp5];
      thus expectation p (X m) = expectation p (X n) by (REWRITE_TAC [GSYM REAL_LE_ANTISYM] THEN ASM_MESON_TAC []), hyp, hyp2, hyp3, hyp5;
    end;
  qed by DISJ_CASES_TAC (SPECL [`m:num`; `n:num`] LE_CASES), hyp, hyp2, hyp3, first, second;
  supermartingale p FF X
  ==> (forall m n. m <= n ==> expectation p (X m) <= expectation p (X n))
  ==> expectation p (X m) = expectation p (X n) [sufficient3] by DISCH_THEN ((o) MP_TAC (MATCH_MP SUPERMARTINGALE_EXPECTATION_DECREASING)), hyp, sufficient4;
  (forall m n. m <= n ==> expectation p (X m) <= expectation p (X n))
  ==> expectation p (X m) = expectation p (X n) [sufficient2] by MATCH_MP_TAC, sufficient3, fact2;
  submartingale p FF X ==> expectation p (X m) = expectation p (X n) [sufficient] by DISCH_THEN ((o) MP_TAC (MATCH_MP SUBMARTINGALE_EXPECTATION_INCREASING)), hyp, sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

(* --- Constant process is a martingale --- *)

let MARTINGALE_CONST = Miz3_inline.prove
 (`!p:A prob_space FF c. filtration p FF
     ==> martingale p FF (\n x. c)`,
  ("@binding:Probability/martingales.ml:2281:4:MARTINGALE_CONST:0", {miz|!(p:(A)prob_space) FF c. (filtration p FF ==> martingale p FF (\n x. c))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let c be real;
  assume filtration p FF [hyp];
  simple_martingale p FF (\n x. c) [sufficient] by ASM_SIMP_TAC [SIMPLE_MARTINGALE_CONST], hyp;
qed by MATCH_MP_TAC SIMPLE_IMP_MARTINGALE, sufficient;
|miz}));;

(* ================================================================== *)
(* Optional stopping theorems for general martingales                 *)
(* ================================================================== *)

(* EXPECTATION_EXT: defined in expectation.ml *)

(* --- Measurability of stopped process --- *)

let RANDOM_VARIABLE_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau n.
    adapted p FF X /\ filtration p FF /\ stopping_time p FF tau
    ==> random_variable p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:2295:4:RANDOM_VARIABLE_STOPPED_PROCESS:0", {miz|!(p :(A)prob_space) FF X tau n.
    adapted (p :(A)prob_space) FF X /\
    filtration (p :(A)prob_space) FF /\
    stopping_time (p :(A)prob_space) FF tau
    ==> random_variable (p :(A)prob_space) (stopped_process X tau n) [1]
proof
  !FF (p :(A)prob_space) X tau n.
      adapted (p :(A)prob_space) FF X /\
      filtration (p :(A)prob_space) FF /\
      stopping_time (p :(A)prob_space) FF tau
      ==> random_variable (p :(A)prob_space) (stopped_process X tau n) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    let tau be A->num;
    let n be num;
    stopping_time p FF tau
    ==> filtration p FF
    ==> adapted p FF X
    ==> random_variable p (stopped_process X tau n) [3]
    proof
      assume stopping_time p FF tau [4];
      assume filtration p FF [5];
      assume adapted p FF X [6];
      !a.
          {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
          prob_events p [7]
      proof
        let a be real;
        (!n.
             sigma_algebra (FF n) /\
             FF n SUBSET prob_events p /\
             UNIONS (FF n) = prob_carrier p) /\
        (!m n. m <= n ==> FF m SUBSET FF n)
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN FF 0
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [8] by MIZ3_HOL_CONTEXT [""] (SET_TAC []),4;
        filtration p FF
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN FF 0
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [9]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [filtration; sub_sigma_algebra]),4,8;
        {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN FF 0
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),5,4,9;
        (!v. {x | x IN prob_carrier p /\ real_le (X 0 x) v} IN FF 0)
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:real")))),5,4,10;
        (!n v. {x | x IN prob_carrier p /\ real_le (X n x) v} IN FF n)
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "0")))),5,4,11;
        adapted p FF X
        ==> {x | x IN prob_carrier p /\ real_le (X 0 x) a} IN
            prob_events p [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [adapted; measurable_wrt]),5,4,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "adapted (p:A prob_space) FF (X:num->A->real)")),6,5,4,13;
      random_variable p (stopped_process X tau 0) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [random_variable; stopped_process; MIN; LE_0]),6,5,4,7;
      !n.
          random_variable p (stopped_process X tau n)
          ==> random_variable p (stopped_process X tau (SUC n)) [15]
      proof
        let n be num;
        assume random_variable p (stopped_process X tau n) [16];
        !v.
            {x | x IN prob_carrier p /\
                 real_le (stopped_process X tau (SUC n) x) v} IN
            prob_events p [17]
        proof
          let v be real;
          !x.
              (x IN prob_carrier p /\
               real_le (stopped_process X tau (SUC n) x) v) =
              ((x IN prob_carrier p /\ tau x > n) /\
               x IN prob_carrier p /\
               real_le (X (SUC n) x) v \/
               (x IN prob_carrier p /\ tau x <= n) /\
               x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v) [18]
          proof
            let x be A;
            x IN prob_carrier p
            ==> (x IN prob_carrier p /\
                 real_le (stopped_process X tau (SUC n) x) v) =
                ((x IN prob_carrier p /\ tau x > n) /\
                 x IN prob_carrier p /\
                 real_le (X (SUC n) x) v \/
                 (x IN prob_carrier p /\ tau x <= n) /\
                 x IN prob_carrier p /\
                 real_le (stopped_process X tau n x) v) [19]
            proof
              assume x IN prob_carrier p [20];
              tau x > n
              ==> real_le (X (MIN (SUC n) (tau x)) x) v =
                  (tau x > n /\ real_le (X (SUC n) x) v \/
                   tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [21]
              proof
                assume tau x > n [22];
                (if SUC n <= tau x then SUC n else tau x) = SUC n [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,16,20,22;
                MIN (SUC n) (tau x) = SUC n [24]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),6,5,4,16,20,22,23;
                real_le (X (SUC n) x) v =
                (real_le (X (SUC n) x) v \/
                 tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,16,20,22;
                real_le (X (MIN (SUC n) (tau x)) x) v =
                (real_le (X (SUC n) x) v \/
                 tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC),6,5,4,16,20,22,24,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,16,20,22,26;
              ~(tau x > n)
              ==> real_le (X (MIN (SUC n) (tau x)) x) v =
                  (tau x > n /\ real_le (X (SUC n) x) v \/
                   tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [27]
              proof
                assume ~(tau x > n) [28];
                (if SUC n <= tau x then SUC n else tau x) = tau x [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,16,20,28;
                MIN (SUC n) (tau x) = tau x [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),6,5,4,16,20,28,29;
                (if n <= tau x then n else tau x) = tau x [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,16,20,28;
                MIN n (tau x) = tau x [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),6,5,4,16,20,28,31;
                real_le (X (tau x) x) v =
                (tau x <= n /\ real_le (X (tau x) x) v) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,16,20,28;
                real_le (X (tau x) x) v =
                (tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN n ((tau:A->num) x) = tau x") SUBST1_TAC),6,5,4,16,20,28,32,33;
                real_le (X (MIN (SUC n) (tau x)) x) v =
                (tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = tau x") SUBST1_TAC),6,5,4,16,20,28,30,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,16,20,28,35;
              real_le (X (MIN (SUC n) (tau x)) x) v =
              (tau x > n /\ real_le (X (SUC n) x) v \/
               tau x <= n /\ real_le (X (MIN n (tau x)) x) v) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(tau:A->num) x > n")),6,5,4,16,20,21,27;
              real_le (stopped_process X tau (SUC n) x) v =
              (tau x > n /\ real_le (X (SUC n) x) v \/
               tau x <= n /\ real_le (stopped_process X tau n x) v) [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [stopped_process]),6,5,4,16,20,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,16,20,37;
            ~(x IN prob_carrier p)
            ==> (x IN prob_carrier p /\
                 real_le (stopped_process X tau (SUC n) x) v) =
                ((x IN prob_carrier p /\ tau x > n) /\
                 x IN prob_carrier p /\
                 real_le (X (SUC n) x) v \/
                 (x IN prob_carrier p /\ tau x <= n) /\
                 x IN prob_carrier p /\
                 real_le (stopped_process X tau n x) v) [38]
            proof
              assume ~(x IN prob_carrier p) [39];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),6,5,4,16,39;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:A) IN prob_carrier p")),6,5,4,16,19,38;
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau (SUC n) x) v} =
          {x | x IN prob_carrier p /\ tau x > n} INTER
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} UNION
          {x | x IN prob_carrier p /\ tau x <= n} INTER
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INTER; IN_UNION]),6,5,4,16,18;
          {x | x IN prob_carrier p /\ tau x > n} IN FF n
          ==> {x | x IN prob_carrier p /\ tau x > n} IN prob_events p [41]
          proof
            assume {x | x IN prob_carrier p /\ tau x > n} IN FF n [42];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),6,5,4,16,42;
          (filtration p FF /\ stopping_time p FF tau
           ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n)
          ==> {x | x IN prob_carrier p /\ tau x > n} IN prob_events p [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,16,41;
          {x | x IN prob_carrier p /\ tau x > n} IN prob_events p [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:A prob_space";
     parse_term "FF:num->(A->bool)->bool";
     parse_term "tau:A->num";
     parse_term "n:num"] STOPPING_TIME_GT_IN_FF)),6,5,4,16,43;
          (!n.
               sigma_algebra (FF n) /\
               FF n SUBSET prob_events p /\
               UNIONS (FF n) = prob_carrier p) /\
          (!m n. m <= n ==> FF m SUBSET FF n)
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              FF (SUC n)
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [45]
            by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),4,16;
          filtration p FF
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              FF (SUC n)
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [46]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [filtration; sub_sigma_algebra]),4,16,45;
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
          FF (SUC n)
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),5,4,16,46;
          (!v.
               {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
               FF (SUC n))
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:real")))),5,4,16,47;
          (!n v.
               {x | x IN prob_carrier p /\ real_le (X n x) v} IN FF n)
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "SUC n")))),5,4,16,48;
          adapted p FF X
          ==> {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
              prob_events p [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [adapted; measurable_wrt]),5,4,16,49;
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
          prob_events p [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "adapted (p:A prob_space) FF (X:num->A->real)")),6,5,4,16,50;
          {x | x IN prob_carrier p /\ tau x > n} IN prob_events p /\
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
          prob_events p [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,16,44,51;
          {x | x IN prob_carrier p /\ tau x > n} INTER
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
          prob_events p [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),6,5,4,16,52;
          (!n.
               sigma_algebra (FF n) /\
               FF n SUBSET prob_events p /\
               UNIONS (FF n) = prob_carrier p) /\
          (!m n. m <= n ==> FF m SUBSET FF n)
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN FF n
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [54]
            by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),6,16;
          filtration p FF
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN FF n
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [55]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [filtration; sub_sigma_algebra]),6,16,54;
          {x | x IN prob_carrier p /\ tau x <= n} IN FF n
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),6,5,16,55;
          (!n. {x | x IN prob_carrier p /\ tau x <= n} IN FF n)
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),6,5,16,56;
          stopping_time p FF tau
          ==> {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [stopping_time]),6,5,16,57;
          {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "stopping_time (p:A prob_space) FF tau")),6,5,4,16,58;
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p
          ==> {x | x IN prob_carrier p /\
                   real_le (stopped_process X tau n x) v} IN
              prob_events p [60]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),6,5,4;
          (!a.
               {x | x IN prob_carrier p /\
                    real_le (stopped_process X tau n x) a} IN
               prob_events p)
          ==> {x | x IN prob_carrier p /\
                   real_le (stopped_process X tau n x) v} IN
              prob_events p [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "v:real")))),6,5,4,60;
          random_variable p (stopped_process X tau n)
          ==> {x | x IN prob_carrier p /\
                   real_le (stopped_process X tau n x) v} IN
              prob_events p [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [random_variable]),6,5,4,61;
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "random_variable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")),6,5,4,16,62;
          {x | x IN prob_carrier p /\ tau x <= n} IN prob_events p /\
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p [64]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,16,59,63;
          {x | x IN prob_carrier p /\ tau x <= n} INTER
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p [65]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_INTER_IN_EVENTS),6,5,4,16,64;
          {x | x IN prob_carrier p /\ tau x > n} INTER
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} IN
          prob_events p /\
          {x | x IN prob_carrier p /\ tau x <= n} INTER
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,16,53,65;
          {x | x IN prob_carrier p /\ tau x > n} INTER
          {x | x IN prob_carrier p /\ real_le (X (SUC n) x) v} UNION
          {x | x IN prob_carrier p /\ tau x <= n} INTER
          {x | x IN prob_carrier p /\
               real_le (stopped_process X tau n x) v} IN
          prob_events p [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PROB_UNION_IN_EVENTS),6,5,4,16,66;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{x:A | x IN prob_carrier p /\\ stopped_process (X:num->A->real) (tau:A->num) (SUC n) x <= v} =\n      ({x | x IN prob_carrier p /\\ tau x > n} INTER\n       {x | x IN prob_carrier p /\\ X (SUC n) x <= v}) UNION\n      ({x | x IN prob_carrier p /\\ tau x <= n} INTER\n       {x | x IN prob_carrier p /\\ stopped_process X tau n x <= v})")
  SUBST1_TAC),6,5,4,16,40,67;
        !a.
            {x | x IN prob_carrier p /\
                 real_le (stopped_process X tau (SUC n) x) a} IN
            prob_events p [68]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "v:real")),6,5,4,16,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [random_variable]),6,5,4,16,68;
      !n. random_variable p (stopped_process X tau n) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),6,5,4,14,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),6,5,4,69;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* --- Integrability of stopped process --- *)

let INTEGRABLE_STOPPED_PROCESS = Miz3_inline.prove
 (`!p:A prob_space FF X tau N n.
    adapted p FF X /\ filtration p FF /\
    bounded_stopping_time p FF tau N /\
    (!k. integrable p (X k))
    ==> integrable p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:2351:4:INTEGRABLE_STOPPED_PROCESS:0", {miz|!(p :(A)prob_space) FF X tau N n.
    adapted (p :(A)prob_space) FF X /\
    filtration (p :(A)prob_space) FF /\
    bounded_stopping_time (p :(A)prob_space) FF tau N /\
    (!k. integrable (p :(A)prob_space) (X k))
    ==> integrable (p :(A)prob_space) (stopped_process X tau n) [1]
proof
  !FF N n (p :(A)prob_space) X tau.
      adapted (p :(A)prob_space) FF X /\
      filtration (p :(A)prob_space) FF /\
      bounded_stopping_time (p :(A)prob_space) FF tau N /\
      (!k. integrable (p :(A)prob_space) (X k))
      ==> integrable (p :(A)prob_space) (stopped_process X tau n) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N n be num;
    let p be (A)prob_space;
    let X be num->A->real;
    let tau be A->num;
    (!k. integrable p (X k))
    ==> bounded_stopping_time p FF tau N
    ==> filtration p FF
    ==> adapted p FF X
    ==> integrable p (stopped_process X tau n) [3]
    proof
      assume !k. integrable p (X k) [4];
      assume bounded_stopping_time p FF tau N [5];
      assume filtration p FF [6];
      assume adapted p FF X [7];
      stopping_time p FF tau [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),7,6,5,4;
      stopping_time p FF tau ==> integrable p (stopped_process X tau n) [9]
      proof
        assume stopping_time p FF tau [10];
        stopped_process X tau 0 = X 0 [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),7,6,5,4,10;
        integrable p (X 0) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,10;
        integrable p (stopped_process X tau 0) [13] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "stopped_process (X:num->A->real) (tau:A->num) 0 = X 0")
  SUBST1_TAC),7,6,5,4,10,11,12;
        !n.
            integrable p (stopped_process X tau n)
            ==> integrable p (stopped_process X tau (SUC n)) [14]
        proof
          let n be num;
          assume integrable p (stopped_process X tau n) [15];
          adapted p FF X /\ filtration p FF /\ stopping_time p FF tau [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,10,15;
          ?FF.
              adapted p FF X /\
              filtration p FF /\
              stopping_time p FF tau [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "FF:num->(A->bool)->bool")),7,6,5,4,10,15,16;
          random_variable p (stopped_process X tau (SUC n)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC RANDOM_VARIABLE_STOPPED_PROCESS),7,6,5,4,10,15,17;
          integrable p (X (SUC n)) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,10,15;
          integrable p (\x. X (SUC n) x) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),7,6,5,4,10,15,19;
          integrable p (\x. real_abs (X (SUC n) x)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_ABS),7,6,5,4,10,15,20;
          integrable p (\x. stopped_process X tau n x) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ETA_AX]),7,6,5,4,10,15,15;
          integrable p (\x. real_abs (stopped_process X tau n x)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_ABS),7,6,5,4,10,15,22;
          integrable p (\x. real_abs (X (SUC n) x)) /\
          integrable p (\x. real_abs (stopped_process X tau n x)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),7,6,5,4,10,15,21,23;
          integrable p
          (\x.
               real_add (real_abs (X (SUC n) x))
               (real_abs (stopped_process X tau n x))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_ADD),7,6,5,4,10,15,24;
          !x.
              x IN prob_carrier p
              ==> real_le (real_abs (stopped_process X tau (SUC n) x))
                  (real_abs
                  ((\x.
                        real_add (real_abs (X (SUC n) x))
                        (real_abs (stopped_process X tau n x)))
                  x)) [26]
          proof
            let x be A;
            x IN prob_carrier p
            ==> real_le (real_abs (stopped_process X tau (SUC n) x))
                (real_abs
                ((\x.
                      real_add (real_abs (X (SUC n) x))
                      (real_abs (stopped_process X tau n x)))
                x)) [27]
            proof
              assume x IN prob_carrier p [28];
              tau x > n
              ==> real_le (real_abs (X (MIN (SUC n) (tau x)) x))
                  (real_abs
                  (real_add (real_abs (X (SUC n) x))
                  (real_abs (X (MIN n (tau x)) x)))) [29]
              proof
                assume tau x > n [30];
                (if SUC n <= tau x then SUC n else tau x) = SUC n [31]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,10,15,28,30;
                MIN (SUC n) (tau x) = SUC n [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),7,6,5,4,10,15,28,30,31;
                real_le (real_abs (X (SUC n) x))
                (real_abs
                (real_add (real_abs (X (SUC n) x))
                (real_abs (X (MIN n (tau x)) x)))) [33]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,10,15,28,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC),7,6,5,4,10,15,28,30,32,33;
              ~(tau x > n)
              ==> real_le (real_abs (X (MIN (SUC n) (tau x)) x))
                  (real_abs
                  (real_add (real_abs (X (SUC n) x))
                  (real_abs (X (MIN n (tau x)) x)))) [34]
              proof
                assume ~(tau x > n) [35];
                (if SUC n <= tau x then SUC n else tau x) = tau x [36]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,10,15,28,35;
                MIN (SUC n) (tau x) = tau x [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),7,6,5,4,10,15,28,35,36;
                (if n <= tau x then n else tau x) = tau x [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,10,15,28,35;
                MIN n (tau x) = tau x [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MIN]),7,6,5,4,10,15,28,35,38;
                real_le (real_abs (X (tau x) x))
                (real_abs
                (real_add (real_abs (X (SUC n) x))
                (real_abs (X (tau x) x)))) [40]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),7,6,5,4,10,15,28,35;
                real_le (real_abs (X (tau x) x))
                (real_abs
                (real_add (real_abs (X (SUC n) x))
                (real_abs (X (MIN n (tau x)) x)))) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN n ((tau:A->num) x) = tau x") SUBST1_TAC),7,6,5,4,10,15,28,35,39,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "MIN (SUC n) ((tau:A->num) x) = tau x") SUBST1_TAC),7,6,5,4,10,15,28,35,37,41;
              real_le (real_abs (X (MIN (SUC n) (tau x)) x))
              (real_abs
              (real_add (real_abs (X (SUC n) x))
              (real_abs (X (MIN n (tau x)) x)))) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(tau:A->num) x > n")),7,6,5,4,10,15,28,29,34;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [stopped_process])),7,6,5,4,10,15,28,42;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),7,6,5,4,10,15,27;
          random_variable p (stopped_process X tau (SUC n)) /\
          integrable p
          (\x.
               real_add (real_abs (X (SUC n) x))
               (real_abs (stopped_process X tau n x))) /\
          (!x.
               x IN prob_carrier p
               ==> real_le (real_abs (stopped_process X tau (SUC n) x))
                   (real_abs
                   ((\x.
                         real_add (real_abs (X (SUC n) x))
                         (real_abs (stopped_process X tau n x)))
                   x))) [43]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC)),7,6,5,4,10,15,18,25,26;
          ?h.
              random_variable p (stopped_process X tau (SUC n)) /\
              integrable p h /\
              (!x.
                   x IN prob_carrier p
                   ==> real_le
                       (real_abs (stopped_process X tau (SUC n) x))
                       (real_abs (h x))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x:A. abs((X:num->A->real) (SUC n) x) + abs(stopped_process X (tau:A->num) n x)")),7,6,5,4,10,15,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_DOMINATED),7,6,5,4,10,15,44;
        !n. integrable p (stopped_process X tau n) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,10,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),7,6,5,4,10,45;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),7,6,5,4,8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* --- Doob Optional Stopping Theorem (martingale) --- *)

let DOOB_OPTIONAL_STOPPING = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    martingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) = expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:2383:4:DOOB_OPTIONAL_STOPPING:0", {miz|!(p :(A)prob_space) FF X tau N.
    martingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             expectation (p :(A)prob_space) (stopped_process X tau n) =
             expectation (p :(A)prob_space) (X 0)) [1]
proof
  !FF N tau (p :(A)prob_space) X.
      martingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               expectation (p :(A)prob_space) (stopped_process X tau n) =
               expectation (p :(A)prob_space) (X 0)) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let tau be A->num;
    let p be (A)prob_space;
    let X be num->A->real;
    bounded_stopping_time p FF tau N
    ==> martingale p FF X
    ==> (!n. expectation p (stopped_process X tau n) = expectation p (X 0)) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume martingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [martingale]),5,4;
      filtration p FF
      ==> (!n.
               expectation p (stopped_process X tau n) =
               expectation p (X 0)) [7]
      proof
        assume filtration p FF [8];
        adapted p FF X [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [martingale]),5,4,8;
        adapted p FF X
        ==> (!n.
                 expectation p (stopped_process X tau n) =
                 expectation p (X 0)) [10]
        proof
          assume adapted p FF X [11];
          !k. integrable p (X k) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [martingale]),5,4,8,11;
          (!k. integrable p (X k))
          ==> (!n.
                   expectation p (stopped_process X tau n) =
                   expectation p (X 0)) [13]
          proof
            assume !k. integrable p (X k) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> (!n.
                     expectation p (stopped_process X tau n) =
                     expectation p (X 0)) [16]
            proof
              assume stopping_time p FF tau [17];
              !n a.
                  a IN FF n
                  ==> expectation p
                      (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                      expectation p
                      (\x. real_mul (X n x) (indicator_fn a x)) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [martingale]),5,4,8,11,14,17;
              (!n a.
                   a IN FF n
                   ==> expectation p
                       (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                       expectation p
                       (\x. real_mul (X n x) (indicator_fn a x)))
              ==> (!n.
                       expectation p (stopped_process X tau n) =
                       expectation p (X 0)) [19]
              proof
                assume !n a.
                           a IN FF n
                           ==> expectation p
                               (\x.
                                    real_mul (X (SUC n) x)
                                    (indicator_fn a x)) =
                               expectation p
                               (\x.
                                    real_mul (X n x) (indicator_fn a x)) [20];
                stopped_process X tau 0 = X 0 [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14,17,20;
                expectation p (stopped_process X tau 0) =
                expectation p (X 0) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,8,11,14,17,20,21;
                !n.
                    expectation p (stopped_process X tau n) =
                    expectation p (X 0)
                    ==> expectation p (stopped_process X tau (SUC n)) =
                        expectation p (X 0) [23]
                proof
                  let n be num;
                  assume expectation p (stopped_process X tau n) =
                         expectation p (X 0) [24];
                  !A.
                      {x | x IN prob_carrier p /\ tau x > n} = A
                      ==> expectation p (stopped_process X tau (SUC n)) =
                          expectation p (X 0) [25]
                  proof
                    let A be A->bool;
                    assume {x | x IN prob_carrier p /\ tau x > n} = A [26];
                    {x | x IN prob_carrier p /\ tau x > n} IN FF n [27]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF]),5,4,8,11,14,17,20,24,26;
                    A IN FF n [28]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,24,26,27;
                    A IN FF n
                    ==> expectation p (stopped_process X tau (SUC n)) =
                        expectation p (X 0) [29]
                    proof
                      assume A IN FF n [30];
                      A IN prob_events p [31]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),5,4,8,11,14,17,20,24,26,30;
                      A IN prob_events p
                      ==> expectation p (stopped_process X tau (SUC n)) =
                          expectation p (X 0) [32]
                      proof
                        assume A IN prob_events p [33];
                        integrable p (\x. X (SUC n) x) /\
                        integrable p (\x. X n x) [34]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,20,24,26,30,33;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SUB),5,4,8,11,14,17,20,24,26,30,33,34;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) /\
                        A IN prob_events p [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,24,26,30,33,35;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x)) [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,20,24,26,30,33,36;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x))
                        ==> expectation p
                            (stopped_process X tau (SUC n)) =
                            expectation p (X 0) [38]
                        proof
                          assume integrable p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x)) [39];
                          adapted p FF X /\
                          filtration p FF /\
                          bounded_stopping_time p FF tau N /\
                          (!k. integrable p (X k)) [40]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,24,26,30,33,39;
                          ?FF N.
                              adapted p FF X /\
                              filtration p FF /\
                              bounded_stopping_time p FF tau N /\
                              (!k. integrable p (X k)) [41]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "FF:num->(A->bool)->bool"; parse_term "N:num"]),5,4,8,11,14,17,20,24,26,30,33,39,40;
                          integrable p (stopped_process X tau n) [42]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS),5,4,8,11,14,17,20,24,26,30,33,39,41;
                          integrable p (stopped_process X tau n)
                          ==> expectation p
                              (stopped_process X tau (SUC n)) =
                              expectation p (X 0) [43]
                          proof
                            assume integrable p
                                   (stopped_process X tau n) [44];
                            !x.
                                x IN prob_carrier p
                                ==> stopped_process X tau (SUC n) x =
                                    (\x.
                                         real_add
                                         (stopped_process X tau n x)
                                         (real_mul
                                          (real_sub (X (SUC n) x)
                                          (X n x))
                                         (indicator_fn A x)))
                                    x [45]
                            proof
                              let x be A;
                              x IN prob_carrier p
                              ==> stopped_process X tau (SUC n) x =
                                  (\x.
                                       real_add
                                       (stopped_process X tau n x)
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn A x)))
                                  x [46]
                              proof
                                assume x IN prob_carrier p [47];
                                tau x > n
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    real_sub (X (SUC n) x) (X n x)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if T
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [48]
                                proof
                                  assume tau x > n [49];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,47,49;
                                ~(tau x > n)
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    (real_of_num 0)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if F
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [50]
                                proof
                                  assume ~(tau x > n) [51];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,47,51;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [52]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,47,48,50;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if x IN prob_carrier p /\
                                        tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [53]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,24,26,30,33,39,44,47,52;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn
                                     {x | x IN prob_carrier p /\
                                          tau x > n}
                                    x)) [54]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,17,20,24,26,30,33,39,44,47,53;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn A x)) [55]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,24,26,30,33,39,44,47,54;
                                stopped_process X tau (SUC n) x =
                                real_add (stopped_process X tau n x)
                                (real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn A x)) [56]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,20,24,26,30,33,39,44,47,55;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,20,24,26,30,33,39,44,47,56;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,20,24,26,30,33,39,44,46;
                            expectation p
                            (stopped_process X tau (SUC n)) =
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) [57]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EXPECTATION_EXT),5,4,8,11,14,17,20,24,26,30,33,39,44,45;
                            !x.
                                real_mul
                                (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn A x) =
                                real_sub
                                (real_mul (X (SUC n) x)
                                (indicator_fn A x))
                                (real_mul (X n x) (indicator_fn A x)) [58]
                            proof
                              let x be A;
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44;
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)) =
                            (\x.
                                 real_sub
                                 (real_mul (X (SUC n) x)
                                 (indicator_fn A x))
                                 (real_mul (X n x) (indicator_fn A x))) [59]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,8,11,14,17,20,24,26,30,33,39,44,58;
                            integrable p (\x. X (SUC n) x) /\
                            A IN prob_events p [60]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,20,24,26,30,33,39,44;
                            integrable p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn A x)) [61]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,20,24,26,30,33,39,44,60;
                            integrable p (\x. X n x) /\
                            A IN prob_events p [62]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,20,24,26,30,33,39,44;
                            integrable p
                            (\x. real_mul (X n x) (indicator_fn A x)) [63]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,20,24,26,30,33,39,44,62;
                            integrable p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn A x)) /\
                            integrable p
                            (\x. real_mul (X n x) (indicator_fn A x)) [64]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,61,63;
                            integrable p
                            (\x. real_mul (X n x) (indicator_fn A x))
                            ==> integrable p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                            ==> expectation p
                                (\x.
                                     real_sub
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                                     (real_mul (X n x)
                                     (indicator_fn A x))) =
                                (real_of_num 0) [65]
                            proof
                              assume integrable p
                                     (\x.
                                          real_mul (X n x)
                                          (indicator_fn A x)) [66];
                              assume integrable p
                                     (\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn A x)) [67];
                              real_sub
                              (expectation p
                              (\x. real_mul (X n x) (indicator_fn A x)))
                              (expectation p
                              (\x. real_mul (X n x) (indicator_fn A x))) =
                              (real_of_num 0) [68]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,67,66;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXPECTATION_SUB]),5,4,8,11,14,17,20,24,26,30,33,39,44,67,66,68;
                            expectation p
                            (\x.
                                 real_sub
                                 (real_mul (X (SUC n) x)
                                 (indicator_fn A x))
                                 (real_mul (X n x) (indicator_fn A x))) =
                            (real_of_num 0) [69] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\\\n                 integrable p (\\x. X n x * indicator_fn A x)")
  STRIP_ASSUME_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,64,65;
                            expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)) =
                            (real_of_num 0) [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =\n      (\\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)")
  SUBST1_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,59,69;
                            real_add (expectation p (X 0))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) =
                            expectation p (X 0) [71]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) = &0")
  (fun th -> then_ (REWRITE_TAC [th]) REAL_ARITH_TAC)),5,4,8,11,14,17,20,24,26,30,33,39,44,70;
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) =
                            real_add (expectation p (X 0))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)))
                            ==> expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))) =
                                expectation p (X 0) [72]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,71;
                            (integrable p (stopped_process X tau n) /\
                             integrable p
                             (\x.
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn A x))
                             ==> expectation p
                                 (\x.
                                      real_add
                                      (stopped_process X tau n x)
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))) =
                                 real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                 (expectation p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))))
                            ==> expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))) =
                                expectation p (X 0) [73]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,24,26,30,33,39,44,72;
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) =
                            expectation p (X 0) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x"]
        EXPECTATION_ADD))),5,4,8,11,14,17,20,24,26,30,33,39,44,73;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n      expectation p (\\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))")
  SUBST1_TAC),5,4,8,11,14,17,20,24,26,30,33,39,44,57,74;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")
  ASSUME_TAC),5,4,8,11,14,17,20,24,26,30,33,39,42,43;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,20,24,26,30,33,37,38;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN prob_events (p:A prob_space)")
  ASSUME_TAC),5,4,8,11,14,17,20,24,26,30,31,32;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,20,24,26,28,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "A = {x:A | x IN prob_carrier p /\\ (tau:A->num) x > n}")),5,4,8,11,14,17,20,24,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,20,22,23;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. a IN (FF:num->(A->bool)->bool) n\n    ==> expectation (p:A prob_space) (\\x. (X:num->A->real) (SUC n) x * indicator_fn a x) =\n        expectation p (\\x. X n x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,14,17,18,19;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!k. integrable (p:A prob_space) ((X:num->A->real) k)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "adapted (p:A prob_space) FF (X:num->A->real)")
  ASSUME_TAC),5,4,8,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "filtration (p:A prob_space) FF") ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* --- Submartingale optional stopping (general) --- *)

let SUBMARTINGALE_OPTIONAL_STOPPING_GE = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    submartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (X 0) <= expectation p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:2446:4:SUBMARTINGALE_OPTIONAL_STOPPING_GE:0", {miz|!(p :(A)prob_space) FF X tau N.
    submartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             real_le (expectation (p :(A)prob_space) (X 0))
             (expectation (p :(A)prob_space) (stopped_process X tau n))) [1]
proof
  !FF N (p :(A)prob_space) X tau.
      submartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               real_le (expectation (p :(A)prob_space) (X 0))
               (expectation (p :(A)prob_space)
               (stopped_process X tau n))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let p be (A)prob_space;
    let X be num->A->real;
    let tau be A->num;
    bounded_stopping_time p FF tau N
    ==> submartingale p FF X
    ==> (!n.
    real_le (expectation p (X 0))
    (expectation p (stopped_process X tau n))) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume submartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [submartingale]),5,4;
      filtration p FF
      ==> (!n.
               real_le (expectation p (X 0))
               (expectation p (stopped_process X tau n))) [7]
      proof
        assume filtration p FF [8];
        adapted p FF X [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [submartingale]),5,4,8;
        adapted p FF X
        ==> (!n.
                 real_le (expectation p (X 0))
                 (expectation p (stopped_process X tau n))) [10]
        proof
          assume adapted p FF X [11];
          !k. integrable p (X k) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [submartingale]),5,4,8,11;
          (!k. integrable p (X k))
          ==> (!n.
                   real_le (expectation p (X 0))
                   (expectation p (stopped_process X tau n))) [13]
          proof
            assume !k. integrable p (X k) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> (!n.
                     real_le (expectation p (X 0))
                     (expectation p (stopped_process X tau n))) [16]
            proof
              assume stopping_time p FF tau [17];
              !n a.
                  a IN FF n
                  ==> real_le
                      (expectation p
                      (\x. real_mul (X n x) (indicator_fn a x)))
                      (expectation p
                      (\x. real_mul (X (SUC n) x) (indicator_fn a x))) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [submartingale]),5,4,8,11,14,17;
              (!n a.
                   a IN FF n
                   ==> real_le
                       (expectation p
                       (\x. real_mul (X n x) (indicator_fn a x)))
                       (expectation p
                       (\x. real_mul (X (SUC n) x) (indicator_fn a x))))
              ==> (!n.
                       real_le (expectation p (X 0))
                       (expectation p (stopped_process X tau n))) [19]
              proof
                assume !n a.
                           a IN FF n
                           ==> real_le
                               (expectation p
                               (\x.
                                    real_mul (X n x) (indicator_fn a x)))
                               (expectation p
                               (\x.
                                    real_mul (X (SUC n) x)
                                    (indicator_fn a x))) [20];
                stopped_process X tau 0 = X 0 [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14,17,20;
                real_le (expectation p (X 0)) (expectation p (X 0)) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20;
                real_le (expectation p (X 0))
                (expectation p (stopped_process X tau 0)) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "stopped_process (X:num->A->real) (tau:A->num) 0 = X 0")
  SUBST1_TAC),5,4,8,11,14,17,20,21,22;
                !n.
                    real_le (expectation p (X 0))
                    (expectation p (stopped_process X tau n))
                    ==> real_le (expectation p (X 0))
                        (expectation p (stopped_process X tau (SUC n))) [24]
                proof
                  let n be num;
                  assume real_le (expectation p (X 0))
                         (expectation p (stopped_process X tau n)) [25];
                  !A.
                      {x | x IN prob_carrier p /\ tau x > n} = A
                      ==> real_le
                          (expectation p (stopped_process X tau n))
                          (expectation p
                          (stopped_process X tau (SUC n))) [26]
                  proof
                    let A be A->bool;
                    assume {x | x IN prob_carrier p /\ tau x > n} = A [27];
                    {x | x IN prob_carrier p /\ tau x > n} IN FF n [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF]),5,4,8,11,14,17,20,25,27;
                    A IN FF n [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,25,27,28;
                    A IN FF n
                    ==> real_le
                        (expectation p (stopped_process X tau n))
                        (expectation p (stopped_process X tau (SUC n))) [30]
                    proof
                      assume A IN FF n [31];
                      A IN prob_events p [32]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),5,4,8,11,14,17,20,25,27,31;
                      A IN prob_events p
                      ==> real_le
                          (expectation p (stopped_process X tau n))
                          (expectation p
                          (stopped_process X tau (SUC n))) [33]
                      proof
                        assume A IN prob_events p [34];
                        integrable p (\x. X (SUC n) x) /\
                        integrable p (\x. X n x) [35]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,20,25,27,31,34;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SUB),5,4,8,11,14,17,20,25,27,31,34,35;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) /\
                        A IN prob_events p [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,36;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x)) [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,20,25,27,31,34,37;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x))
                        ==> real_le
                            (expectation p (stopped_process X tau n))
                            (expectation p
                            (stopped_process X tau (SUC n))) [39]
                        proof
                          assume integrable p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x)) [40];
                          adapted p FF X /\
                          filtration p FF /\
                          bounded_stopping_time p FF tau N /\
                          (!k. integrable p (X k)) [41]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40;
                          ?FF N.
                              adapted p FF X /\
                              filtration p FF /\
                              bounded_stopping_time p FF tau N /\
                              (!k. integrable p (X k)) [42]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "FF:num->(A->bool)->bool"; parse_term "N:num"]),5,4,8,11,14,17,20,25,27,31,34,40,41;
                          integrable p (stopped_process X tau n) [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS),5,4,8,11,14,17,20,25,27,31,34,40,42;
                          integrable p (stopped_process X tau n)
                          ==> real_le
                              (expectation p (stopped_process X tau n))
                              (expectation p
                              (stopped_process X tau (SUC n))) [44]
                          proof
                            assume integrable p
                                   (stopped_process X tau n) [45];
                            !x.
                                x IN prob_carrier p
                                ==> stopped_process X tau (SUC n) x =
                                    (\x.
                                         real_add
                                         (stopped_process X tau n x)
                                         (real_mul
                                          (real_sub (X (SUC n) x)
                                          (X n x))
                                         (indicator_fn A x)))
                                    x [46]
                            proof
                              let x be A;
                              x IN prob_carrier p
                              ==> stopped_process X tau (SUC n) x =
                                  (\x.
                                       real_add
                                       (stopped_process X tau n x)
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn A x)))
                                  x [47]
                              proof
                                assume x IN prob_carrier p [48];
                                tau x > n
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    real_sub (X (SUC n) x) (X n x)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if T
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [49]
                                proof
                                  assume tau x > n [50];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,50;
                                ~(tau x > n)
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    (real_of_num 0)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if F
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [51]
                                proof
                                  assume ~(tau x > n) [52];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,52;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [53]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,49,51;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if x IN prob_carrier p /\
                                        tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [54]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40,45,48,53;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn
                                     {x | x IN prob_carrier p /\
                                          tau x > n}
                                    x)) [55]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,17,20,25,27,31,34,40,45,48,54;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn A x)) [56]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,25,27,31,34,40,45,48,55;
                                stopped_process X tau (SUC n) x =
                                real_add (stopped_process X tau n x)
                                (real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn A x)) [57]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,20,25,27,31,34,40,45,48,56;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,20,25,27,31,34,40,45,48,57;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,20,25,27,31,34,40,45,47;
                            expectation p
                            (stopped_process X tau (SUC n)) =
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) [58]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EXPECTATION_EXT),5,4,8,11,14,17,20,25,27,31,34,40,45,46;
                            real_le
                            (expectation p
                            (\x. real_mul (X n x) (indicator_fn A x)))
                            (expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn A x)))
                            ==> real_le
                                (expectation p
                                (stopped_process X tau n))
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)))) [59]
                            proof
                              assume real_le
                                     (expectation p
                                     (\x.
                                          real_mul (X n x)
                                          (indicator_fn A x)))
                                     (expectation p
                                     (\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn A x))) [60];
                              integrable p (\x. X (SUC n) x) /\
                              A IN prob_events p [61]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,25,27,31,34,40,45,60;
                              integrable p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn A x)) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,25,27,31,34,40,45,60,61;
                              integrable p (\x. X n x) /\
                              A IN prob_events p [63]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,25,27,31,34,40,45,60;
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x)) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,25,27,31,34,40,45,60,63;
                              integrable p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn A x)) /\
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x)) [65]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,62,64;
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x))
                              ==> integrable p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn A x))
                              ==> real_le
                                  (expectation p
                                  (stopped_process X tau n))
                                  (real_add
                                   (expectation p
                                   (stopped_process X tau n))
                                  (expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn A x)))) [66]
                              proof
                                assume integrable p
                                       (\x.
                                            real_mul (X n x)
                                            (indicator_fn A x)) [67];
                                assume integrable p
                                       (\x.
                                            real_mul (X (SUC n) x)
                                            (indicator_fn A x)) [68];
                                !x.
                                    real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn A x) =
                                    real_sub
                                    (real_mul (X (SUC n) x)
                                    (indicator_fn A x))
                                    (real_mul (X n x)
                                    (indicator_fn A x)) [69]
                                proof
                                  let x be A;
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)) =
                                (\x.
                                     real_sub
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                                     (real_mul (X n x)
                                     (indicator_fn A x))) [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,69;
                                expectation p
                                (\x.
                                     real_sub
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                                     (real_mul (X n x)
                                     (indicator_fn A x))) =
                                real_sub
                                (expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x))) [71]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [EXPECTATION_SUB]),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                                expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)) =
                                real_sub
                                (expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x))) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =\n       (\\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)")
  SUBST1_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,70,71;
                                real_le
                                (expectation p
                                (stopped_process X tau n))
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (real_sub
                                 (expectation p
                                 (\x.
                                      real_mul (X (SUC n) x)
                                      (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x))))) [73]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =\n      expectation p (\\x. X (SUC n) x * indicator_fn A x) -\n      expectation p (\\x. X n x * indicator_fn A x)")
  SUBST1_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,72,73;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\\\n                 integrable p (\\x. X n x * indicator_fn A x)")
  STRIP_ASSUME_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,65,66;
                            (A IN FF n
                             ==> real_le
                                 (expectation p
                                 (\x.
                                      real_mul (X n x)
                                      (indicator_fn A x)))
                                 (expectation p
                                 (\x.
                                      real_mul (X (SUC n) x)
                                      (indicator_fn A x))))
                            ==> real_le
                                (expectation p
                                (stopped_process X tau n))
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)))) [74]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,25,27,31,34,40,45,59;
                            real_le
                            (expectation p (stopped_process X tau n))
                            (real_add
                             (expectation p (stopped_process X tau n))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)))) [75]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "A:A->bool"]))),5,4,8,11,14,17,20,25,27,31,34,40,45,74;
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) =
                            real_add
                            (expectation p (stopped_process X tau n))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)))
                            ==> real_le
                                (expectation p
                                (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)))) [76]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,75;
                            (integrable p (stopped_process X tau n) /\
                             integrable p
                             (\x.
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn A x))
                             ==> expectation p
                                 (\x.
                                      real_add
                                      (stopped_process X tau n x)
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))) =
                                 real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                 (expectation p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))))
                            ==> real_le
                                (expectation p
                                (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)))) [77]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40,45,76;
                            real_le
                            (expectation p (stopped_process X tau n))
                            (expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)))) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x"]
        EXPECTATION_ADD))),5,4,8,11,14,17,20,25,27,31,34,40,45,77;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n      expectation p (\\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))")
  SUBST1_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,58,78;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,34,40,43,44;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,34,38,39;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN prob_events (p:A prob_space)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,32,33;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,29,30;
                  real_le (expectation p (stopped_process X tau n))
                  (expectation p (stopped_process X tau (SUC n))) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "A = {x:A | x IN prob_carrier p /\\ (tau:A->num) x > n}")),5,4,8,11,14,17,20,25,26;
                  real_le (expectation p (X 0))
                  (expectation p (stopped_process X tau n)) /\
                  real_le (expectation p (stopped_process X tau n))
                  (expectation p (stopped_process X tau (SUC n))) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,79;
                  ?y.
                      real_le (expectation p (X 0)) y /\
                      real_le y
                      (expectation p (stopped_process X tau (SUC n))) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")),5,4,8,11,14,17,20,25,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,8,11,14,17,20,25,81;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,20,23,24;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. a IN (FF:num->(A->bool)->bool) n\n    ==> expectation (p:A prob_space) (\\x. (X:num->A->real) n x * indicator_fn a x) <=\n        expectation p (\\x. X (SUC n) x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,14,17,18,19;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!k. integrable (p:A prob_space) ((X:num->A->real) k)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "adapted (p:A prob_space) FF (X:num->A->real)")
  ASSUME_TAC),5,4,8,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "filtration (p:A prob_space) FF") ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* --- Supermartingale optional stopping (general) --- *)

let SUPERMARTINGALE_OPTIONAL_STOPPING_LE = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    supermartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) <= expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:2516:4:SUPERMARTINGALE_OPTIONAL_STOPPING_LE:0", {miz|!(p :(A)prob_space) FF X tau N.
    supermartingale (p :(A)prob_space) FF X /\
    bounded_stopping_time (p :(A)prob_space) FF tau N
    ==> (!n.
             real_le
             (expectation (p :(A)prob_space) (stopped_process X tau n))
             (expectation (p :(A)prob_space) (X 0))) [1]
proof
  !FF N tau (p :(A)prob_space) X.
      supermartingale (p :(A)prob_space) FF X /\
      bounded_stopping_time (p :(A)prob_space) FF tau N
      ==> (!n.
               real_le
               (expectation (p :(A)prob_space)
               (stopped_process X tau n))
               (expectation (p :(A)prob_space) (X 0))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let N be num;
    let tau be A->num;
    let p be (A)prob_space;
    let X be num->A->real;
    bounded_stopping_time p FF tau N
    ==> supermartingale p FF X
    ==> (!n.
    real_le (expectation p (stopped_process X tau n))
    (expectation p (X 0))) [3]
    proof
      assume bounded_stopping_time p FF tau N [4];
      assume supermartingale p FF X [5];
      filtration p FF [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [supermartingale]),5,4;
      filtration p FF
      ==> (!n.
               real_le (expectation p (stopped_process X tau n))
               (expectation p (X 0))) [7]
      proof
        assume filtration p FF [8];
        adapted p FF X [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [supermartingale]),5,4,8;
        adapted p FF X
        ==> (!n.
                 real_le (expectation p (stopped_process X tau n))
                 (expectation p (X 0))) [10]
        proof
          assume adapted p FF X [11];
          !k. integrable p (X k) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [supermartingale]),5,4,8,11;
          (!k. integrable p (X k))
          ==> (!n.
                   real_le (expectation p (stopped_process X tau n))
                   (expectation p (X 0))) [13]
          proof
            assume !k. integrable p (X k) [14];
            stopping_time p FF tau [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [bounded_stopping_time]),5,4,8,11,14;
            stopping_time p FF tau
            ==> (!n.
                     real_le (expectation p (stopped_process X tau n))
                     (expectation p (X 0))) [16]
            proof
              assume stopping_time p FF tau [17];
              !n a.
                  a IN FF n
                  ==> real_le
                      (expectation p
                      (\x. real_mul (X (SUC n) x) (indicator_fn a x)))
                      (expectation p
                      (\x. real_mul (X n x) (indicator_fn a x))) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [supermartingale]),5,4,8,11,14,17;
              (!n a.
                   a IN FF n
                   ==> real_le
                       (expectation p
                       (\x. real_mul (X (SUC n) x) (indicator_fn a x)))
                       (expectation p
                       (\x. real_mul (X n x) (indicator_fn a x))))
              ==> (!n.
                       real_le
                       (expectation p (stopped_process X tau n))
                       (expectation p (X 0))) [19]
              proof
                assume !n a.
                           a IN FF n
                           ==> real_le
                               (expectation p
                               (\x.
                                    real_mul (X (SUC n) x)
                                    (indicator_fn a x)))
                               (expectation p
                               (\x.
                                    real_mul (X n x) (indicator_fn a x))) [20];
                stopped_process X tau 0 = X 0 [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [FUN_EQ_THM; STOPPED_PROCESS_ZERO]),5,4,8,11,14,17,20;
                real_le (expectation p (X 0)) (expectation p (X 0)) [22]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20;
                real_le (expectation p (stopped_process X tau 0))
                (expectation p (X 0)) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "stopped_process (X:num->A->real) (tau:A->num) 0 = X 0")
  SUBST1_TAC),5,4,8,11,14,17,20,21,22;
                !n.
                    real_le (expectation p (stopped_process X tau n))
                    (expectation p (X 0))
                    ==> real_le
                        (expectation p (stopped_process X tau (SUC n)))
                        (expectation p (X 0)) [24]
                proof
                  let n be num;
                  assume real_le
                         (expectation p (stopped_process X tau n))
                         (expectation p (X 0)) [25];
                  !A.
                      {x | x IN prob_carrier p /\ tau x > n} = A
                      ==> real_le
                          (expectation p
                          (stopped_process X tau (SUC n)))
                          (expectation p (stopped_process X tau n)) [26]
                  proof
                    let A be A->bool;
                    assume {x | x IN prob_carrier p /\ tau x > n} = A [27];
                    {x | x IN prob_carrier p /\ tau x > n} IN FF n [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF]),5,4,8,11,14,17,20,25,27;
                    A IN FF n [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,25,27,28;
                    A IN FF n
                    ==> real_le
                        (expectation p (stopped_process X tau (SUC n)))
                        (expectation p (stopped_process X tau n)) [30]
                    proof
                      assume A IN FF n [31];
                      A IN prob_events p [32]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [filtration; sub_sigma_algebra; SUBSET]),5,4,8,11,14,17,20,25,27,31;
                      A IN prob_events p
                      ==> real_le
                          (expectation p
                          (stopped_process X tau (SUC n)))
                          (expectation p (stopped_process X tau n)) [33]
                      proof
                        assume A IN prob_events p [34];
                        integrable p (\x. X (SUC n) x) /\
                        integrable p (\x. X n x) [35]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,20,25,27,31,34;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_SUB),5,4,8,11,14,17,20,25,27,31,34,35;
                        integrable p
                        (\x. real_sub (X (SUC n) x) (X n x)) /\
                        A IN prob_events p [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,36;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x)) [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,20,25,27,31,34,37;
                        integrable p
                        (\x.
                             real_mul (real_sub (X (SUC n) x) (X n x))
                             (indicator_fn A x))
                        ==> real_le
                            (expectation p
                            (stopped_process X tau (SUC n)))
                            (expectation p (stopped_process X tau n)) [39]
                        proof
                          assume integrable p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x)) [40];
                          adapted p FF X /\
                          filtration p FF /\
                          bounded_stopping_time p FF tau N /\
                          (!k. integrable p (X k)) [41]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40;
                          ?FF N.
                              adapted p FF X /\
                              filtration p FF /\
                              bounded_stopping_time p FF tau N /\
                              (!k. integrable p (X k)) [42]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "FF:num->(A->bool)->bool"; parse_term "N:num"]),5,4,8,11,14,17,20,25,27,31,34,40,41;
                          integrable p (stopped_process X tau n) [43]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS),5,4,8,11,14,17,20,25,27,31,34,40,42;
                          integrable p (stopped_process X tau n)
                          ==> real_le
                              (expectation p
                              (stopped_process X tau (SUC n)))
                              (expectation p (stopped_process X tau n)) [44]
                          proof
                            assume integrable p
                                   (stopped_process X tau n) [45];
                            !x.
                                x IN prob_carrier p
                                ==> stopped_process X tau (SUC n) x =
                                    (\x.
                                         real_add
                                         (stopped_process X tau n x)
                                         (real_mul
                                          (real_sub (X (SUC n) x)
                                          (X n x))
                                         (indicator_fn A x)))
                                    x [46]
                            proof
                              let x be A;
                              x IN prob_carrier p
                              ==> stopped_process X tau (SUC n) x =
                                  (\x.
                                       real_add
                                       (stopped_process X tau n x)
                                       (real_mul
                                        (real_sub (X (SUC n) x)
                                        (X n x))
                                       (indicator_fn A x)))
                                  x [47]
                              proof
                                assume x IN prob_carrier p [48];
                                tau x > n
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    real_sub (X (SUC n) x) (X n x)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if T
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [49]
                                proof
                                  assume tau x > n [50];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,50;
                                ~(tau x > n)
                                ==> real_sub
                                    (stopped_process X tau (SUC n) x)
                                    (stopped_process X tau n x) =
                                    (real_of_num 0)
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if F
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [51]
                                proof
                                  assume ~(tau x > n) [52];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,52;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [53]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,48,49,51;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (if x IN prob_carrier p /\
                                        tau x > n
                                     then (real_of_num 1)
                                     else (real_of_num 0))) [54]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40,45,48,53;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn
                                     {x | x IN prob_carrier p /\
                                          tau x > n}
                                    x)) [55]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [indicator_fn; IN_ELIM_THM]),5,4,8,11,14,17,20,25,27,31,34,40,45,48,54;
                                real_sub
                                (stopped_process X tau (SUC n) x)
                                (stopped_process X tau n x) =
                                (if tau x > n
                                 then real_sub (X (SUC n) x) (X n x)
                                 else (real_of_num 0))
                                ==> stopped_process X tau (SUC n) x =
                                    real_add
                                    (stopped_process X tau n x)
                                    (real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn A x)) [56]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "A"),5,4,8,11,14,17,20,25,27,31,34,40,45,48,55;
                                stopped_process X tau (SUC n) x =
                                real_add (stopped_process X tau n x)
                                (real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                (indicator_fn A x)) [57]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "(X:num->A->real)";
     parse_term "(tau:A->num)";
     parse_term "n:num";
     parse_term "x:A"] STOPPED_PROCESS_INCREMENT)),5,4,8,11,14,17,20,25,27,31,34,40,45,48,56;
                              qed
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,8,11,14,17,20,25,27,31,34,40,45,48,57;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC)),5,4,8,11,14,17,20,25,27,31,34,40,45,47;
                            expectation p
                            (stopped_process X tau (SUC n)) =
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) [58]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EXPECTATION_EXT),5,4,8,11,14,17,20,25,27,31,34,40,45,46;
                            real_le
                            (expectation p
                            (\x.
                                 real_mul (X (SUC n) x)
                                 (indicator_fn A x)))
                            (expectation p
                            (\x. real_mul (X n x) (indicator_fn A x)))
                            ==> real_le
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))))
                                (expectation p
                                (stopped_process X tau n)) [59]
                            proof
                              assume real_le
                                     (expectation p
                                     (\x.
                                          real_mul (X (SUC n) x)
                                          (indicator_fn A x)))
                                     (expectation p
                                     (\x.
                                          real_mul (X n x)
                                          (indicator_fn A x))) [60];
                              integrable p (\x. X (SUC n) x) /\
                              A IN prob_events p [61]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,25,27,31,34,40,45,60;
                              integrable p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn A x)) [62]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,25,27,31,34,40,45,60,61;
                              integrable p (\x. X n x) /\
                              A IN prob_events p [63]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),5,4,8,11,14,17,25,27,31,34,40,45,60;
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x)) [64]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN),5,4,8,11,14,17,25,27,31,34,40,45,60,63;
                              integrable p
                              (\x.
                                   real_mul (X (SUC n) x)
                                   (indicator_fn A x)) /\
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x)) [65]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,62,64;
                              integrable p
                              (\x. real_mul (X n x) (indicator_fn A x))
                              ==> integrable p
                                  (\x.
                                       real_mul (X (SUC n) x)
                                       (indicator_fn A x))
                              ==> real_le
                                  (real_add
                                   (expectation p
                                   (stopped_process X tau n))
                                  (expectation p
                                  (\x.
                                       real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                       (indicator_fn A x))))
                                  (expectation p
                                  (stopped_process X tau n)) [66]
                              proof
                                assume integrable p
                                       (\x.
                                            real_mul (X n x)
                                            (indicator_fn A x)) [67];
                                assume integrable p
                                       (\x.
                                            real_mul (X (SUC n) x)
                                            (indicator_fn A x)) [68];
                                !x.
                                    real_mul
                                    (real_sub (X (SUC n) x) (X n x))
                                    (indicator_fn A x) =
                                    real_sub
                                    (real_mul (X (SUC n) x)
                                    (indicator_fn A x))
                                    (real_mul (X n x)
                                    (indicator_fn A x)) [69]
                                proof
                                  let x be A;
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)) =
                                (\x.
                                     real_sub
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                                     (real_mul (X n x)
                                     (indicator_fn A x))) [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,69;
                                expectation p
                                (\x.
                                     real_sub
                                     (real_mul (X (SUC n) x)
                                     (indicator_fn A x))
                                     (real_mul (X n x)
                                     (indicator_fn A x))) =
                                real_sub
                                (expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x))) [71]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [EXPECTATION_SUB]),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                                expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x)) =
                                real_sub
                                (expectation p
                                (\x.
                                     real_mul (X (SUC n) x)
                                     (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x))) [72] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =\n       (\\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)")
  SUBST1_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,70,71;
                                real_le
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (real_sub
                                 (expectation p
                                 (\x.
                                      real_mul (X (SUC n) x)
                                      (indicator_fn A x)))
                                (expectation p
                                (\x.
                                     real_mul (X n x)
                                     (indicator_fn A x)))))
                                (expectation p
                                (stopped_process X tau n)) [73]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67;
                              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =\n      expectation p (\\x. X (SUC n) x * indicator_fn A x) -\n      expectation p (\\x. X n x * indicator_fn A x)")
  SUBST1_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,68,67,72,73;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\\\n                 integrable p (\\x. X n x * indicator_fn A x)")
  STRIP_ASSUME_TAC),5,4,8,11,14,17,25,27,31,34,40,45,60,65,66;
                            (A IN FF n
                             ==> real_le
                                 (expectation p
                                 (\x.
                                      real_mul (X (SUC n) x)
                                      (indicator_fn A x)))
                                 (expectation p
                                 (\x.
                                      real_mul (X n x)
                                      (indicator_fn A x))))
                            ==> real_le
                                (real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                (expectation p
                                (\x.
                                     real_mul
                                     (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))))
                                (expectation p
                                (stopped_process X tau n)) [74]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,25,27,31,34,40,45,59;
                            real_le
                            (real_add
                             (expectation p (stopped_process X tau n))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))))
                            (expectation p (stopped_process X tau n)) [75]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "A:A->bool"]))),5,4,8,11,14,17,20,25,27,31,34,40,45,74;
                            expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))) =
                            real_add
                            (expectation p (stopped_process X tau n))
                            (expectation p
                            (\x.
                                 real_mul
                                 (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x)))
                            ==> real_le
                                (expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))))
                                (expectation p
                                (stopped_process X tau n)) [76]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,75;
                            (integrable p (stopped_process X tau n) /\
                             integrable p
                             (\x.
                                  real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                  (indicator_fn A x))
                             ==> expectation p
                                 (\x.
                                      real_add
                                      (stopped_process X tau n x)
                                      (real_mul
                                       (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))) =
                                 real_add
                                 (expectation p
                                 (stopped_process X tau n))
                                 (expectation p
                                 (\x.
                                      real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                      (indicator_fn A x))))
                            ==> real_le
                                (expectation p
                                (\x.
                                     real_add
                                     (stopped_process X tau n x)
                                     (real_mul
                                      (real_sub (X (SUC n) x) (X n x))
                                     (indicator_fn A x))))
                                (expectation p
                                (stopped_process X tau n)) [77]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,27,31,34,40,45,76;
                            real_le
                            (expectation p
                            (\x.
                                 real_add (stopped_process X tau n x)
                                 (real_mul
                                  (real_sub (X (SUC n) x) (X n x))
                                 (indicator_fn A x))))
                            (expectation p (stopped_process X tau n)) [78] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (BETA_RULE
     (ISPECL
        [parse_term "p:A prob_space";
        parse_term "stopped_process (X:num->A->real) (tau:A->num) n";
        parse_term
          "\\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x"]
        EXPECTATION_ADD))),5,4,8,11,14,17,20,25,27,31,34,40,45,77;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =\n      expectation p (\\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))")
  SUBST1_TAC),5,4,8,11,14,17,20,25,27,31,34,40,45,58,78;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,34,40,43,44;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "integrable (p:A prob_space) (\\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,34,38,39;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN prob_events (p:A prob_space)")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,31,32,33;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(A:A->bool) IN (FF:num->(A->bool)->bool) n")
  ASSUME_TAC),5,4,8,11,14,17,20,25,27,29,30;
                  real_le
                  (expectation p (stopped_process X tau (SUC n)))
                  (expectation p (stopped_process X tau n)) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term "A = {x:A | x IN prob_carrier p /\\ (tau:A->num) x > n}")),5,4,8,11,14,17,20,25,26;
                  real_le
                  (expectation p (stopped_process X tau (SUC n)))
                  (expectation p (stopped_process X tau n)) /\
                  real_le (expectation p (stopped_process X tau n))
                  (expectation p (X 0)) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,8,11,14,17,20,25,79;
                  ?y.
                      real_le
                      (expectation p (stopped_process X tau (SUC n)))
                      y /\
                      real_le y (expectation p (X 0)) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)")),5,4,8,11,14,17,20,25,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,4,8,11,14,17,20,25,81;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,8,11,14,17,20,23,24;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. a IN (FF:num->(A->bool)->bool) n\n    ==> expectation (p:A prob_space) (\\x. (X:num->A->real) (SUC n) x * indicator_fn a x) <=\n        expectation p (\\x. X n x * indicator_fn a x)")
  ASSUME_TAC),5,4,8,11,14,17,18,19;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "stopping_time (p:A prob_space) FF (tau:A->num)")
  ASSUME_TAC),5,4,8,11,14,15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!k. integrable (p:A prob_space) ((X:num->A->real) k)")
  ASSUME_TAC),5,4,8,11,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "adapted (p:A prob_space) FF (X:num->A->real)")
  ASSUME_TAC),5,4,8,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "filtration (p:A prob_space) FF") ASSUME_TAC),5,4,6,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* --- Bridge: simple_submartingale => submartingale optional stopping --- *)

let SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (X 0) <= expectation p (stopped_process X tau n)`,
  ("@binding:Probability/martingales.ml:2586:4:SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL:0", {miz|!(p:(A)prob_space) FF X tau N. (simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
==> (forall n.
         expectation p (X 0) <= expectation p (stopped_process X tau n)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  let N be num;
  assume simple_submartingale p FF X /\ bounded_stopping_time p FF tau N [hyp];
  let n be num;
  submartingale p FF X [sufficient3] by MATCH_MP_TAC SIMPLE_IMP_SUBMARTINGALE, hyp;
  submartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists FF N. submartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient] by MAP_EVERY EXISTS_TAC
    [`FF:num->(A->bool)->bool`; `N:num`], hyp, sufficient2;
qed by MATCH_MP_TAC
  (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP]
     SUBMARTINGALE_OPTIONAL_STOPPING_GE), sufficient;
|miz}));;

(* --- Bridge: simple_supermartingale => supermartingale optional stopping --- *)

let SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL = Miz3_inline.prove
 (`!p:A prob_space FF X tau N.
    simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) <= expectation p (X 0)`,
  ("@binding:Probability/martingales.ml:2599:4:SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL:0", {miz|!(p:(A)prob_space) FF X tau N. (simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
==> (forall n.
         expectation p (stopped_process X tau n) <= expectation p (X 0)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  let tau be A->num;
  let N be num;
  assume simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N [hyp];
  let n be num;
  supermartingale p FF X [sufficient3] by MATCH_MP_TAC SIMPLE_IMP_SUPERMARTINGALE, hyp;
  supermartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  exists FF N. supermartingale p FF X /\ bounded_stopping_time p FF tau N [sufficient] by MAP_EVERY EXISTS_TAC
    [`FF:num->(A->bool)->bool`; `N:num`], hyp, sufficient2;
qed by MATCH_MP_TAC
  (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP]
     SUPERMARTINGALE_OPTIONAL_STOPPING_LE), sufficient;
|miz}));;

(* ================================================================== *)
(* Conditional expectation tower property                             *)
(* ================================================================== *)

(* Multi-step simple_martingale property: for a IN FF m and m <= n,
   E[X_n * 1_a] = E[X_m * 1_a]. This is the integral form of
   E[X_n | FF_m] = X_m (a.e.). *)

let MARTINGALE_TOWER = Miz3_inline.prove
 (`!p:A prob_space FF X. martingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:2618:4:MARTINGALE_TOWER:0", {miz|!(p :(A)prob_space) FF X.
    martingale (p :(A)prob_space) FF X
    ==> (!m n a.
             m <= n /\ a IN FF m
             ==> expectation (p :(A)prob_space)
                 (\x. real_mul (X n x) (indicator_fn a x)) =
                 expectation (p :(A)prob_space)
                 (\x. real_mul (X m x) (indicator_fn a x))) [1]
proof
  !FF (p :(A)prob_space) X.
      martingale (p :(A)prob_space) FF X
      ==> (!m n a.
               m <= n /\ a IN FF m
               ==> expectation (p :(A)prob_space)
                   (\x. real_mul (X n x) (indicator_fn a x)) =
                   expectation (p :(A)prob_space)
                   (\x. real_mul (X m x) (indicator_fn a x))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    (!n a.
    a IN FF n
    ==> expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
    expectation p (\x. real_mul (X n x) (indicator_fn a x)))
    ==> (!n. integrable p (X n))
    ==> adapted p FF X
    ==> filtration p FF
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
       expectation p (\x. real_mul (X m x) (indicator_fn a x))) [3]
    proof
      assume !n a.
                 a IN FF n
                 ==> expectation p
                     (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                     expectation p
                     (\x. real_mul (X n x) (indicator_fn a x)) [4];
      assume !n. integrable p (X n) [5];
      assume adapted p FF X [6];
      assume filtration p FF [7];
      !n m a.
          m <= n /\ a IN FF m
          ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
              expectation p (\x. real_mul (X m x) (indicator_fn a x)) [8]
      proof
        let n m be num;
        let a be A->bool;
        a IN FF m
        ==> m <= n
        ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
            expectation p (\x. real_mul (X m x) (indicator_fn a x)) [9]
        proof
          assume a IN FF m [10];
          assume m <= n [11];
          n = m + n - m [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,11,10;
          ?k. n = m + k [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - m:num")),7,6,5,4,11,10,12;
          !k.
              a IN FF m
              ==> m <= m + k
              ==> expectation p
                  (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
                  expectation p
                  (\x. real_mul (X m x) (indicator_fn a x)) [14]
          proof
            let k be num;
            assume a IN FF m [15];
            assume m <= m + k [16];
            expectation p
            (\x. real_mul (X (m + 0) x) (indicator_fn a x)) =
            expectation p (\x. real_mul (X m x) (indicator_fn a x)) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,15;
            !k.
                expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
                expectation p (\x. real_mul (X m x) (indicator_fn a x))
                ==> expectation p
                    (\x. real_mul (X (m + SUC k) x) (indicator_fn a x)) =
                    expectation p
                    (\x. real_mul (X m x) (indicator_fn a x)) [18]
            proof
              let k be num;
              assume expectation p
                     (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
                     expectation p
                     (\x. real_mul (X m x) (indicator_fn a x)) [19];
              FF m SUBSET FF (m + k) ==> a IN FF m ==> a IN FF (m + k) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),6,5,4,19;
              (m <= m + k ==> FF m SUBSET FF (m + k))
              ==> a IN FF m
              ==> a IN FF (m + k) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),6,5,4,19,20;
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "m + k:num"]))),6,5,4,19,21;
              (!n. sub_sigma_algebra p (FF n)) /\
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6,5,4,19,22;
              filtration p FF ==> a IN FF m ==> a IN FF (m + k) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [filtration]),6,5,4,19,23;
              a IN FF m ==> a IN FF (m + k) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),7,6,5,4,19,24;
              a IN FF (m + k) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) m")),7,6,5,4,15,19,25;
              a IN FF (m + k)
              ==> expectation p
                  (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)) =
                  expectation p
                  (\x. real_mul (X m x) (indicator_fn a x)) [27]
              proof
                assume a IN FF (m + k) [28];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,15,19,28;
              expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)) =
              expectation p (\x. real_mul (X m x) (indicator_fn a x)) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)")
  ASSUME_TAC),7,6,5,4,15,19,26,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,15,19,29;
            !k.
                expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
                expectation p (\x. real_mul (X m x) (indicator_fn a x)) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,15,17,18;
            expectation p
            (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
            expectation p (\x. real_mul (X m x) (indicator_fn a x)) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),7,6,5,4,15,30;
            m <= m + k
            ==> expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)) =
                expectation p (\x. real_mul (X m x) (indicator_fn a x)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,4,15,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= m + k")),7,6,5,4,16,15,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC)),7,6,5,4,11,10,13,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),7,6,5,4,8;
    filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!n a.
    a IN FF n
    ==> expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
    expectation p (\x. real_mul (X n x) (indicator_fn a x)))
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
       expectation p (\x. real_mul (X m x) (indicator_fn a x))) [33]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [martingale]),33;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Multi-step simple_submartingale property *)

let SUBMARTINGALE_TOWER = Miz3_inline.prove
 (`!p:A prob_space FF X. submartingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X m x * indicator_fn a x) <=
          expectation p (\x. X n x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:2642:4:SUBMARTINGALE_TOWER:0", {miz|!(p :(A)prob_space) FF X.
    submartingale (p :(A)prob_space) FF X
    ==> (!m n a.
             m <= n /\ a IN FF m
             ==> real_le
                 (expectation (p :(A)prob_space)
                 (\x. real_mul (X m x) (indicator_fn a x)))
                 (expectation (p :(A)prob_space)
                 (\x. real_mul (X n x) (indicator_fn a x)))) [1]
proof
  !FF (p :(A)prob_space) X.
      submartingale (p :(A)prob_space) FF X
      ==> (!m n a.
               m <= n /\ a IN FF m
               ==> real_le
                   (expectation (p :(A)prob_space)
                   (\x. real_mul (X m x) (indicator_fn a x)))
                   (expectation (p :(A)prob_space)
                   (\x. real_mul (X n x) (indicator_fn a x)))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    (!n a.
    a IN FF n
    ==> real_le (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
    (expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x))))
    ==> (!n. integrable p (X n))
    ==> adapted p FF X
    ==> filtration p FF
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> real_le
       (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
       (expectation p (\x. real_mul (X n x) (indicator_fn a x)))) [3]
    proof
      assume !n a.
                 a IN FF n
                 ==> real_le
                     (expectation p
                     (\x. real_mul (X n x) (indicator_fn a x)))
                     (expectation p
                     (\x. real_mul (X (SUC n) x) (indicator_fn a x))) [4];
      assume !n. integrable p (X n) [5];
      assume adapted p FF X [6];
      assume filtration p FF [7];
      !m n a.
          m <= n /\ a IN FF m
          ==> real_le
              (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
              (expectation p (\x. real_mul (X n x) (indicator_fn a x))) [8]
      proof
        let m n be num;
        let a be A->bool;
        a IN FF m
        ==> m <= n
        ==> real_le
            (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
            (expectation p (\x. real_mul (X n x) (indicator_fn a x))) [9]
        proof
          assume a IN FF m [10];
          assume m <= n [11];
          n = m + n - m [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,11,10;
          ?k. n = m + k [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - m:num")),7,6,5,4,11,10,12;
          !k.
              a IN FF m
              ==> m <= m + k
              ==> real_le
                  (expectation p
                  (\x. real_mul (X m x) (indicator_fn a x)))
                  (expectation p
                  (\x. real_mul (X (m + k) x) (indicator_fn a x))) [14]
          proof
            let k be num;
            assume a IN FF m [15];
            assume m <= m + k [16];
            real_le
            (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
            (expectation p
            (\x. real_mul (X (m + 0) x) (indicator_fn a x))) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),7,6,5,4,15;
            !k.
                real_le
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                ==> real_le
                    (expectation p
                    (\x. real_mul (X m x) (indicator_fn a x)))
                    (expectation p
                    (\x. real_mul (X (m + SUC k) x) (indicator_fn a x))) [18]
            proof
              let k be num;
              assume real_le
                     (expectation p
                     (\x. real_mul (X m x) (indicator_fn a x)))
                     (expectation p
                     (\x. real_mul (X (m + k) x) (indicator_fn a x))) [19];
              FF m SUBSET FF (m + k) ==> a IN FF m ==> a IN FF (m + k) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),6,5,4,19;
              (m <= m + k ==> FF m SUBSET FF (m + k))
              ==> a IN FF m
              ==> a IN FF (m + k) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),6,5,4,19,20;
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "m + k:num"]))),6,5,4,19,21;
              (!n. sub_sigma_algebra p (FF n)) /\
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6,5,4,19,22;
              filtration p FF ==> a IN FF m ==> a IN FF (m + k) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [filtration]),6,5,4,19,23;
              a IN FF m ==> a IN FF (m + k) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),7,6,5,4,19,24;
              a IN FF (m + k) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) m")),7,6,5,4,15,19,25;
              a IN FF (m + k)
              ==> real_le
                  (expectation p
                  (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                  (expectation p
                  (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x))) [27]
              proof
                assume a IN FF (m + k) [28];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,15,19,28;
              real_le
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)")
  ASSUME_TAC),7,6,5,4,15,19,26,27;
              real_le
              (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x))) /\
              real_le
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,15,19,29;
              ?y.
                  real_le
                  (expectation p
                  (\x. real_mul (X m x) (indicator_fn a x)))
                  y /\
                  real_le y
                  (expectation p
                  (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "expectation (p:A prob_space) (\\x. (X:num->A->real) (m + k) x * indicator_fn (a:A->bool) x)")),7,6,5,4,15,19,30;
              real_le
              (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,6,5,4,15,19,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,15,19,32;
            !k.
                real_le
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,15,17,18;
            real_le
            (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
            (expectation p
            (\x. real_mul (X (m + k) x) (indicator_fn a x))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),7,6,5,4,15,33;
            m <= m + k
            ==> real_le
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,4,15,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= m + k")),7,6,5,4,16,15,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC)),7,6,5,4,11,10,13,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),7,6,5,4,8;
    filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!n a.
    a IN FF n
    ==> real_le (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
    (expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x))))
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> real_le
       (expectation p (\x. real_mul (X m x) (indicator_fn a x)))
       (expectation p (\x. real_mul (X n x) (indicator_fn a x)))) [36]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [submartingale]),36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Multi-step simple_supermartingale property *)

let SUPERMARTINGALE_TOWER = Miz3_inline.prove
 (`!p:A prob_space FF X. supermartingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) <=
          expectation p (\x. X m x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:2669:4:SUPERMARTINGALE_TOWER:0", {miz|!(p :(A)prob_space) FF X.
    supermartingale (p :(A)prob_space) FF X
    ==> (!m n a.
             m <= n /\ a IN FF m
             ==> real_le
                 (expectation (p :(A)prob_space)
                 (\x. real_mul (X n x) (indicator_fn a x)))
                 (expectation (p :(A)prob_space)
                 (\x. real_mul (X m x) (indicator_fn a x)))) [1]
proof
  !FF (p :(A)prob_space) X.
      supermartingale (p :(A)prob_space) FF X
      ==> (!m n a.
               m <= n /\ a IN FF m
               ==> real_le
                   (expectation (p :(A)prob_space)
                   (\x. real_mul (X n x) (indicator_fn a x)))
                   (expectation (p :(A)prob_space)
                   (\x. real_mul (X m x) (indicator_fn a x)))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    (!n a.
    a IN FF n
    ==> real_le
    (expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)))
    (expectation p (\x. real_mul (X n x) (indicator_fn a x))))
    ==> (!n. integrable p (X n))
    ==> adapted p FF X
    ==> filtration p FF
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> real_le
       (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
       (expectation p (\x. real_mul (X m x) (indicator_fn a x)))) [3]
    proof
      assume !n a.
                 a IN FF n
                 ==> real_le
                     (expectation p
                     (\x. real_mul (X (SUC n) x) (indicator_fn a x)))
                     (expectation p
                     (\x. real_mul (X n x) (indicator_fn a x))) [4];
      assume !n. integrable p (X n) [5];
      assume adapted p FF X [6];
      assume filtration p FF [7];
      !n m a.
          m <= n /\ a IN FF m
          ==> real_le
              (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
              (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [8]
      proof
        let n m be num;
        let a be A->bool;
        a IN FF m
        ==> m <= n
        ==> real_le
            (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
            (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [9]
        proof
          assume a IN FF m [10];
          assume m <= n [11];
          n = m + n - m [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),7,6,5,4,11,10;
          ?k. n = m + k [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - m:num")),7,6,5,4,11,10,12;
          !k.
              a IN FF m
              ==> m <= m + k
              ==> real_le
                  (expectation p
                  (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                  (expectation p
                  (\x. real_mul (X m x) (indicator_fn a x))) [14]
          proof
            let k be num;
            assume a IN FF m [15];
            assume m <= m + k [16];
            real_le
            (expectation p
            (\x. real_mul (X (m + 0) x) (indicator_fn a x)))
            (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [17]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL]),7,6,5,4,15;
            !k.
                real_le
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x)))
                ==> real_le
                    (expectation p
                    (\x. real_mul (X (m + SUC k) x) (indicator_fn a x)))
                    (expectation p
                    (\x. real_mul (X m x) (indicator_fn a x))) [18]
            proof
              let k be num;
              assume real_le
                     (expectation p
                     (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                     (expectation p
                     (\x. real_mul (X m x) (indicator_fn a x))) [19];
              FF m SUBSET FF (m + k) ==> a IN FF m ==> a IN FF (m + k) [20]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),6,5,4,19;
              (m <= m + k ==> FF m SUBSET FF (m + k))
              ==> a IN FF m
              ==> a IN FF (m + k) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),6,5,4,19,20;
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "m + k:num"]))),6,5,4,19,21;
              (!n. sub_sigma_algebra p (FF n)) /\
              (!m n. m <= n ==> FF m SUBSET FF n)
              ==> a IN FF m
              ==> a IN FF (m + k) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),6,5,4,19,22;
              filtration p FF ==> a IN FF m ==> a IN FF (m + k) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [filtration]),6,5,4,19,23;
              a IN FF m ==> a IN FF (m + k) [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "filtration (p:A prob_space) FF")),7,6,5,4,19,24;
              a IN FF (m + k) [26]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) m")),7,6,5,4,15,19,25;
              a IN FF (m + k)
              ==> real_le
                  (expectation p
                  (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)))
                  (expectation p
                  (\x. real_mul (X (m + k) x) (indicator_fn a x))) [27]
              proof
                assume a IN FF (m + k) [28];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),7,6,5,4,15,19,28;
              real_le
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)")
  ASSUME_TAC),7,6,5,4,15,19,26,27;
              real_le
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)))
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x))) /\
              real_le
              (expectation p
              (\x. real_mul (X (m + k) x) (indicator_fn a x)))
              (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,15,19,29;
              ?y.
                  real_le
                  (expectation p
                  (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)))
                  y /\
                  real_le y
                  (expectation p
                  (\x. real_mul (X m x) (indicator_fn a x))) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "expectation (p:A prob_space) (\\x. (X:num->A->real) (m + k) x * indicator_fn (a:A->bool) x)")),7,6,5,4,15,19,30;
              real_le
              (expectation p
              (\x. real_mul (X (SUC (m + k)) x) (indicator_fn a x)))
              (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,6,5,4,15,19,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),7,6,5,4,15,19,32;
            !k.
                real_le
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),7,6,5,4,15,17,18;
            real_le
            (expectation p
            (\x. real_mul (X (m + k) x) (indicator_fn a x)))
            (expectation p (\x. real_mul (X m x) (indicator_fn a x))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "k:num"), (parse_term "k:num"))),7,6,5,4,15,33;
            m <= m + k
            ==> real_le
                (expectation p
                (\x. real_mul (X (m + k) x) (indicator_fn a x)))
                (expectation p
                (\x. real_mul (X m x) (indicator_fn a x))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),7,6,5,4,15,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "m:num <= m + k")),7,6,5,4,16,15,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC)),7,6,5,4,11,10,13,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),7,6,5,4,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT GEN_TAC),7,6,5,4,8;
    filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!n a.
    a IN FF n
    ==> real_le
    (expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)))
    (expectation p (\x. real_mul (X n x) (indicator_fn a x))))
    ==> (!m n a.
    m <= n /\ a IN FF m
    ==> real_le
       (expectation p (\x. real_mul (X n x) (indicator_fn a x)))
       (expectation p (\x. real_mul (X m x) (indicator_fn a x)))) [36]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [supermartingale]),36;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* Tower property without m <= n restriction *)

let MARTINGALE_TOWER_EQ = Miz3_inline.prove
 (`!p:A prob_space FF X. martingale p FF X
    ==> !m n a. a IN FF (MIN m n)
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x)`,
  ("@binding:Probability/martingales.ml:2696:4:MARTINGALE_TOWER_EQ:0", {miz|!(p:(A)prob_space) FF X. (martingale p FF X
==> (forall m n a.
         a IN FF (MIN m n)
         ==> expectation p (\x. X n x * indicator_fn a x) =
             expectation p (\x. X m x * indicator_fn a x)))
proof
  let p be (A)prob_space;
  let FF be num->(A->bool)->bool;
  let X be num->A->real;
  assume martingale p FF X [hyp];
  let m n be num;
  let a be A->bool;
  assume a IN FF (MIN m n) [hyp2];
  forall m n a.
      m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x) [fact] by MATCH_MP MARTINGALE_TOWER, hyp;
  now [first]
    assume m <= n [hyp3];
    thus expectation p (\x. X n x * indicator_fn a x) =
    expectation p (\x. X m x * indicator_fn a x)
    proof
      MIN m n = m [first2] by ASM_ARITH_TAC, hyp3;
      now [second]
        assume a IN FF m [hyp4];
        thus expectation p (\x. X n x * indicator_fn a x) =
        expectation p (\x. X m x * indicator_fn a x)
        proof
          m <= n /\ a IN FF m
          ==> expectation p (\x. X n x * indicator_fn a x) =
              expectation p (\x. X m x * indicator_fn a x) [fact2] by SPECL [`m:num`; `n:num`; `a:A->bool`], fact;
          (m <= n /\ a IN FF m
           ==> expectation p (\x. X n x * indicator_fn a x) =
               expectation p (\x. X m x * indicator_fn a x))
          ==> expectation p (\x. X n x * indicator_fn a x) =
              expectation p (\x. X m x * indicator_fn a x) [sufficient] by hyp4, hyp3 from ASM_REWRITE_TAC [];
        qed by MATCH_MP_TAC, sufficient, fact2;
      end;
    qed by SUBGOAL_THEN `MIN m n = m` SUBST_ALL_TAC, hyp, hyp2, fact, hyp3, first2, second;
  end;
  now [second2]
    assume n <= m [hyp5];
    thus expectation p (\x. X n x * indicator_fn a x) =
    expectation p (\x. X m x * indicator_fn a x)
    proof
      MIN m n = n [first3] by ASM_ARITH_TAC, hyp5;
      now [second3]
        assume a IN FF n [hyp6];
        thus expectation p (\x. X n x * indicator_fn a x) =
        expectation p (\x. X m x * indicator_fn a x)
        proof
          n <= m /\ a IN FF n
          ==> expectation p (\x. X m x * indicator_fn a x) =
              expectation p (\x. X n x * indicator_fn a x) [fact3] by SPECL [`n:num`; `m:num`; `a:A->bool`], fact;
          (n <= m /\ a IN FF n
           ==> expectation p (\x. X m x * indicator_fn a x) =
               expectation p (\x. X n x * indicator_fn a x))
          ==> expectation p (\x. X m x * indicator_fn a x) =
              expectation p (\x. X n x * indicator_fn a x) [sufficient3] by hyp6, hyp5 from ASM_REWRITE_TAC [];
          expectation p (\x. X m x * indicator_fn a x) =
          expectation p (\x. X n x * indicator_fn a x) [sufficient2] by MATCH_MP_TAC, sufficient3, fact3;
        qed by CONV_TAC SYM_CONV, hyp, hyp6, fact, hyp5, sufficient2;
      end;
    qed by SUBGOAL_THEN `MIN m n = n` SUBST_ALL_TAC, hyp, hyp2, fact, hyp5, first3, second3;
  end;
qed by DISJ_CASES_TAC (SPECL [`m:num`; `n:num`] LE_CASES), hyp, hyp2, fact, first, second2;
|miz}));;

(* Characterization: martingale iff tower property holds *)

let MARTINGALE_CHARACTERIZATION = Miz3_inline.prove
 (`!p:A prob_space FF X.
    martingale p FF X <=>
    filtration p FF /\ adapted p FF X /\ (!n. integrable p (X n)) /\
    (!m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x))`,
  ("@binding:Probability/martingales.ml:2717:4:MARTINGALE_CHARACTERIZATION:0", {miz|!(p :(A)prob_space) FF X.
    martingale (p :(A)prob_space) FF X =
    (filtration (p :(A)prob_space) FF /\
     adapted (p :(A)prob_space) FF X /\
     (!n. integrable (p :(A)prob_space) (X n)) /\
     (!m n a.
          m <= n /\ a IN FF m
          ==> expectation (p :(A)prob_space)
              (\x. real_mul (X n x) (indicator_fn a x)) =
              expectation (p :(A)prob_space)
              (\x. real_mul (X m x) (indicator_fn a x)))) [1]
proof
  !FF (p :(A)prob_space) X.
      martingale (p :(A)prob_space) FF X =
      (filtration (p :(A)prob_space) FF /\
       adapted (p :(A)prob_space) FF X /\
       (!n. integrable (p :(A)prob_space) (X n)) /\
       (!m n a.
            m <= n /\ a IN FF m
            ==> expectation (p :(A)prob_space)
                (\x. real_mul (X n x) (indicator_fn a x)) =
                expectation (p :(A)prob_space)
                (\x. real_mul (X m x) (indicator_fn a x)))) [2]
  proof
    let FF be num->(A->bool)->bool;
    let p be (A)prob_space;
    let X be num->A->real;
    martingale p FF X
    ==> filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
       expectation p (\x. real_mul (X m x) (indicator_fn a x))) [3]
    proof
      assume martingale p FF X [4];
      (!n a.
           a IN FF n
           ==> expectation p
               (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
               expectation p (\x. real_mul (X n x) (indicator_fn a x)))
      ==> (!n. integrable p (X n))
      ==> adapted p FF X
      ==> filtration p FF
      ==> filtration p FF /\
          adapted p FF X /\
          (!n. integrable p (X n)) /\
          (!m n a.
               m <= n /\ a IN FF m
               ==> expectation p
                   (\x. real_mul (X n x) (indicator_fn a x)) =
                   expectation p
                   (\x. real_mul (X m x) (indicator_fn a x))) [5]
      proof
        assume !n a.
                   a IN FF n
                   ==> expectation p
                       (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
                       expectation p
                       (\x. real_mul (X n x) (indicator_fn a x)) [6];
        assume !n. integrable p (X n) [7];
        assume adapted p FF X [8];
        assume filtration p FF [9];
        !m n a.
            m <= n /\ a IN FF m
            ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
                expectation p (\x. real_mul (X m x) (indicator_fn a x)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MARTINGALE_TOWER),4,9,8,7,6,4;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,8,7,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (REWRITE_RULE [martingale]))),4,5;
    (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
    expectation p (\x. real_mul (X m x) (indicator_fn a x)))
    ==> (!n. integrable p (X n))
    ==> adapted p FF X
    ==> filtration p FF
    ==> filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!n a.
    a IN FF n
    ==> expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
       expectation p (\x. real_mul (X n x) (indicator_fn a x))) [11]
    proof
      assume !m n a.
                 m <= n /\ a IN FF m
                 ==> expectation p
                     (\x. real_mul (X n x) (indicator_fn a x)) =
                     expectation p
                     (\x. real_mul (X m x) (indicator_fn a x)) [12];
      assume !n. integrable p (X n) [13];
      assume adapted p FF X [14];
      assume filtration p FF [15];
      !n a.
          a IN FF n
          ==> expectation p
              (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
              expectation p (\x. real_mul (X n x) (indicator_fn a x)) [16]
      proof
        let n be num;
        let a be A->bool;
        assume a IN FF n [17];
        (n <= SUC n /\ a IN FF n
         ==> expectation p
             (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
             expectation p (\x. real_mul (X n x) (indicator_fn a x)))
        ==> expectation p
            (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
            expectation p (\x. real_mul (X n x) (indicator_fn a x)) [18]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LE; LE_REFL]),15,14,13,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL [parse_term "n:num"; parse_term "SUC n"; parse_term "a:A->bool"]))),15,14,13,12,17,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,14,13,12,16;
    filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
    expectation p (\x. real_mul (X m x) (indicator_fn a x)))
    ==> filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!n a.
    a IN FF n
    ==> expectation p (\x. real_mul (X (SUC n) x) (indicator_fn a x)) =
       expectation p (\x. real_mul (X n x) (indicator_fn a x))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),11;
    filtration p FF /\
    adapted p FF X /\
    (!n. integrable p (X n)) /\
    (!m n a.
    m <= n /\ a IN FF m
    ==> expectation p (\x. real_mul (X n x) (indicator_fn a x)) =
    expectation p (\x. real_mul (X m x) (indicator_fn a x)))
    ==> martingale p FF X [20]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [martingale]),19;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

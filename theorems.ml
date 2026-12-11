(* ========================================================================= *)
(* Additional theorems, mainly about quantifiers, and additional tactics.    *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*                 (c) Copyright, Marco Maggesi 2012                         *)
(* ========================================================================= *)

needs "simp.ml";;

(* ------------------------------------------------------------------------- *)
(* More stuff about equality.                                                *)
(* ------------------------------------------------------------------------- *)

let EQ_REFL = Miz3_inline.prove
 (`!x:A. x = x`,
  ("@binding:theorems.ml:17:4:EQ_REFL:0", {miz|!(x:A). (x:A) = (x:A) [1]
proof
  let x be A;
qed by REFL_TAC;
|miz}));;

let REFL_CLAUSE = Miz3_inline.prove
 (`!x:A. (x = x) <=> T`,
  ("@binding:theorems.ml:21:4:REFL_CLAUSE:0", {miz|!(x:A). ((x:A) = (x:A)) = (T:bool) [1]
proof
  let x be A;
qed by MATCH_ACCEPT_TAC (EQT_INTRO (SPEC_ALL EQ_REFL));
|miz}));;

let EQ_SYM = Miz3_inline.prove
 (`!(x:A) y. (x = y) ==> (y = x)`,
  ("@binding:theorems.ml:25:4:EQ_SYM:0", {miz|!(x:A) (y:A). (x:A) = (y:A) ==> (y:A) = (x:A) [1]
proof
  !(y:A) (x:A). (x:A) = (y:A) ==> (y:A) = (x:A) [2]
  proof
    let y x be A;
  qed by DISCH_THEN ((o) ACCEPT_TAC SYM);
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let EQ_SYM_EQ = Miz3_inline.prove
 (`!(x:A) y. (x = y) <=> (y = x)`,
  ("@binding:theorems.ml:29:4:EQ_SYM_EQ:0", {miz|!(x:A) (y:A). ((x:A) = (y:A)) = (y:A) = (x:A) [1]
proof
  !(y:A) (x:A). ((x:A) = (y:A)) = (y:A) = (x:A) [2]
  proof
    let y x be A;
    (x:A) = (y:A) ==> (y:A) = (x:A) [3] by MATCH_ACCEPT_TAC EQ_SYM;
    (y:A) = (x:A) ==> (x:A) = (y:A) [4] by MATCH_ACCEPT_TAC EQ_SYM;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let EQ_TRANS = Miz3_inline.prove
 (`!(x:A) y z. (x = y) /\ (y = z) ==> (x = z)`,
  ("@binding:theorems.ml:33:4:EQ_TRANS:0", {miz|!(x:A) (y:A) (z:A). (x:A) = (y:A) /\ (y:A) = (z:A) ==> (x:A) = (z:A) [1]
proof
  !(y:A) (x:A) (z:A). (y:A) = (z:A) ==> (x:A) = (y:A) ==> (x:A) = (z:A) [2]
  proof
    let y x z be A;
    assume (y:A) = (z:A) [3];
    assume (x:A) = (y:A) [4];
    (z:A) = (z:A) [5] by MIZ3_HOL_CONTEXT [""; ""] (REFL_TAC),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (PURE_ASM_REWRITE_TAC []),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The following is a common special case of ordered rewriting.              *)
(* ------------------------------------------------------------------------- *)

let AC acsuite = EQT_ELIM o PURE_REWRITE_CONV[acsuite; REFL_CLAUSE];;

(* ------------------------------------------------------------------------- *)
(* A couple of theorems about beta reduction.                                *)
(* ------------------------------------------------------------------------- *)

let BETA_THM = Miz3_inline.prove
 (`!(f:A->B) y. (\x. (f:A->B) x) y = f y`,
  ("@binding:theorems.ml:47:4:BETA_THM:0", {miz|!(f:A->B) (y:A). (\(x:A). (f:A->B) (x:A)) (y:A) = (f:A->B) (y:A) [1]
proof
  let f be A->B;
  let y be A;
  (f:A->B) (y:A) = (f:A->B) (y:A) [2] by REFL_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (BETA_TAC),2;
|miz}));;

let ABS_SIMP = Miz3_inline.prove
 (`!(t1:A) (t2:B). (\x. t1) t2 = t1`,
  ("@binding:theorems.ml:51:4:ABS_SIMP:0", {miz|!(t1:A) (t2:B). (\(x:B). (t1:A)) (t2:B) = (t1:A) [1]
proof
  !(t2:B) (t1:A). (\(x:B). (t1:A)) (t2:B) = (t1:A) [2]
  proof
    let t2 be B;
    let t1 be A;
  qed by REWRITE_TAC [BETA_THM; REFL_CLAUSE];
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A few "big name" intuitionistic tautologies.                              *)
(* ------------------------------------------------------------------------- *)

let CONJ_ASSOC = Miz3_inline.prove
 (`!t1 t2 t3. t1 /\ t2 /\ t3 <=> (t1 /\ t2) /\ t3`,
  ("@binding:theorems.ml:59:4:CONJ_ASSOC:0", {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t1:bool) /\ (t2:bool) /\ (t3:bool)) =
    (((t1:bool) /\ (t2:bool)) /\ (t3:bool)) [1] by ITAUT_TAC;
|miz}));;

let CONJ_SYM = Miz3_inline.prove
 (`!t1 t2. t1 /\ t2 <=> t2 /\ t1`,
  ("@binding:theorems.ml:63:4:CONJ_SYM:0", {miz|!(t1:bool) (t2:bool).
    ((t1:bool) /\ (t2:bool)) = ((t2:bool) /\ (t1:bool)) [1] by ITAUT_TAC;
|miz}));;

let CONJ_ACI = Miz3_inline.prove
 (`(p /\ q <=> q /\ p) /\
   ((p /\ q) /\ r <=> p /\ (q /\ r)) /\
   (p /\ (q /\ r) <=> q /\ (p /\ r)) /\
   (p /\ p <=> p) /\
   (p /\ (p /\ q) <=> p /\ q)`,
  ("@binding:theorems.ml:67:4:CONJ_ACI:0", {miz|parameter r p q be bool;
((p:bool) /\ (q:bool)) = ((q:bool) /\ (p:bool)) /\
(((p:bool) /\ (q:bool)) /\ (r:bool)) =
((p:bool) /\ (q:bool) /\ (r:bool)) /\
((p:bool) /\ (q:bool) /\ (r:bool)) = ((q:bool) /\ (p:bool) /\ (r:bool)) /\
((p:bool) /\ (p:bool)) = (p:bool) /\
((p:bool) /\ (p:bool) /\ (q:bool)) = ((p:bool) /\ (q:bool)) [1] by ITAUT_TAC;
|miz}));;

let DISJ_ASSOC = Miz3_inline.prove
 (`!t1 t2 t3. t1 \/ t2 \/ t3 <=> (t1 \/ t2) \/ t3`,
  ("@binding:theorems.ml:75:4:DISJ_ASSOC:0", {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t1:bool) \/ (t2:bool) \/ (t3:bool)) =
    (((t1:bool) \/ (t2:bool)) \/ (t3:bool)) [1] by ITAUT_TAC;
|miz}));;

let DISJ_SYM = Miz3_inline.prove
 (`!t1 t2. t1 \/ t2 <=> t2 \/ t1`,
  ("@binding:theorems.ml:79:4:DISJ_SYM:0", {miz|!(t1:bool) (t2:bool).
    ((t1:bool) \/ (t2:bool)) = ((t2:bool) \/ (t1:bool)) [1] by ITAUT_TAC;
|miz}));;

let DISJ_ACI = Miz3_inline.prove
 (`(p \/ q <=> q \/ p) /\
   ((p \/ q) \/ r <=> p \/ (q \/ r)) /\
   (p \/ (q \/ r) <=> q \/ (p \/ r)) /\
   (p \/ p <=> p) /\
   (p \/ (p \/ q) <=> p \/ q)`,
  ("@binding:theorems.ml:83:4:DISJ_ACI:0", {miz|parameter r p q be bool;
((p:bool) \/ (q:bool)) = ((q:bool) \/ (p:bool)) /\
(((p:bool) \/ (q:bool)) \/ (r:bool)) =
((p:bool) \/ (q:bool) \/ (r:bool)) /\
((p:bool) \/ (q:bool) \/ (r:bool)) = ((q:bool) \/ (p:bool) \/ (r:bool)) /\
((p:bool) \/ (p:bool)) = (p:bool) /\
((p:bool) \/ (p:bool) \/ (q:bool)) = ((p:bool) \/ (q:bool)) [1] by ITAUT_TAC;
|miz}));;

let IMP_CONJ = Miz3_inline.prove
 (`p /\ q ==> r <=> p ==> q ==> r`,
  ("@binding:theorems.ml:91:4:IMP_CONJ:0", {miz|parameter p q r be bool;
((p:bool) /\ (q:bool) ==> (r:bool)) =
((p:bool) ==> (q:bool) ==> (r:bool)) [1] by ITAUT_TAC;
|miz}));;

let IMP_IMP = (Miz3_inline.theorem "@binding:theorems.ml:95:4:IMP_IMP:0" {miz|parameter p q r be bool;
((p:bool) ==> (q:bool) ==> (r:bool)) =
((p:bool) /\ (q:bool) ==> (r:bool)) [1] by ACCEPT_TAC (GSYM IMP_CONJ);
|miz});;

let IMP_CONJ_ALT = Miz3_inline.prove
 (`p /\ q ==> r <=> q ==> p ==> r`,
  ("@binding:theorems.ml:97:4:IMP_CONJ_ALT:0", {miz|parameter q p r be bool;
((p:bool) /\ (q:bool) ==> (r:bool)) =
((q:bool) ==> (p:bool) ==> (r:bool)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A couple of "distribution" tautologies are useful.                        *)
(* ------------------------------------------------------------------------- *)

let LEFT_OR_DISTRIB = Miz3_inline.prove
 (`!p q r. p /\ (q \/ r) <=> p /\ q \/ p /\ r`,
  ("@binding:theorems.ml:105:4:LEFT_OR_DISTRIB:0", {miz|!(p:bool) (q:bool) (r:bool).
    ((p:bool) /\ ((q:bool) \/ (r:bool))) =
    ((p:bool) /\ (q:bool) \/ (p:bool) /\ (r:bool)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_OR_DISTRIB = Miz3_inline.prove
 (`!p q r. (p \/ q) /\ r <=> p /\ r \/ q /\ r`,
  ("@binding:theorems.ml:109:4:RIGHT_OR_DISTRIB:0", {miz|!(p:bool) (q:bool) (r:bool).
    (((p:bool) \/ (q:bool)) /\ (r:bool)) =
    ((p:bool) /\ (r:bool) \/ (q:bool) /\ (r:bool)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Degenerate cases of quantifiers.                                          *)
(* ------------------------------------------------------------------------- *)

let FORALL_SIMP = Miz3_inline.prove
 (`!t. (!x:A. t) = t`,
  ("@binding:theorems.ml:117:4:FORALL_SIMP:0", {miz|!(t:bool). (!(x:A). (t:bool)) = (t:bool) [1] by ITAUT_TAC;
|miz}));;

let EXISTS_SIMP = Miz3_inline.prove
 (`!t. (?x:A. t) = t`,
  ("@binding:theorems.ml:121:4:EXISTS_SIMP:0", {miz|!(t:bool). (?(x:A). (t:bool)) = (t:bool) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* I also use this a lot (as a prelude to congruence reasoning).             *)
(* ------------------------------------------------------------------------- *)

let EQ_IMP = (Miz3_inline.theorem "@binding:theorems.ml:129:4:EQ_IMP:0" {miz|parameter a b be bool;
(a:bool) = (b:bool) ==> (a:bool) ==> (b:bool) [1] by ACCEPT_TAC (ITAUT (parse_term "(a <=> b) ==> a ==> b"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* Start building up the basic rewrites; we add a few more later.            *)
(* ------------------------------------------------------------------------- *)

let EQ_CLAUSES = Miz3_inline.prove
 (`!t. ((T <=> t) <=> t) /\ ((t <=> T) <=> t) /\
       ((F <=> t) <=> ~t) /\ ((t <=> F) <=> ~t)`,
  ("@binding:theorems.ml:135:4:EQ_CLAUSES:0", {miz|!(t:bool).
    ((T:bool) = (t:bool)) = (t:bool) /\
    ((t:bool) = (T:bool)) = (t:bool) /\
    ((F:bool) = (t:bool)) = ~(t:bool) /\
    ((t:bool) = (F:bool)) = ~(t:bool) [1] by ITAUT_TAC;
|miz}));;

let NOT_CLAUSES_WEAK = Miz3_inline.prove
 (`(~T <=> F) /\ (~F <=> T)`,
  ("@binding:theorems.ml:140:4:NOT_CLAUSES_WEAK:0", {miz|~(T:bool) = (F:bool) /\ ~(F:bool) = (T:bool) [1] by ITAUT_TAC;
|miz}));;

let AND_CLAUSES = Miz3_inline.prove
 (`!t. (T /\ t <=> t) /\ (t /\ T <=> t) /\ (F /\ t <=> F) /\
       (t /\ F <=> F) /\ (t /\ t <=> t)`,
  ("@binding:theorems.ml:144:4:AND_CLAUSES:0", {miz|!(t:bool).
    ((T:bool) /\ (t:bool)) = (t:bool) /\
    ((t:bool) /\ (T:bool)) = (t:bool) /\
    ((F:bool) /\ (t:bool)) = (F:bool) /\
    ((t:bool) /\ (F:bool)) = (F:bool) /\
    ((t:bool) /\ (t:bool)) = (t:bool) [1] by ITAUT_TAC;
|miz}));;

let OR_CLAUSES = Miz3_inline.prove
 (`!t. (T \/ t <=> T) /\ (t \/ T <=> T) /\ (F \/ t <=> t) /\
       (t \/ F <=> t) /\ (t \/ t <=> t)`,
  ("@binding:theorems.ml:149:4:OR_CLAUSES:0", {miz|!(t:bool).
    ((T:bool) \/ (t:bool)) = (T:bool) /\
    ((t:bool) \/ (T:bool)) = (T:bool) /\
    ((F:bool) \/ (t:bool)) = (t:bool) /\
    ((t:bool) \/ (F:bool)) = (t:bool) /\
    ((t:bool) \/ (t:bool)) = (t:bool) [1] by ITAUT_TAC;
|miz}));;

let IMP_CLAUSES = Miz3_inline.prove
 (`!t. (T ==> t <=> t) /\ (t ==> T <=> T) /\ (F ==> t <=> T) /\
       (t ==> t <=> T) /\ (t ==> F <=> ~t)`,
  ("@binding:theorems.ml:154:4:IMP_CLAUSES:0", {miz|!(t:bool).
    ((T:bool) ==> (t:bool)) = (t:bool) /\
    ((t:bool) ==> (T:bool)) = (T:bool) /\
    ((F:bool) ==> (t:bool)) = (T:bool) /\
    ((t:bool) ==> (t:bool)) = (T:bool) /\
    ((t:bool) ==> (F:bool)) = ~(t:bool) [1] by ITAUT_TAC;
|miz}));;

extend_basic_rewrites
  [REFL_CLAUSE;
   EQ_CLAUSES;
   NOT_CLAUSES_WEAK;
   AND_CLAUSES;
   OR_CLAUSES;
   IMP_CLAUSES;
   FORALL_SIMP;
   EXISTS_SIMP;
   BETA_THM;
   let IMP_EQ_CLAUSE = Miz3_inline.prove
    (`((x = x) ==> p) <=> p`,
     ("@binding:theorems.ml:169:23:__miz3_local_5605:0", {miz|parameter x be ?851;
parameter p be bool;
x = x ==> p <=> p by REWRITE_TAC [EQT_INTRO (SPEC_ALL EQ_REFL); IMP_CLAUSES];
|miz})) in
   IMP_EQ_CLAUSE];;

extend_basic_congs
  [ITAUT `(p <=> p') ==> (p' ==> (q <=> q')) ==> (p ==> q <=> p' ==> q')`];;

(* ------------------------------------------------------------------------- *)
(* Rewrite rule for unique existence.                                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_UNIQUE_THM = Miz3_inline.prove
 (`!P. (?!x:A. P x) <=> (?x. P x) /\ (!x x'. P x /\ P x' ==> (x = x'))`,
  ("@binding:theorems.ml:181:4:EXISTS_UNIQUE_THM:0", {miz|!(P:A->bool).
    (?!(x:A). (P:A->bool) (x:A)) =
    ((?(x:A). (P:A->bool) (x:A)) /\
     (!(x:A) (x':A).
          (P:A->bool) (x:A) /\ (P:A->bool) (x':A) ==> (x:A) = (x':A))) [1]
proof
  let P be A->bool;
qed by REWRITE_TAC [EXISTS_UNIQUE_DEF];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial instances of existence.                                           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_REFL = Miz3_inline.prove
 (`!a:A. ?x. x = a`,
  ("@binding:theorems.ml:189:4:EXISTS_REFL:0", {miz|!(a:A). ?(x:A). (x:A) = (a:A) [1]
proof
  let a be A;
  (a:A) = (a:A) [2] by REFL_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "a:A")),2;
|miz}));;

let EXISTS_UNIQUE_REFL = Miz3_inline.prove
 (`!a:A. ?!x. x = a`,
  ("@binding:theorems.ml:193:4:EXISTS_UNIQUE_REFL:0", {miz|!(a:A). ?!(x:A). (x:A) = (a:A) [1]
proof
  let a be A;
  (a:A) = (a:A) [2] by REFL_TAC;
  ?(x:A). (x:A) = (a:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "a:A")),2;
  !(x:A) (x':A). (x':A) = (a:A) ==> (x:A) = (a:A) ==> (x:A) = (x':A) [4]
  proof
    let x x' be A;
    assume (x':A) = (a:A) [5];
    assume (x:A) = (a:A) [6];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),6,5;
  (?(x:A). (x:A) = (a:A)) /\
  (!(x:A) (x':A). (x:A) = (a:A) /\ (x':A) = (a:A) ==> (x:A) = (x':A)) [7]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ EQ_TAC STRIP_TAC)),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Unwinding.                                                                *)
(* ------------------------------------------------------------------------- *)

let UNWIND_THM1 = Miz3_inline.prove
 (`!P (a:A). (?x. a = x /\ P x) <=> P a`,
  ("@binding:theorems.ml:204:4:UNWIND_THM1:0", {miz|!(P:A->bool) (a:A).
    (?(x:A). (a:A) = (x:A) /\ (P:A->bool) (x:A)) = (P:A->bool) (a:A) [1]
proof
  let P be A->bool;
  let a be A;
  (?(x:A). (a:A) = (x:A) /\ (P:A->bool) (x:A)) ==> (P:A->bool) (a:A) [2]
    by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC));
  (P:A->bool) (a:A) ==> (?(x:A). (a:A) = (x:A) /\ (P:A->bool) (x:A)) [3]
  proof
    assume (P:A->bool) (a:A) [4];
    (a:A) = (a:A) [5] by MIZ3_HOL_CONTEXT [""] (REFL_TAC),4;
    (a:A) = (a:A) /\ (P:A->bool) (a:A) [6]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,5,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "a:A")),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let UNWIND_THM2 = Miz3_inline.prove
 (`!P (a:A). (?x. x = a /\ P x) <=> P a`,
  ("@binding:theorems.ml:212:4:UNWIND_THM2:0", {miz|!(P:A->bool) (a:A).
    (?(x:A). (x:A) = (a:A) /\ (P:A->bool) (x:A)) = (P:A->bool) (a:A) [1]
proof
  let P be A->bool;
  let a be A;
  (?(x:A). (a:A) = (x:A) /\ (P:A->bool) (x:A)) = (P:A->bool) (a:A) [2]
    by MATCH_ACCEPT_TAC UNWIND_THM1;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV))),2;
|miz}));;

let FORALL_UNWIND_THM2 = Miz3_inline.prove
 (`!P (a:A). (!x. x = a ==> P x) <=> P a`,
  ("@binding:theorems.ml:217:4:FORALL_UNWIND_THM2:0", {miz|!(P:A->bool) (a:A).
    (!(x:A). (x:A) = (a:A) ==> (P:A->bool) (x:A)) = (P:A->bool) (a:A) [1]
proof
  let P be A->bool;
  let a be A;
  ((a:A) = (a:A) ==> (P:A->bool) (a:A)) ==> (P:A->bool) (a:A) [2]
    by REWRITE_TAC [];
  (!(x:A). (x:A) = (a:A) ==> (P:A->bool) (x:A)) ==> (P:A->bool) (a:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),2;
  (P:A->bool) (a:A) ==> (!(x:A). (x:A) = (a:A) ==> (P:A->bool) (x:A)) [4]
  proof
    assume (P:A->bool) (a:A) [5];
    let x be A;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),5,5;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
|miz}));;

let FORALL_UNWIND_THM1 = Miz3_inline.prove
 (`!P (a:A). (!x. a = x ==> P x) <=> P a`,
  ("@binding:theorems.ml:224:4:FORALL_UNWIND_THM1:0", {miz|!(P:A->bool) (a:A).
    (!(x:A). (a:A) = (x:A) ==> (P:A->bool) (x:A)) = (P:A->bool) (a:A) [1]
proof
  let P be A->bool;
  let a be A;
  (!(x:A). (x:A) = (a:A) ==> (P:A->bool) (x:A)) = (P:A->bool) (a:A) [2]
    by MATCH_ACCEPT_TAC FORALL_UNWIND_THM2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Permuting quantifiers.                                                    *)
(* ------------------------------------------------------------------------- *)

let SWAP_FORALL_THM = Miz3_inline.prove
 (`!P:A->B->bool. (!x y. P x y) <=> (!y x. P x y)`,
  ("@binding:theorems.ml:233:4:SWAP_FORALL_THM:0", {miz|!(P:A->B->bool).
    (!(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) =
    (!(y:B) (x:A). (P:A->B->bool) (x:A) (y:B)) [1] by ITAUT_TAC;
|miz}));;

let SWAP_EXISTS_THM = Miz3_inline.prove
 (`!P:A->B->bool. (?x y. P x y) <=> (?y x. P x y)`,
  ("@binding:theorems.ml:237:4:SWAP_EXISTS_THM:0", {miz|!(P:A->B->bool).
    (?(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) =
    (?(y:B) (x:A). (P:A->B->bool) (x:A) (y:B)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Universal quantifier and conjunction.                                     *)
(* ------------------------------------------------------------------------- *)

let FORALL_AND_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x /\ Q x) <=> (!x. P x) /\ (!x. Q x)`,
  ("@binding:theorems.ml:245:4:FORALL_AND_THM:0", {miz|!(P:A->bool) (Q:A->bool).
    (!(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A)) =
    ((!(x:A). (P:A->bool) (x:A)) /\ (!(x:A). (Q:A->bool) (x:A))) [1] by ITAUT_TAC;
|miz}));;

let AND_FORALL_THM = Miz3_inline.prove
 (`!P Q. (!x. P x) /\ (!x. Q x) <=> (!x:A. P x /\ Q x)`,
  ("@binding:theorems.ml:249:4:AND_FORALL_THM:0", {miz|!(P:A->bool) (Q:A->bool).
    ((!(x:A). (P:A->bool) (x:A)) /\ (!(x:A). (Q:A->bool) (x:A))) =
    (!(x:A). (P:A->bool) (x:A) /\ (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

let LEFT_AND_FORALL_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x) /\ Q <=> (!x:A. P x /\ Q)`,
  ("@binding:theorems.ml:253:4:LEFT_AND_FORALL_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((!(x:A). (P:A->bool) (x:A)) /\ (Q:bool)) =
    (!(x:A). (P:A->bool) (x:A) /\ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_AND_FORALL_THM = Miz3_inline.prove
 (`!P Q. P /\ (!x:A. Q x) <=> (!x. P /\ Q x)`,
  ("@binding:theorems.ml:257:4:RIGHT_AND_FORALL_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) /\ (!(x:A). (Q:A->bool) (x:A))) =
    (!(x:A). (P:bool) /\ (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existential quantifier and disjunction.                                   *)
(* ------------------------------------------------------------------------- *)

let EXISTS_OR_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P x \/ Q x) <=> (?x. P x) \/ (?x. Q x)`,
  ("@binding:theorems.ml:265:4:EXISTS_OR_THM:0", {miz|!(P:A->bool) (Q:A->bool).
    (?(x:A). (P:A->bool) (x:A) \/ (Q:A->bool) (x:A)) =
    ((?(x:A). (P:A->bool) (x:A)) \/ (?(x:A). (Q:A->bool) (x:A))) [1] by ITAUT_TAC;
|miz}));;

let OR_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (?x. P x) \/ (?x. Q x) <=> (?x:A. P x \/ Q x)`,
  ("@binding:theorems.ml:269:4:OR_EXISTS_THM:0", {miz|!(P:A->bool) (Q:A->bool).
    ((?(x:A). (P:A->bool) (x:A)) \/ (?(x:A). (Q:A->bool) (x:A))) =
    (?(x:A). (P:A->bool) (x:A) \/ (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

let LEFT_OR_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (?x. P x) \/ Q <=> (?x:A. P x \/ Q)`,
  ("@binding:theorems.ml:273:4:LEFT_OR_EXISTS_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((?(x:A). (P:A->bool) (x:A)) \/ (Q:bool)) =
    (?(x:A). (P:A->bool) (x:A) \/ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_OR_EXISTS_THM = Miz3_inline.prove
 (`!P Q. P \/ (?x. Q x) <=> (?x:A. P \/ Q x)`,
  ("@binding:theorems.ml:277:4:RIGHT_OR_EXISTS_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) \/ (?(x:A). (Q:A->bool) (x:A))) =
    (?(x:A). (P:bool) \/ (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Existential quantifier and conjunction.                                   *)
(* ------------------------------------------------------------------------- *)

let LEFT_EXISTS_AND_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P x /\ Q) <=> (?x:A. P x) /\ Q`,
  ("@binding:theorems.ml:285:4:LEFT_EXISTS_AND_THM:0", {miz|!(P:A->bool) (Q:bool).
    (?(x:A). (P:A->bool) (x:A) /\ (Q:bool)) =
    ((?(x:A). (P:A->bool) (x:A)) /\ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_EXISTS_AND_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P /\ Q x) <=> P /\ (?x:A. Q x)`,
  ("@binding:theorems.ml:289:4:RIGHT_EXISTS_AND_THM:0", {miz|!(P:bool) (Q:A->bool).
    (?(x:A). (P:bool) /\ (Q:A->bool) (x:A)) =
    ((P:bool) /\ (?(x:A). (Q:A->bool) (x:A))) [1] by ITAUT_TAC;
|miz}));;

let TRIV_EXISTS_AND_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P /\ Q) <=> (?x:A. P) /\ (?x:A. Q)`,
  ("@binding:theorems.ml:293:4:TRIV_EXISTS_AND_THM:0", {miz|!(P:bool) (Q:bool).
    (?(x:A). (P:bool) /\ (Q:bool)) =
    ((?(x:A). (P:bool)) /\ (?(x:A). (Q:bool))) [1] by ITAUT_TAC;
|miz}));;

let LEFT_AND_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P x) /\ Q <=> (?x:A. P x /\ Q)`,
  ("@binding:theorems.ml:297:4:LEFT_AND_EXISTS_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((?(x:A). (P:A->bool) (x:A)) /\ (Q:bool)) =
    (?(x:A). (P:A->bool) (x:A) /\ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_AND_EXISTS_THM = Miz3_inline.prove
 (`!P Q. P /\ (?x:A. Q x) <=> (?x:A. P /\ Q x)`,
  ("@binding:theorems.ml:301:4:RIGHT_AND_EXISTS_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) /\ (?(x:A). (Q:A->bool) (x:A))) =
    (?(x:A). (P:bool) /\ (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

let TRIV_AND_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P) /\ (?x:A. Q) <=> (?x:A. P /\ Q)`,
  ("@binding:theorems.ml:305:4:TRIV_AND_EXISTS_THM:0", {miz|!(P:bool) (Q:bool).
    ((?(x:A). (P:bool)) /\ (?(x:A). (Q:bool))) =
    (?(x:A). (P:bool) /\ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Only trivial instances of universal quantifier and disjunction.           *)
(* ------------------------------------------------------------------------- *)

let TRIV_FORALL_OR_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P \/ Q) <=> (!x:A. P) \/ (!x:A. Q)`,
  ("@binding:theorems.ml:313:4:TRIV_FORALL_OR_THM:0", {miz|!(P:bool) (Q:bool).
    (!(x:A). (P:bool) \/ (Q:bool)) =
    ((!(x:A). (P:bool)) \/ (!(x:A). (Q:bool))) [1] by ITAUT_TAC;
|miz}));;

let TRIV_OR_FORALL_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P) \/ (!x:A. Q) <=> (!x:A. P \/ Q)`,
  ("@binding:theorems.ml:317:4:TRIV_OR_FORALL_THM:0", {miz|!(P:bool) (Q:bool).
    ((!(x:A). (P:bool)) \/ (!(x:A). (Q:bool))) =
    (!(x:A). (P:bool) \/ (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Implication and quantifiers.                                              *)
(* ------------------------------------------------------------------------- *)

let RIGHT_IMP_FORALL_THM = Miz3_inline.prove
 (`!P Q. (P ==> !x:A. Q x) <=> (!x. P ==> Q x)`,
  ("@binding:theorems.ml:325:4:RIGHT_IMP_FORALL_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) ==> (!(x:A). (Q:A->bool) (x:A))) =
    (!(x:A). (P:bool) ==> (Q:A->bool) (x:A)) [1] by ITAUT_TAC;
|miz}));;

let RIGHT_FORALL_IMP_THM = Miz3_inline.prove
 (`!P Q. (!x. P ==> Q x) <=> (P ==> !x:A. Q x)`,
  ("@binding:theorems.ml:329:4:RIGHT_FORALL_IMP_THM:0", {miz|!(P:bool) (Q:A->bool).
    (!(x:A). (P:bool) ==> (Q:A->bool) (x:A)) =
    ((P:bool) ==> (!(x:A). (Q:A->bool) (x:A))) [1] by ITAUT_TAC;
|miz}));;

let LEFT_IMP_EXISTS_THM = Miz3_inline.prove
 (`!P Q. ((?x:A. P x) ==> Q) <=> (!x. P x ==> Q)`,
  ("@binding:theorems.ml:333:4:LEFT_IMP_EXISTS_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((?(x:A). (P:A->bool) (x:A)) ==> (Q:bool)) =
    (!(x:A). (P:A->bool) (x:A) ==> (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let LEFT_FORALL_IMP_THM = Miz3_inline.prove
 (`!P Q. (!x. P x ==> Q) <=> ((?x:A. P x) ==> Q)`,
  ("@binding:theorems.ml:337:4:LEFT_FORALL_IMP_THM:0", {miz|!(P:A->bool) (Q:bool).
    (!(x:A). (P:A->bool) (x:A) ==> (Q:bool)) =
    ((?(x:A). (P:A->bool) (x:A)) ==> (Q:bool)) [1] by ITAUT_TAC;
|miz}));;

let TRIV_FORALL_IMP_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P ==> Q) <=> ((?x:A. P) ==> (!x:A. Q))`,
  ("@binding:theorems.ml:341:4:TRIV_FORALL_IMP_THM:0", {miz|!(P:bool) (Q:bool).
    (!(x:A). (P:bool) ==> (Q:bool)) =
    ((?(x:A). (P:bool)) ==> (!(x:A). (Q:bool))) [1] by ITAUT_TAC;
|miz}));;

let TRIV_EXISTS_IMP_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P ==> Q) <=> ((!x:A. P) ==> (?x:A. Q))`,
  ("@binding:theorems.ml:345:4:TRIV_EXISTS_IMP_THM:0", {miz|!(P:bool) (Q:bool).
    (?(x:A). (P:bool) ==> (Q:bool)) =
    ((!(x:A). (P:bool)) ==> (?(x:A). (Q:bool))) [1] by ITAUT_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Monotonicity theorems for logical operations w.r.t. implication.          *)
(* ------------------------------------------------------------------------- *)

let MONO_AND = (Miz3_inline.theorem "@binding:theorems.ml:353:4:MONO_AND:0" {miz|parameter A C B D be bool;
((A:bool) ==> (B:bool)) /\ ((C:bool) ==> (D:bool))
==> (A:bool) /\ (C:bool)
==> (B:bool) /\ (D:bool) [1] by ACCEPT_TAC (ITAUT (parse_term "(A ==> B) /\\ (C ==> D) ==> (A /\\ C ==> B /\\ D)"));
|miz});;

let MONO_OR = (Miz3_inline.theorem "@binding:theorems.ml:355:4:MONO_OR:0" {miz|parameter A C B D be bool;
((A:bool) ==> (B:bool)) /\ ((C:bool) ==> (D:bool))
==> (A:bool) \/ (C:bool)
==> (B:bool) \/ (D:bool) [1] by ACCEPT_TAC (ITAUT (parse_term "(A ==> B) /\\ (C ==> D) ==> (A \\/ C ==> B \\/ D)"));
|miz});;

let MONO_IMP = (Miz3_inline.theorem "@binding:theorems.ml:357:4:MONO_IMP:0" {miz|parameter A C B D be bool;
((B:bool) ==> (A:bool)) /\ ((C:bool) ==> (D:bool))
==> ((A:bool) ==> (C:bool))
==> (B:bool)
==> (D:bool) [1] by ACCEPT_TAC (ITAUT (parse_term "(B ==> A) /\\ (C ==> D) ==> ((A ==> C) ==> (B ==> D))"));
|miz});;

let MONO_NOT = (Miz3_inline.theorem "@binding:theorems.ml:359:4:MONO_NOT:0" {miz|parameter A B be bool;
((B:bool) ==> (A:bool)) ==> ~(A:bool) ==> ~(B:bool) [1] by ACCEPT_TAC (ITAUT (parse_term "(B ==> A) ==> (~A ==> ~B)"));
|miz});;

let MONO_FORALL = Miz3_inline.prove
 (`(!x:A. P x ==> Q x) ==> ((!x. P x) ==> (!x. Q x))`,
  ("@binding:theorems.ml:361:4:MONO_FORALL:0", {miz|parameter P Q be A->bool;
(!(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
==> (!(x:A). (P:A->bool) (x:A))
==> (!(x:A). (Q:A->bool) (x:A)) [1]
proof
  !(x:A).
      (!(x':A). (P:A->bool) (x':A))
      ==> (!(x':A). (P:A->bool) (x':A) ==> (Q:A->bool) (x':A))
      ==> (Q:A->bool) (x:A) [2]
  proof
    let x be A;
    assume !(x:A). (P:A->bool) (x:A) [3];
    assume !(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A) [4];
    (P:A->bool) (x:A) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let MONO_EXISTS = Miz3_inline.prove
 (`(!x:A. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))`,
  ("@binding:theorems.ml:366:4:MONO_EXISTS:0", {miz|parameter P Q be A->bool;
(!(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A))
==> (?(x:A). (P:A->bool) (x:A))
==> (?(x:A). (Q:A->bool) (x:A)) [1]
proof
  assume !(x:A). (P:A->bool) (x:A) ==> (Q:A->bool) (x:A) [2];
  !(x:A). (P:A->bool) (x:A) ==> (?(x':A). (Q:A->bool) (x':A)) [3]
  proof
    let x be A;
    assume (P:A->bool) (x:A) [4];
    (Q:A->bool) (x:A) [5]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "x:A")),2,4,5;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:A"))),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A generic "without loss of generality" lemma for symmetry.                *)
(* ------------------------------------------------------------------------- *)

let WLOG_RELATION = Miz3_inline.prove
 (`!R P. (!x y. P x y ==> P y x) /\
         (!x y. R x y \/ R y x) /\
         (!x y. R x y ==> P x y)
         ==> !x y:A. P x y`,
  ("@binding:theorems.ml:376:4:WLOG_RELATION:0", {miz|!(R:A->A->bool) (P:A->A->bool).
    (!(x:A) (y:A).
         (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)) /\
    (!(x:A) (y:A).
         (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
    ==> (!(x:A) (y:A). (P:A->A->bool) (x:A) (y:A)) [1]
proof
  let R P be A->A->bool;
  (!(x:A) (y:A).
       (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A))
  ==> (!(x:A) (y:A).
           (P:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A).
           (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A))
  ==> (!(x:A) (y:A). (P:A->A->bool) (x:A) (y:A)) [2]
  proof
    assume !(x:A) (y:A).
               (R:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (x:A) (y:A) [3];
    assume !(x:A) (y:A).
               (P:A->A->bool) (x:A) (y:A)
               ==> (P:A->A->bool) (y:A) (x:A) [4];
    !(x:A) (y:A).
        (R:A->A->bool) (x:A) (y:A) \/ (R:A->A->bool) (y:A) (x:A)
        ==> (P:A->A->bool) (x:A) (y:A) [5]
    proof
      let x y be A;
      (R:A->A->bool) (x:A) (y:A) ==> (P:A->A->bool) (x:A) (y:A) [6]
      proof
        assume (R:A->A->bool) (x:A) (y:A) [7];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,3,7;
      (R:A->A->bool) (y:A) (x:A) ==> (P:A->A->bool) (x:A) (y:A) [8]
      proof
        assume (R:A->A->bool) (y:A) (x:A) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,3,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,3,6,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),4,3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alternative versions of unique existence.                                 *)
(* ------------------------------------------------------------------------- *)

let EXISTS_UNIQUE_ALT = Miz3_inline.prove
 (`!P:A->bool. (?!x. P x) <=> (?x. !y. P y <=> (x = y))`,
  ("@binding:theorems.ml:390:4:EXISTS_UNIQUE_ALT:0", {miz|!(P:A->bool).
    (?!(x:A). (P:A->bool) (x:A)) =
    (?(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) [1]
proof
  let P be A->bool;
  !(x:A).
      (!(x':A) (x'':A).
           (P:A->bool) (x':A) /\ (P:A->bool) (x'':A)
           ==> (x':A) = (x'':A))
      ==> (P:A->bool) (x:A)
      ==> (?(x':A). !(y:A). (P:A->bool) (y:A) = (x':A) = (y:A)) [2]
  proof
    let x be A;
    assume !(x:A) (x':A).
               (P:A->bool) (x:A) /\ (P:A->bool) (x':A)
               ==> (x:A) = (x':A) [3];
    assume (P:A->bool) (x:A) [4];
    !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A) [5]
    proof
      let y be A;
      (P:A->bool) (y:A) ==> (x:A) = (y:A) [6]
      proof
        assume (P:A->bool) (y:A) [7];
        (P:A->bool) (x:A) /\ (P:A->bool) (y:A) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,7,8;
      (x:A) = (y:A) ==> (P:A->bool) (y:A) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,4;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,3,6,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "x:A")),4,3,5;
  (?(x:A). (P:A->bool) (x:A)) /\
  (!(x:A) (x':A).
       (P:A->bool) (x:A) /\ (P:A->bool) (x':A) ==> (x:A) = (x':A))
  ==> (?(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) [10]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "x:A")) ASSUME_TAC)),2;
  !(x:A).
      (!(y:A). (P:A->bool) (y:A) = (x:A) = (y:A))
      ==> (?(x':A). (P:A->bool) (x':A)) /\
          (!(x':A) (x'':A).
               (P:A->bool) (x':A) /\ (P:A->bool) (x'':A)
               ==> (x':A) = (x'':A)) [11]
  proof
    let x be A;
    assume !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A) [12];
    !(x':A) (x'':A).
        (x:A) = (x':A) /\ (x:A) = (x'':A) ==> (x':A) = (x'':A) [13]
    proof
      let x' x'' be A;
      (x:A) = (x:A) [14] by MIZ3_HOL_CONTEXT [""] (REFL_TAC),12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) SUBST1_TAC SYM))),12,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM EXISTS_REFL]),12,13;
  (?(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A))
  ==> (?(x:A). (P:A->bool) (x:A)) /\
      (!(x:A) (x':A).
           (P:A->bool) (x:A) /\ (P:A->bool) (x':A) ==> (x:A) = (x':A)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "x:A"))),11;
  ((?(x:A). (P:A->bool) (x:A)) /\
   (!(x:A) (x':A).
        (P:A->bool) (x:A) /\ (P:A->bool) (x':A) ==> (x:A) = (x':A))) =
  (?(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) [16]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),10,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),16;
|miz}));;

let EXISTS_UNIQUE = Miz3_inline.prove
 (`!P:A->bool. (?!x. P x) <=> (?x. P x /\ !y. P y ==> (y = x))`,
  ("@binding:theorems.ml:401:4:EXISTS_UNIQUE:0", {miz|!(P:A->bool).
    (?!(x:A). (P:A->bool) (x:A)) =
    (?(x:A).
         (P:A->bool) (x:A) /\
         (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [1]
proof
  let P be A->bool;
  !(x:A).
      (!(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) =
      ((P:A->bool) (x:A) /\
       (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [2]
  proof
    let x be A;
    ((!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A)) /\ (P:A->bool) (x:A)) =
    ((P:A->bool) (x:A) /\ (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [3]
      by REWRITE_TAC [CONJ_ACI];
    ((!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A)) /\
     (!(y:A). (y:A) = (x:A) ==> (P:A->bool) (x:A))) =
    ((P:A->bool) (x:A) /\
     (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),3;
    ((!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A)) /\
     (!(y:A). (y:A) = (x:A) ==> (P:A->bool) (y:A))) =
    ((P:A->bool) (x:A) /\
     (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),4;
    (!(y:A).
         ((P:A->bool) (y:A) ==> (y:A) = (x:A)) /\
         ((y:A) = (x:A) ==> (P:A->bool) (y:A))) =
    ((P:A->bool) (x:A) /\
     (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),5;
    (!(y:A).
         ((P:A->bool) (y:A) ==> (x:A) = (y:A)) /\
         ((x:A) = (y:A) ==> (P:A->bool) (y:A))) =
    ((P:A->bool) (x:A) /\
     (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [EQ_SYM_EQ]),6;
  qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV)
  [ITAUT (parse_term "(a <=> b) <=> (a ==> b) /\\ (b ==> a)")]),7;
  (\(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) =
  (\(x:A).
       (P:A->bool) (x:A) /\
       (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (ABS_TAC),2;
  (?(x:A). !(y:A). (P:A->bool) (y:A) = (x:A) = (y:A)) =
  (?(x:A).
       (P:A->bool) (x:A) /\
       (!(y:A). (P:A->bool) (y:A) ==> (y:A) = (x:A))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_ALT]),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* DESTRUCT_TAC, FIX_TAC, INTRO_TAC and HYP_TAC, giving more brief and       *)
(* elegant ways of naming introduced variables and assumptions (from Marco   *)
(* Maggesi).                                                                 *)
(* ------------------------------------------------------------------------- *)

let DESTRUCT_TAC,FIX_TAC,INTRO_TAC,HYP_TAC =
  (* ---------------------------------------------------------------------- *)
  (* Like GEN_TAC but fails instead of generating a primed variant when the *)
  (* variable occurs free in the context.                                   *)
  (* ---------------------------------------------------------------------- *)
  let (PURE_GEN_TAC: tactic) =
    fun (asl,w) ->
      try let x = fst(dest_forall w) in
          let avoids = itlist (union o thm_frees o snd) asl (frees w) in
          if mem x avoids then fail() else X_GEN_TAC x (asl,w)
      with Failure _ -> failwith "PURE_GEN_TAC"
  (* ---------------------------------------------------------------------- *)
  (* Like X_GEN_TAC but needs only the name of the variable, not the type.  *)
  (* ---------------------------------------------------------------------- *)
  and (NAME_GEN_TAC: string -> tactic) =
    fun s gl ->
      let ty = (snd o dest_var o fst o dest_forall o snd) gl  in
      X_GEN_TAC (mk_var(s,ty)) gl
  and OBTAIN_THEN v ttac th =
    let ty = (snd o dest_var o fst o dest_exists o concl) th in
    X_CHOOSE_THEN (mk_var(v,ty)) ttac th
  and CONJ_LIST_TAC = end_itlist (fun t1 t2 -> CONJ_TAC THENL [t1; t2])
  and NUM_DISJ_TAC n =
    if n <= 0 then failwith "NUM_DISJ_TAC" else
    REPLICATE_TAC (n-1) DISJ2_TAC THEN REPEAT DISJ1_TAC
  and NAME_PULL_FORALL_CONV =
    let SWAP_FORALL_CONV = REWR_CONV SWAP_FORALL_THM
    and AND_FORALL_CONV = GEN_REWRITE_CONV I [AND_FORALL_THM]
    and RIGHT_IMP_FORALL_CONV = GEN_REWRITE_CONV I [RIGHT_IMP_FORALL_THM] in
    fun s ->
      let rec PULL_FORALL tm =
          if is_forall tm then
            if name_of(fst(dest_forall tm)) = s then REFL tm else
              (BINDER_CONV PULL_FORALL THENC SWAP_FORALL_CONV) tm
          else if is_imp tm then
            (RAND_CONV PULL_FORALL THENC RIGHT_IMP_FORALL_CONV) tm
          else if is_conj tm then
            (BINOP_CONV PULL_FORALL THENC AND_FORALL_CONV) tm
          else
            fail () in
      PULL_FORALL in
  let pa_ident p = function
      Ident s::rest when p s -> s,rest
    | _ -> raise Noparse in
  let pa_label = pa_ident isalnum
  and pa_var = pa_ident isalpha in
  let fix_tac =
    let fix_var v = CONV_TAC (NAME_PULL_FORALL_CONV v) THEN PURE_GEN_TAC
    and fix_rename =
      function u,[v] -> CONV_TAC (NAME_PULL_FORALL_CONV v) THEN NAME_GEN_TAC u
             | u,_   -> NAME_GEN_TAC u in
    let vars =
      let pa_rename =
        let oname = possibly (a(Ident "/") ++ pa_var >> snd) in
        (a(Resword "[") ++ pa_var >> snd) ++ oname ++ a(Resword "]") >> fst in
      many ((pa_rename >> fix_rename) ||| (pa_var >> fix_var)) >> EVERY
    and star = possibly (a (Ident "*") >> K ()) in
    vars ++ star >> function tac,[] -> tac | tac,_ -> tac THEN REPEAT GEN_TAC
  and destruct_tac =
    let OBTAINL_THEN : string list -> thm_tactical =
      EVERY_TCL o map OBTAIN_THEN in
    let rec destruct inp = disj inp
    and disj inp =
      let DISJ_CASES_LIST = end_itlist DISJ_CASES_THEN2 in
      (listof conj (a(Resword "|")) "Disjunction" >> DISJ_CASES_LIST) inp
    and conj inp = (atleast 1 atom >> end_itlist CONJUNCTS_THEN2) inp
    and obtain inp =
      let obtain_prfx =
        let var_list = atleast 1 pa_var in
        (a(Ident "@") ++ var_list >> snd) ++ a(Resword ".") >> fst in
      (obtain_prfx ++ destruct >> uncurry OBTAINL_THEN) inp
    and atom inp =
      let label =
        function Ident "_"::res -> K ALL_TAC,res
               | Ident "+"::res -> MP_TAC,res
               | Ident s::res when isalnum s -> LABEL_TAC s,res
               | _ -> raise Noparse
      and paren =
        (a(Resword "(") ++ destruct >> snd) ++ a(Resword ")") >> fst in
      (obtain ||| label ||| paren) inp in
    destruct in
  let intro_tac =
    let number = function
        Ident s::rest ->
          (try check ((<=) 1) (int_of_string s), rest
           with Failure _ -> raise Noparse)
      | _ -> raise Noparse
    and pa_fix = a(Ident "!") ++ fix_tac >> snd
    and pa_dest = destruct_tac >> DISCH_THEN in
    let pa_prefix =
      elistof (pa_fix ||| pa_dest) (a(Resword ";")) "Prefix intro pattern" in
    let rec pa_intro toks =
      (pa_prefix ++ possibly pa_postfix >> uncurry (@) >> EVERY) toks
    and pa_postfix toks = (pa_conj ||| pa_disj) toks
    and pa_conj toks =
      let conjs =
        listof pa_intro (a(Ident "&")) "Intro pattern" >> CONJ_LIST_TAC in
      ((a(Resword "{") ++ conjs >> snd) ++ a(Resword "}") >> fst) toks
    and pa_disj toks =
      let disj = number >> NUM_DISJ_TAC in
      ((a(Ident "#") ++ disj >> snd) ++ pa_intro >> uncurry (THEN)) toks in
    pa_intro in
  let hyp_tac rule =
    let pa_action = function
        Resword ":" :: rest -> REMOVE_THEN,rest
      | Resword "->" :: rest -> USE_THEN,rest
      | _ -> raise Noparse in
    pa_label ++ possibly (pa_action ++ destruct_tac) >>
    (function
       | lbl,[action,tac] -> action lbl (tac o rule)
       | lbl,_ -> REMOVE_THEN lbl (LABEL_TAC lbl o rule)) in
  let DESTRUCT_TAC s =
    let tac,rest =
      (fix "Destruct pattern" destruct_tac o lex o explode) s in
    if rest=[] then tac else failwith "Garbage after destruct pattern"
  and INTRO_TAC s =
    let tac,rest =
      (fix "Introduction pattern" intro_tac o lex o explode) s in
    if rest=[] then tac else failwith "Garbage after intro pattern"
  and FIX_TAC s =
    let tac,rest = (fix_tac o lex o explode) s in
    if rest=[] then tac else failwith "FIX_TAC: invalid pattern"
  and HYP_TAC s rule =
    let tac,rest = (hyp_tac rule o lex o explode) s in
    if rest=[] then tac else failwith "HYP_TAC: invalid pattern" in
  DESTRUCT_TAC,FIX_TAC,INTRO_TAC,HYP_TAC;;

let CLAIM_TAC s tm = SUBGOAL_THEN tm (DESTRUCT_TAC s);;

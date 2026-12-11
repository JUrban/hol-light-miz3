

(* ------------------------------------------------------------------ *)
(*
   Topological Spaces, Metric Spaces,
   Connectedness, Totally bounded spaces, compactness,
   Hausdorff property, completeness, properties of Euclidean space,

   Author: Thomas Hales 2004

*)

(* ------------------------------------------------------------------ *)


(* prioritize_real (or num) *)

(* ------------------------------------------------------------------ *)
(* Logical Preliminaries *)
(* ------------------------------------------------------------------ *)


let Q_ELIM_THM = prove_by_refinement(
  `!P Q R . (?(u:B). (?(x:A). (u = P x) /\ (Q x)) /\ (R u)) <=>
    (?x. (Q x) /\ R( P x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:23:4:Q_ELIM_THM:0", {miz|!(P:A->B) (Q:A->bool) (R:B->bool). ((exists u. (exists x. u = P x /\ Q x) /\ R u) <=>
(exists x. Q x /\ R (P x)))
proof
  let P be A->B;
  let Q be A->bool;
  let R be B->bool;
qed by MESON_TAC [];
|miz}))]);;
  (* }}} *)

let Q_ELIM_THM' = prove_by_refinement(
  `!P Q R. (!(t:B). (?(x:A). P x /\ (t = Q x)) ==> R t) <=>
    (!x. P x ==> R (Q x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:33:4:Q_ELIM_THM':0", {miz|!(P:A->bool) (Q:A->B) (R:B->bool). ((forall t. (exists x. P x /\ t = Q x) ==> R t) <=>
(forall x. P x ==> R (Q x)))
proof
  let P be A->bool;
  let Q be A->B;
  let R be B->bool;
qed by MESON_TAC [];
|miz}))]);;
  (* }}} *)

let Q_ELIM_THM'' = prove_by_refinement(
  `!P Q R. (!(t:B). (?(x:A).  (t = Q x) /\ P x ) ==> R t) <=>
    (!x. P x ==> R (Q x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:43:4:Q_ELIM_THM'':0", {miz|!(P:A->bool) (Q:A->B) (R:B->bool). ((forall t. (exists x. t = Q x /\ P x) ==> R t) <=>
(forall x. P x ==> R (Q x)))
proof
  let P be A->bool;
  let Q be A->B;
  let R be B->bool;
qed by MESON_TAC [];
|miz}))]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Set Preliminaries *)
(* ------------------------------------------------------------------ *)

let DIFF_SUBSET = prove_by_refinement(
  `!X A (B:A->bool). A SUBSET (X DIFF B) <=>
         (A SUBSET X) /\ (A INTER B = EMPTY)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:58:4:DIFF_SUBSET:0", {miz|!(X:A->bool) (A:A->bool) (B:A->bool).
    ((A:A->bool) SUBSET (X:A->bool) DIFF (B:A->bool)) =
    ((A:A->bool) SUBSET (X:A->bool) /\
     (A:A->bool) INTER (B:A->bool) = {}) [1]
proof
  let X A B be A->bool;
  (!(x:A).
       (A:A->bool) (x:A) ==> (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A))
  ==> (!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
      {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {} [2]
  proof
    assume !(x:A).
               (A:A->bool) (x:A)
               ==> (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A) [3];
    !(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC []),3;
    !(x:A). {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} (x:A) = {} (x:A) [5]
    proof
      let x be A;
      ~((A:A->bool) (x:A) /\ (B:A->bool) (x:A)) [6]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC []),3;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [IN_ELIM_THM'; EMPTY]),3,6;
    {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {} [7]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MATCH_MP_TAC EQ_EXT),3,5;
    (!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
    {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {} [8]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (CONJ_TAC),3,4,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (LABEL_ALL_TAC),3,8;
  (!(x:A).
       (A:A->bool) (x:A)
       ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A))
  ==> (!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
      {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {} [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM']),2;
  (!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A))
  ==> {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {}
  ==> (!(x:A).
           (A:A->bool) (x:A)
           ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A)) [10]
  proof
    assume !(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A) [11];
    assume {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {} [12];
    !(x:A).
    (A:A->bool) (x:A)
    ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A) [13]
    proof
      let x be A;
      (A:A->bool) (x:A)
      ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A) [14]
      proof
        assume (A:A->bool) (x:A) [15];
        (X:A->bool) (x:A) [16]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),12,11,15;
        {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} (x:A) =
        {} (x:A)
        ==> ~(B:A->bool) (x:A) [17]
        proof
          assume {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} (x:A) =
                 {} (x:A) [18];
          ~((A:A->bool) (x:A) /\ (B:A->bool) (x:A))
          ==> ~(B:A->bool) (x:A) [19]
          proof
            assume ~((A:A->bool) (x:A) /\ (B:A->bool) (x:A)) [20];
            ~(B:A->bool) (x:A) [21]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-1"] (ASM_MESON_TAC []),11,15,20;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),11,15,20,21;
          ~(B:A->bool) (x:A) [22]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"] 1 (USE 1 (REWRITE_RULE [IN_ELIM_THM'; EMPTY])),11,15,18,19;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; ""] 1 (LABEL_ALL_TAC),11,15,18,22;
        ~(B:A->bool) (x:A) [23]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (USE 1 (fun t -> AP_THM t (parse_term "x:A"))),12,11,15,17;
        (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A) [24]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (CONJ_TAC),12,11,15,16,23;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWRITE_TAC [IN_ELIM_THM']),12,11,15,24;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_ALL_TAC),12,11,14;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (GEN_TAC),12,11,13;
  (!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
  {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {}
  ==> (!(x:A).
           (A:A->bool) (x:A)
           ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),10;
  (!(x:A).
       (A:A->bool) (x:A)
       ==> {(x:A) | (X:A->bool) (x:A) /\ ~(B:A->bool) (x:A)} (x:A)) =
  ((!(x:A). (A:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
   {(x:A) | (A:A->bool) (x:A) /\ (B:A->bool) (x:A)} = {}) [26]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,25;
qed
  by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [SUBSET; DIFF; INTER; IN]),26;
|miz}))]);;
  (* }}} *)

let SUBSET_INTERS = prove_by_refinement(
  `!X (A:A->bool). A SUBSET (INTERS X) <=> (!x. X x ==> (A SUBSET x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:86:4:SUBSET_INTERS:0", {miz|!(X:(A->bool)->bool) A. (A SUBSET INTERS X <=> (forall x. X x ==> A SUBSET x))
proof
  let X be (A->bool)->bool;
  let A be A->bool;
  (forall x. x IN A ==> (forall u. u IN X ==> x IN u)) <=>
  (forall x. X x ==> (forall x'. x' IN A ==> x' IN x)) [sufficient2] by MESON_TAC [IN];
  (forall x. x IN A ==> x IN {x | forall u. u IN X ==> x IN u}) <=>
  (forall x. X x ==> (forall x'. x' IN A ==> x' IN x)) [sufficient] by REWRITE_TAC [IN_ELIM_THM'], sufficient2;
qed by REWRITE_TAC [SUBSET; INTERS], sufficient;
|miz}))]);;
  (* }}} *)

let EQ_EMPTY = prove_by_refinement(
  `!P. ({(x:A) | P x} = {}) <=> (!x. ~P x)`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  EQ_TAC;
  DISCH_TAC;
  (USE 0 (fun t-> AP_THM t `x:A`));
  USE 0 (REWRITE_RULE[IN_ELIM_THM';EMPTY]);
  USE 0 (GEN_ALL);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM';EMPTY];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

let DIFF_INTER = prove_by_refinement(
  `!A B (C:A->bool). ((A DIFF B) INTER C = EMPTY) <=>
         ((A INTER C) SUBSET B)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[DIFF;INTER;SUBSET;IN_ELIM_THM'];
  REWRITE_TAC[IN;EQ_EMPTY];
  MESON_TAC[];
  ]);;
  (* }}} *)

let SUB_IMP_INTER = prove_by_refinement(
  `!A B (C:A->bool). ((A SUBSET B) ==> (A INTER C) SUBSET B) /\
        ((A SUBSET B) ==> (C INTER A) SUBSET B)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:127:4:SUB_IMP_INTER:0", {miz|!(A:A->bool) B C. ((A SUBSET B ==> A INTER C SUBSET B) /\
(A SUBSET B ==> C INTER A SUBSET B))
proof
  let A B C be A->bool;
  A SUBSET B ==> A INTER C SUBSET B [first]
  proof
    (forall x. A x ==> B x) ==> (forall x. A x /\ C x ==> B x) [sufficient] by MESON_TAC [];
  qed by REWRITE_TAC [INTER; SUBSET; IN; IN_ELIM_THM'], sufficient;
  (A SUBSET B ==> A INTER C SUBSET B)
  ==> A SUBSET B
  ==> C INTER A SUBSET B [second] by MESON_TAC [INTER_COMM];
qed by SUBCONJ_TAC, first, second;
|miz}))]);;
  (* }}} *)

let SUBSET_UNIONS_INSERT = prove_by_refinement(
  `!(A:A->bool) B C. A SUBSET (UNIONS (B INSERT C)) <=>
           (A DIFF B) SUBSET (UNIONS C)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:140:4:SUBSET_UNIONS_INSERT:0", {miz|!(A:A->bool) (B:A->bool) (C:(A->bool)->bool). (A SUBSET UNIONS (B INSERT C) <=> A DIFF B SUBSET UNIONS C)
proof
  let A B be A->bool;
  let C be (A->bool)->bool;
qed by SET_TAC [UNIONS; SUBSET; INSERT];
|miz}))]);;
  (* }}} *)

let UNIONS_DELETE2 = prove_by_refinement(
  `!(A:A->bool) B C. (A SUBSET (UNIONS B)) /\ (A INTER C = EMPTY) ==>
                (A SUBSET (UNIONS (B DELETE (C))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:150:4:UNIONS_DELETE2:0", {miz|!(A:A->bool) (B:(A->bool)->bool) (C:A->bool).
    (A:A->bool) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool) /\
    (A:A->bool) INTER (C:A->bool) = {}
    ==> (A:A->bool) SUBSET
        (UNIONS:((A->bool)->bool)->A->bool)
        ((B:(A->bool)->bool) DELETE (C:A->bool)) [1]
proof
  !(A:A->bool) (C:A->bool) (B:(A->bool)->bool).
      (A:A->bool) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool)
      ==> (A:A->bool) INTER (C:A->bool) = {}
      ==> (A:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool)
          ((B:(A->bool)->bool) DELETE (C:A->bool)) [2]
  proof
    let A C be A->bool;
    let B be (A->bool)->bool;
    assume (A:A->bool) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool) [3];
    assume (A:A->bool) INTER (C:A->bool) = {} [4];
    (A:A->bool) SUBSET
    (UNIONS:((A->bool)->bool)->A->bool)
    ((B:(A->bool)->bool) DELETE (C:A->bool)) [5]
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM SET_TAC [SUBSET; UNIONS; INTER; EMPTY; DELETE]),4,3;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)


(* this generalizes to arbitrary cardinalities *)
let finite_subset = prove_by_refinement(
  `!A (f:A->B) B. (B SUBSET (IMAGE f A)) /\ (FINITE B) ==>
     (?C. (C SUBSET A) /\ (FINITE C) /\ (B = IMAGE f C))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  USE 0 (REWRITE_RULE[SUBSET;IN_IMAGE]);
  USE 0 (CONV_RULE NAME_CONFLICT_CONV);
  USE 0 (CONV_RULE (quant_left_CONV "x'"));
  USE 0 (CONV_RULE (quant_left_CONV "x'"));
  CHO 0;
  TYPE_THEN `IMAGE x' B` EXISTS_TAC ;
  SUBCONJ_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE];
  NAME_CONFLICT_TAC;
  GEN_TAC;
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  CONJ_TAC;
  ASM_MESON_TAC[ FINITE_IMAGE];
  MATCH_MP_TAC  SUBSET_ANTISYM;
  CONJ_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE];
  GEN_TAC;
  TYPE_THEN `x` (USE 0 o SPEC);
  ASM_MESON_TAC[];
  REWRITE_TAC[SUBSET;IN_IMAGE];
  NAME_CONFLICT_TAC;
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  ASM_REWRITE_TAC[];
  AND 3;
  CHO 3;
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

let inters_singleton = prove_by_refinement(
  `!(A:A->bool). INTERS {A} = A`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:199:4:inters_singleton:0", {miz|!(A:A->bool). (INTERS {A} = A)
proof
  forall A.
      {x | forall (u :A->bool). (u :A->bool) = A ==> x IN (u :A->bool)} =
      A [sufficient2]
  proof
    let A be A->bool;
    forall x. {x | forall u. u = A ==> x IN u} x <=> A x [sufficient3]
    proof
      let x be A;
      (forall u. u = A ==> x IN u) <=> A x [sufficient4] by ASM_MESON_TAC [IN];
    qed by REWRITE_TAC [IN_ELIM_THM'], sufficient4;
  qed by MATCH_MP_TAC EQ_EXT, sufficient3;
  forall A.
      {x | forall (u :A->bool).
               (u :A->bool) IN {y | y IN {} \/ y = A}
               ==> x IN (u :A->bool)} =
      A [sufficient] by REWRITE_TAC [IN_ELIM_THM'; NOT_IN_EMPTY], sufficient2;
qed by REWRITE_TAC [INSERT; INTERS], sufficient;
|miz}))]);;
  (* }}} *)

let delete_empty = prove_by_refinement(
  `!(A:A->bool) x. (A DELETE x = EMPTY) <=> (~(A = EMPTY) ==> (A = {x}))`,
  (* {{{ proof *)

  [
  REWRITE_TAC[DELETE];
  DISCH_ALL_TAC;
  EQ_TAC;
  DISCH_ALL_TAC;
  USE 1 (fun t-> AP_THM t `u:A`);
  USE 1 (REWRITE_RULE[IN_ELIM_THM';EMPTY]);
  REWRITE_TAC[EMPTY;INSERT;IN];
  USE 0 (REWRITE_RULE[EMPTY_EXISTS]);
  USE 1 (GEN `u:A`);
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  ASM_MESON_TAC[IN];
  DISCH_ALL_TAC;
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM';EMPTY];
  USE 0 (REWRITE_RULE[EMPTY_EXISTS]);
  USE 0 (REWRITE_RULE[EMPTY;INSERT;IN]);
  REWRITE_TAC[IN];
  USE 0 (CONV_RULE (quant_left_CONV "u"));
  USE 0 (SPEC `x':A`);
  MATCH_MP_TAC  (TAUT `(a ==> b) ==> ~(a /\ ~b)`);
  DISCH_ALL_TAC;
  REWR 0;
  UND  1;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[IN_ELIM_THM'];
  ]);;

  (* }}} *)

let inters_subset = prove_by_refinement(
  `!A (B:(A->bool)->bool). A SUBSET B ==> INTERS B SUBSET INTERS A`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:250:4:inters_subset:0", {miz|!(A:(A->bool)->bool) B. (A SUBSET B ==> INTERS B SUBSET INTERS A)
proof
  let A B be (A->bool)->bool;
  assume A SUBSET B [hyp];
  forall x.
      (forall u. u IN B ==> x IN u) ==> (forall u. u IN A ==> x IN u) [sufficient] by ASM_MESON_TAC [SUBSET; IN], hyp;
qed by REWRITE_TAC [INTERS; SUBSET; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let delete_inters = prove_by_refinement(
  `!V (u:A->bool). V u ==> (INTERS V = (INTERS (V DELETE u)) INTER u)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:260:4:delete_inters:0", {miz|!(V:(A->bool)->bool) (u:A->bool).
    (V:(A->bool)->bool) (u:A->bool)
    ==> (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) =
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
        (u:A->bool) [1]
proof
  let V be (A->bool)->bool;
  let u be A->bool;
  assume (V:(A->bool)->bool) (u:A->bool) [2];
  (V:(A->bool)->bool) DELETE (u:A->bool) SUBSET (V:(A->bool)->bool) [3]
    by MIZ3_HOL_CONTEXT ["Z-0"] (REWRITE_TAC [DELETE_SUBSET]),2;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) [4]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MATCH_MP_TAC inters_subset),2,3;
  (u:A->bool) IN (V:(A->bool)->bool)
  ==> (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
      (u:A->bool) [5]
  proof
    assume (u:A->bool) IN (V:(A->bool)->bool) [6];
    (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
    (u:A->bool)
    ==> (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
        (u:A->bool) [7]
    proof
      assume (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
             (u:A->bool) [8];
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),8,8;
    (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
    (u:A->bool) [9]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP INTERS_SUBSET)),6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),6,9;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (u:A->bool) [10]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (ONCE_REWRITE_RULE [GSYM IN])),2,5;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) /\
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (u:A->bool) [11] by MIZ3_HOL_BRANCHES ["Z-0"] 2 (CONJ_TAC),2,4,10;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) [12]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [SUBSET_INTER]),2,11;
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) SUBSET
  (u:A->bool) [13]
    by MIZ3_HOL_CONTEXT ["Z-0"] (REWRITE_TAC [INTER_SUBSET]),2;
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) SUBSET
  (u:A->bool)
  ==> (!(x:A->bool).
           (V:(A->bool)->bool) (x:A->bool)
           ==> (INTERS:((A->bool)->bool)->A->bool)
               ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
               (u:A->bool) SUBSET
               (x:A->bool)) [14]
  proof
    assume (INTERS:((A->bool)->bool)->A->bool)
           ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
           (u:A->bool) SUBSET
           (u:A->bool) [15];
    !(x:A->bool).
        (V:(A->bool)->bool) (x:A->bool)
        ==> (INTERS:((A->bool)->bool)->A->bool)
            ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
            (u:A->bool) SUBSET
            (x:A->bool) [16]
    proof
      let x be A->bool;
      assume (V:(A->bool)->bool) (x:A->bool) [17];
      (x:A->bool) = (u:A->bool)
      ==> (INTERS:((A->bool)->bool)->A->bool)
          ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
          (u:A->bool) SUBSET
          (x:A->bool) [18]
      proof
        assume (x:A->bool) = (u:A->bool) [19];
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
        (u:A->bool) SUBSET
        (x:A->bool) [20]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_MESON_TAC []),2,15,17,19;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),2,15,17,19,20;
      ~((x:A->bool) = (u:A->bool))
      ==> (INTERS:((A->bool)->bool)->A->bool)
          ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
          (u:A->bool) SUBSET
          (x:A->bool) [21]
      proof
        assume ~((x:A->bool) = (u:A->bool)) [22];
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
        (u:A->bool) SUBSET
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) [23]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (REWRITE_TAC [INTER_SUBSET]),2,15,17,22;
        (x:A->bool) IN (V:(A->bool)->bool) DELETE (u:A->bool) [24]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_REWRITE_TAC [IN; DELETE; IN_ELIM_THM']),2,15,17,22;
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) SUBSET
        (x:A->bool) [25]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (MATCH_MP_TAC INTERS_SUBSET),2,15,17,22,24;
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) SUBSET
        (x:A->bool)
        ==> (INTERS:((A->bool)->bool)->A->bool)
            ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
            (u:A->bool) SUBSET
            (INTERS:((A->bool)->bool)->A->bool)
            ((V:(A->bool)->bool) DELETE (u:A->bool))
        ==> (INTERS:((A->bool)->bool)->A->bool)
            ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
            (u:A->bool) SUBSET
            (x:A->bool) [26]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_MESON_TAC [SUBSET_TRANS]),2,15,17,22;
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
        (u:A->bool) SUBSET
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool))
        ==> (INTERS:((A->bool)->bool)->A->bool)
            ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
            (u:A->bool) SUBSET
            (x:A->bool) [27]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 2 (TYPE_THEN (parse_term "INTERS (V DELETE u) SUBSET x") SUBGOAL_TAC),2,15,17,22,25,26;
        (INTERS:((A->bool)->bool)->A->bool)
        ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
        (u:A->bool) SUBSET
        (x:A->bool) [28] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 2 (TYPE_THEN
  (parse_term "INTERS (V DELETE u) INTER u SUBSET INTERS (V DELETE u) ")
  SUBGOAL_TAC),2,15,17,22,23,27;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),2,15,17,22,28;
      (INTERS:((A->bool)->bool)->A->bool)
      ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
      (u:A->bool) SUBSET
      (x:A->bool) [29]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 2 (TYPE_THEN (parse_term "x = u") ASM_CASES_TAC),2,15,17,18,21;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (!EVERY_STEP_TAC),2,15,17,29;
  qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),2,15,16;
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) SUBSET
  (u:A->bool)
  ==> (INTERS:((A->bool)->bool)->A->bool)
      ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
      (u:A->bool) SUBSET
      (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) [30]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [SUBSET_INTERS]),2,14;
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) [31]
    by MIZ3_HOL_BRANCHES ["Z-0"] 2 (TYPE_THEN (parse_term "INTERS (V DELETE u) INTER u SUBSET u") SUBGOAL_TAC),2,13,30;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) /\
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) SUBSET
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) [32]
    by MIZ3_HOL_BRANCHES ["Z-0"] 2 (CONJ_TAC),2,12,31;
  (INTERS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) =
  (INTERS:((A->bool)->bool)->A->bool)
  ((V:(A->bool)->bool) DELETE (u:A->bool)) INTER
  (u:A->bool) [33]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MATCH_MP_TAC SUBSET_ANTISYM),2,32;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,33;
|miz}))]);;
  (* }}} *)

let EQ_EMPTY = prove_by_refinement(
  `!(A:A->bool) . (A = EMPTY) <=> (!x. ~(A x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:290:4:EQ_EMPTY:0", {miz|!(A:A->bool). (A = {} <=> (forall x. ~A x)) by ASM_MESON_TAC [EMPTY_EXISTS; IN];
|miz}))]);;
  (* }}} *)

let UNIONS_EQ_EMPTY = prove_by_refinement(
  `!(U:(A->bool)->bool). (UNIONS U = {}) <=>
     ((U = EMPTY) \/ (U = {EMPTY}))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[EQ_EMPTY;UNIONS;IN_ELIM_THM';INSERT;EMPTY];
  REWRITE_TAC [IN];
  EQ_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `!x. ~U x` ASM_CASES_TAC ;
  ASM_REWRITE_TAC[];
  ASM_REWRITE_TAC[];
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  USE 1 (CONV_RULE (quant_left_CONV "x"));
  CHO 1;
  USE 0 (CONV_RULE (quant_left_CONV "u"));
  USE 0 (CONV_RULE (quant_left_CONV "u"));
  EQ_TAC;
  DISCH_TAC;
  TYPE_THEN `x` (USE 0 o SPEC);
  ASM_MESON_TAC[];
  DISCH_TAC;
  COPY 0;
  TYPE_THEN `x` (USE 0 o SPEC);
  TYPE_THEN `x'` (USE 3 o SPEC);
  PROOF_BY_CONTR_TAC;
  TYPE_THEN `x' = {}` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC;
  USE 5 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 5;
  USE 5 (REWRITE_RULE[IN]);
  ASM_MESON_TAC[];
  USE 2 (CONV_RULE (quant_right_CONV "x'"));
  ASM_MESON_TAC[IN;EMPTY_EXISTS];
  DISCH_THEN DISJ_CASES_TAC;
  ASM_MESON_TAC[];
  ASM_REWRITE_TAC[IN_ELIM_THM'];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

let INTERS_EQ_EMPTY = prove_by_refinement(
  `!((A:(A->bool)->bool)). ((INTERS A) = EMPTY) <=>
    (!x . ?a.  (A a) /\ ~(a x))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:343:4:INTERS_EQ_EMPTY:0", {miz|!(A:(A->bool)->bool). (INTERS A = {} <=> (forall x. exists a. A a /\ ~a x))
proof
  forall (A :(A->bool)->bool).
      (forall x. ~(forall u. (A :(A->bool)->bool) u ==> u x)) <=>
      (forall x. exists a. (A :(A->bool)->bool) a /\ ~a x) [sufficient2] by MESON_TAC [];
  forall A.
      (forall x.
           ~(forall (u :A->bool).
                 (u :A->bool) IN A ==> x IN (u :A->bool))) <=>
      (forall x. exists a. A a /\ ~a x) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [INTERS; EQ_EMPTY; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let CARD_SING_CONV = prove_by_refinement(
  `!X:A->bool. (X HAS_SIZE 1) ==> (SING X)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:354:4:CARD_SING_CONV:0", {miz|!(X:A->bool).
    (X:A->bool) HAS_SIZE 1 ==> (SING:(A->bool)->bool) (X:A->bool) [1]
proof
  !(X:A->bool).
      (FINITE:(A->bool)->bool) (X:A->bool)
      ==> (CARD:(A->bool)->num) (X:A->bool) = 1
      ==> (?(x:A). (X:A->bool) = {(x:A)}) [2]
  proof
    let X be A->bool;
    assume (FINITE:(A->bool)->bool) (X:A->bool) [3];
    assume (CARD:(A->bool)->num) (X:A->bool) = 1 [4];
    ~((X:A->bool) = {}) [5]
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [CARD_CLAUSES; ARITH_RULE (parse_term "~(0=1)")]),4,3;
    ~((X:A->bool) = {})
    ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [6]
    proof
      assume ~((X:A->bool) = {}) [7];
      (SUC:num->num)
      ((CARD:(A->bool)->num)
      ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool))) =
      1 [8]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_SIMP_TAC [CARD_DELETE_CHOICE]),4,3,7;
      (!(s:A->bool). ((s:A->bool) HAS_SIZE 0) = (s:A->bool) = {})
      ==> (CARD:(A->bool)->num)
          ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
          0
      ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [9]
      proof
        assume !(s:A->bool).
                   ((s:A->bool) HAS_SIZE 0) = (s:A->bool) = {} [10];
        (!(s:A->bool).
             ((FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = 0) =
             (s:A->bool) =
             {})
        ==> (CARD:(A->bool)->num)
            ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
            0
        ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [11]
        proof
          assume !(s:A->bool).
                     ((FINITE:(A->bool)->bool) (s:A->bool) /\
                      (CARD:(A->bool)->num) (s:A->bool) = 0) =
                     (s:A->bool) =
                     {} [12];
          (!(s:A->bool) (x:A).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (FINITE:(A->bool)->bool) ((s:A->bool) DELETE (x:A)))
          ==> (CARD:(A->bool)->num)
              ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
              0
          ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [13]
          proof
            assume !(s:A->bool) (x:A).
                       (FINITE:(A->bool)->bool) (s:A->bool)
                       ==> (FINITE:(A->bool)->bool)
                           ((s:A->bool) DELETE (x:A)) [14];
            (CARD:(A->bool)->num)
            ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
            0
            ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [15]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"] (ASM_MESON_TAC [delete_empty]),4,3,7,12,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),4,3,7,12,14,15;
          (CARD:(A->bool)->num)
          ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
          0
          ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [16]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (ASSUME_TAC FINITE_DELETE_IMP),4,3,7,12,13;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,3,7,12,16;
        (CARD:(A->bool)->num)
        ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
        0
        ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [17]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (USE 3 (REWRITE_RULE [HAS_SIZE])),4,3,7,10,11;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,3,7,10,17;
      (CARD:(A->bool)->num)
      ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool)) =
      0
      ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [18]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASSUME_TAC HAS_SIZE_0),4,3,7,9;
      (SUC:num->num)
      ((CARD:(A->bool)->num)
      ((X:A->bool) DELETE (CHOICE:(A->bool)->A) (X:A->bool))) =
      1
      ==> (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [19]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(SUC a = 1) <=> (a=0)")]),4,3,7,18;
      (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [20]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (TYPE_THEN (parse_term "SUC (CARD (X DELETE (CHOICE X)))=1") SUBGOAL_TAC),4,3,7,8,19;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,7,20;
    (X:A->bool) = {(CHOICE:(A->bool)->A) (X:A->bool)} [21]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (TYPE_THEN (parse_term "~(X = {})") SUBGOAL_TAC),4,3,5,6;
    ?(x:A). (X:A->bool) = {(x:A)} [22]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (TYPE_THEN (parse_term "CHOICE X") EXISTS_TAC),4,3,21;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,22;
  !(X:A->bool).
      (FINITE:(A->bool)->bool) (X:A->bool) /\
      (CARD:(A->bool)->num) (X:A->bool) = 1
      ==> (?(x:A). (X:A->bool) = {(x:A)}) [23]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; SING]),23;
|miz}))]);;

  (* }}} *)

let countable_prod = prove_by_refinement(
  `!(A:A->bool) (B:B->bool). (COUNTABLE A) /\ (COUNTABLE B) ==>
   (COUNTABLE {(a,b) | (A a) /\ (B b) })`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:376:4:countable_prod:0", {miz|!(A:A->bool) (B:B->bool).
    (COUNTABLE:(A->bool)->bool) (A:A->bool) /\
    (COUNTABLE:(B->bool)->bool) (B:B->bool)
    ==> (COUNTABLE:(A#B->bool)->bool)
        {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} [1]
proof
  !(A:A->bool) (B:B->bool).
      (COUNTABLE:(A->bool)->bool) (A:A->bool)
      ==> (COUNTABLE:(B->bool)->bool) (B:B->bool)
      ==> (COUNTABLE:(A#B->bool)->bool)
          {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} [2]
  proof
    let A be A->bool;
    let B be B->bool;
    assume (COUNTABLE:(A->bool)->bool) (A:A->bool) [3];
    assume (COUNTABLE:(B->bool)->bool) (B:B->bool) [4];
    (?(f:num->A).
         !(y:A).
             (y:A) IN (A:A->bool)
             ==> (?(x:num). (y:A) = (f:num->A) (x:num)))
    ==> (?(A':num#num->bool).
             (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
             (?(f:num#num->A#B).
                  {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} SUBSET
                  (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                  (f:num#num->A#B)
                  (A':num#num->bool))) [5]
    proof
      assume ?(f:num->A).
                 !(y:A).
                     (y:A) IN (A:A->bool)
                     ==> (?(x:num). (y:A) = (f:num->A) (x:num)) [6];
      (?(f:num->B).
           !(y:B).
               (y:B) IN (B:B->bool)
               ==> (?(x:num). (y:B) = (f:num->B) (x:num)))
      ==> (?(A':num#num->bool).
               (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
               (?(f:num#num->A#B).
                    {(a:A),(b:B) | (A:A->bool) (a:A) /\
                                   (B:B->bool) (b:B)} SUBSET
                    (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                    (f:num#num->A#B)
                    (A':num#num->bool))) [7]
      proof
        assume ?(f:num->B).
                   !(y:B).
                       (y:B) IN (B:B->bool)
                       ==> (?(x:num). (y:B) = (f:num->B) (x:num)) [8];
        !(f:num->A).
            (!(y:A).
                 (y:A) IN (A:A->bool)
                 ==> (?(x:num). (y:A) = (f:num->A) (x:num)))
            ==> (?(A':num#num->bool).
                     (COUNTABLE:(num#num->bool)->bool)
                     (A':num#num->bool) /\
                     (?(f:num#num->A#B).
                          {(a:A),(b:B) | 
                          (A:A->bool) (a:A) /\
                          (B:B->bool) (b:B)} SUBSET
                          (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                          (f:num#num->A#B)
                          (A':num#num->bool))) [9]
        proof
          let f be num->A;
          assume !(y:A).
                     (y:A) IN (A:A->bool)
                     ==> (?(x:num). (y:A) = (f:num->A) (x:num)) [10];
          !(f':num->B).
              (!(y:B).
                   (y:B) IN (B:B->bool)
                   ==> (?(x:num). (y:B) = (f':num->B) (x:num)))
              ==> (?(A':num#num->bool).
                       (COUNTABLE:(num#num->bool)->bool)
                       (A':num#num->bool) /\
                       (?(f:num#num->A#B).
                            {(a:A),(b:B) | 
                            (A:A->bool) (a:A) /\
                            (B:B->bool) (b:B)} SUBSET
                            (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                            (f:num#num->A#B)
                            (A':num#num->bool))) [11]
          proof
            let f' be num->B;
            assume !(y:B).
                       (y:B) IN (B:B->bool)
                       ==> (?(x:num). (y:B) = (f':num->B) (x:num)) [12];
            !(x:A#B).
                (?(a:A) (b:B).
                     ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                     (x:A#B) = (a:A),(b:B))
                ==> (?(x':num#num).
                         (x:A#B) =
                         (\((u:num),(v:num)).
                              (f:num->A) (u:num),(f':num->B) (v:num))
                         (x':num#num) /\
                         (?(m:num) (n:num).
                              (x':num#num) = (m:num),(n:num))) [13]
            proof
              let x be A#B;
              assume ?(a:A) (b:B).
                         ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                         (x:A#B) = (a:A),(b:B) [14];
              !(a:A).
                  (?(b:B).
                       ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                       (x:A#B) = (a:A),(b:B))
                  ==> (?(x':num#num).
                           (x:A#B) =
                           (\((u:num),(v:num)).
                                (f:num->A) (u:num),(f':num->B) (v:num))
                           (x':num#num) /\
                           (?(m:num) (n:num).
                                (x':num#num) = (m:num),(n:num))) [15]
              proof
                let a be A;
                assume ?(b:B).
                           ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                           (x:A#B) = (a:A),(b:B) [16];
                !(b:B).
                    ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                    (x:A#B) = (a:A),(b:B)
                    ==> (?(x':num#num).
                             (x:A#B) =
                             (\((u:num),(v:num)).
                                  (f:num->A) (u:num),
                                  (f':num->B) (v:num))
                             (x':num#num) /\
                             (?(m:num) (n:num).
                                  (x':num#num) = (m:num),(n:num))) [17]
                proof
                  let b be B;
                  assume ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                         (x:A#B) = (a:A),(b:B) [18];
                  (x:A#B) = (a:A),(b:B)
                  ==> (A:A->bool) (a:A) /\ (B:B->bool) (b:B)
                  ==> (?(x':num#num).
                           (x:A#B) =
                           (\((u:num),(v:num)).
                                (f:num->A) (u:num),(f':num->B) (v:num))
                           (x':num#num) /\
                           (?(m:num) (n:num).
                                (x':num#num) = (m:num),(n:num))) [19]
                  proof
                    assume (x:A#B) = (a:A),(b:B) [20];
                    assume (A:A->bool) (a:A) /\ (B:B->bool) (b:B) [21];
                    ((a:A) IN (A:A->bool)
                     ==> (?(x:num). (a:A) = (f:num->A) (x:num)))
                    ==> (?(x':num#num).
                             (x:A#B) =
                             (\((u:num),(v:num)).
                                  (f:num->A) (u:num),
                                  (f':num->B) (v:num))
                             (x':num#num) /\
                             (?(m:num) (n:num).
                                  (x':num#num) = (m:num),(n:num))) [22]
                    proof
                      assume (a:A) IN (A:A->bool)
                             ==> (?(x:num). (a:A) = (f:num->A) (x:num)) [23];
                      ((b:B) IN (B:B->bool)
                       ==> (?(x:num). (b:B) = (f':num->B) (x:num)))
                      ==> (?(x':num#num).
                               (x:A#B) =
                               (\((u:num),(v:num)).
                                    (f:num->A) (u:num),
                                    (f':num->B) (v:num))
                               (x':num#num) /\
                               (?(m:num) (n:num).
                                    (x':num#num) = (m:num),(n:num))) [24]
                      proof
                        assume (b:B) IN (B:B->bool)
                               ==> (?(x:num).
                                        (b:B) = (f':num->B) (x:num)) [25];
                        (A:A->bool) (a:A) /\ (B:B->bool) (b:B)
                        ==> (x:A#B) = (a:A),(b:B)
                        ==> ((B:B->bool) (b:B)
                             ==> (?(x:num).
                                      (b:B) = (f':num->B) (x:num)))
                        ==> ((A:A->bool) (a:A)
                             ==> (?(x:num). (a:A) = (f:num->A) (x:num)))
                        ==> (?(x':num#num).
                                 (x:A#B) =
                                 (\((u:num),(v:num)).
                                      (f:num->A) (u:num),
                                      (f':num->B) (v:num))
                                 (x':num#num) /\
                                 (?(m:num) (n:num).
                                      (x':num#num) = (m:num),(n:num))) [26]
                        proof
                          assume (A:A->bool) (a:A) /\ (B:B->bool) (b:B) [27];
                          assume (x:A#B) = (a:A),(b:B) [28];
                          assume (B:B->bool) (b:B)
                                 ==> (?(x:num).
                                          (b:B) = (f':num->B) (x:num)) [29];
                          assume (A:A->bool) (a:A)
                                 ==> (?(x:num).
                                          (a:A) = (f:num->A) (x:num)) [30];
                          (?(x:num). (b:B) = (f':num->B) (x:num))
                          ==> (?(x:num#num).
                                   (a:A),(b:B) =
                                   (\((u:num),(v:num)).
                                        (f:num->A) (u:num),
                                        (f':num->B) (v:num))
                                   (x:num#num) /\
                                   (?(m:num) (n:num).
                                        (x:num#num) = (m:num),(n:num))) [31]
                          proof
                            assume ?(x:num).
                                       (b:B) = (f':num->B) (x:num) [32];
                            (?(x:num). (a:A) = (f:num->A) (x:num))
                            ==> (?(x:num#num).
                                     (a:A),(b:B) =
                                     (\((u:num),(v:num)).
                                          (f:num->A) (u:num),
                                          (f':num->B) (v:num))
                                     (x:num#num) /\
                                     (?(m:num) (n:num).
                                          (x:num#num) = (m:num),(n:num))) [33]
                            proof
                              assume ?(x:num).
                                         (a:A) = (f:num->A) (x:num) [34];
                              !(x':num).
                                  (a:A) = (f:num->A) (x':num)
                                  ==> (?(x:num#num).
                                           (a:A),(b:B) =
                                           (\((u:num),(v:num)).
                                                (f:num->A) (u:num),
                                                (f':num->B) (v:num))
                                           (x:num#num) /\
                                           (?(m:num) (n:num).
                                                (x:num#num) =
                                                (m:num),(n:num))) [35]
                              proof
                                let x' be num;
                                assume (a:A) = (f:num->A) (x':num) [36];
                                !(x'':num).
                                    (b:B) = (f':num->B) (x'':num)
                                    ==> (?(x:num#num).
                                             (a:A),(b:B) =
                                             (\((u:num),(v:num)).
                                                  (f:num->A) (u:num),
                                                  (f':num->B) (v:num))
                                             (x:num#num) /\
                                             (?(m:num) (n:num).
                                                  (x:num#num) =
                                                  (m:num),(n:num))) [37]
                                proof
                                  let x'' be num;
                                  assume (b:B) = (f':num->B) (x'':num) [38];
                                  (a:A),(b:B) =
                                  (f:num->A) (x':num),
                                  (f':num->B) (x'':num) /\
                                  (?(m:num) (n:num).
                                       (x':num),(x'':num) =
                                       (m:num),(n:num)) [39]
                                    by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-3"; "Z-2"] (ASM_MESON_TAC []),28,27,36,38;
                                  (a:A),(b:B) =
                                  (\((u:num),(v:num)).
                                       (f:num->A) (u:num),
                                       (f':num->B) (v:num))
                                  ((x':num),(x'':num)) /\
                                  (?(m:num) (n:num).
                                       (x':num),(x'':num) =
                                       (m:num),(n:num)) [40]
                                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-3"; "Z-2"] 1 (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV)),28,27,36,38,39;
                                  ?(x:num#num).
                                      (a:A),(b:B) =
                                      (\((u:num),(v:num)).
                                           (f:num->A) (u:num),
                                           (f':num->B) (v:num))
                                      (x:num#num) /\
                                      (?(m:num) (n:num).
                                           (x:num#num) =
                                           (m:num),(n:num)) [41]
                                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-3"; "Z-2"] 1 (TYPE_THEN (parse_term "(x',x'')") EXISTS_TAC),28,27,36,38,40;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),28,27,36,38,41;
                                ?(x:num#num).
                                    (a:A),(b:B) =
                                    (\((u:num),(v:num)).
                                         (f:num->A) (u:num),
                                         (f':num->B) (v:num))
                                    (x:num#num) /\
                                    (?(m:num) (n:num).
                                         (x:num#num) = (m:num),(n:num)) [42]
                                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (CHO 2),28,27,32,36,37;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),28,27,32,36,42;
                              ?(x:num#num).
                                  (a:A),(b:B) =
                                  (\((u:num),(v:num)).
                                       (f:num->A) (u:num),
                                       (f':num->B) (v:num))
                                  (x:num#num) /\
                                  (?(m:num) (n:num).
                                       (x:num#num) = (m:num),(n:num)) [43]
                                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (CHO 3),28,27,32,34,35;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),28,27,32,34,43;
                            ?(x:num#num).
                                (a:A),(b:B) =
                                (\((u:num),(v:num)).
                                     (f:num->A) (u:num),
                                     (f':num->B) (v:num))
                                (x:num#num) /\
                                (?(m:num) (n:num).
                                     (x:num#num) = (m:num),(n:num)) [44]
                              by MIZ3_HOL_BRANCHES ["Z-3"; "Z-1"; "Z-0"; "Z-2"] 1 (REWR 3),30,28,27,32,33;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),30,28,27,32,44;
                          ?(x':num#num).
                              (x:A#B) =
                              (\((u:num),(v:num)).
                                   (f:num->A) (u:num),
                                   (f':num->B) (v:num))
                              (x':num#num) /\
                              (?(m:num) (n:num).
                                   (x':num#num) = (m:num),(n:num)) [45]
                            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWR 2),30,29,28,27,31;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (!EVERY_STEP_TAC),30,29,28,27,45;
                        ?(x':num#num).
                            (x:A#B) =
                            (\((u:num),(v:num)).
                                 (f:num->A) (u:num),(f':num->B) (v:num))
                            (x':num#num) /\
                            (?(m:num) (n:num).
                                 (x':num#num) = (m:num),(n:num)) [46]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-0"; "Z-1"] 1 (IN_OUT_TAC),21,20,23,25,26;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),21,20,23,25,46;
                      ?(x':num#num).
                          (x:A#B) =
                          (\((u:num),(v:num)).
                               (f:num->A) (u:num),(f':num->B) (v:num))
                          (x':num#num) /\
                          (?(m:num) (n:num).
                               (x':num#num) = (m:num),(n:num)) [47]
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-2"; "Z-0"] 1 (TYPE_THEN (parse_term "b") ((o) (USE 1) SPEC)),12,21,20,23,24;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-3"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),12,21,20,23,47;
                    ?(x':num#num).
                        (x:A#B) =
                        (\((u:num),(v:num)).
                             (f:num->A) (u:num),(f':num->B) (v:num))
                        (x':num#num) /\
                        (?(m:num) (n:num).
                             (x':num#num) = (m:num),(n:num)) [48]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-3"; "Z-2"] 1 (TYPE_THEN (parse_term "a") ((o) (USE 0) SPEC)),10,12,21,20,22;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""; ""] 1 (!EVERY_STEP_TAC),10,12,21,20,48;
                  ?(x':num#num).
                      (x:A#B) =
                      (\((u:num),(v:num)).
                           (f:num->A) (u:num),(f':num->B) (v:num))
                      (x':num#num) /\
                      (?(m:num) (n:num).
                           (x':num#num) = (m:num),(n:num)) [49]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (AND 2),10,12,18,19;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),10,12,18,49;
                ?(x':num#num).
                    (x:A#B) =
                    (\((u:num),(v:num)).
                         (f:num->A) (u:num),(f':num->B) (v:num))
                    (x':num#num) /\
                    (?(m:num) (n:num). (x':num#num) = (m:num),(n:num)) [50]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (CHO 2),10,12,16,17;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),10,12,16,50;
              ?(x':num#num).
                  (x:A#B) =
                  (\((u:num),(v:num)).
                       (f:num->A) (u:num),(f':num->B) (v:num))
                  (x':num#num) /\
                  (?(m:num) (n:num). (x':num#num) = (m:num),(n:num)) [51]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (CHO 2),10,12,14,15;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (!EVERY_STEP_TAC),10,12,14,51;
            ?(f:num#num->A#B).
                !(x:A#B).
                    (?(a:A) (b:B).
                         ((A:A->bool) (a:A) /\ (B:B->bool) (b:B)) /\
                         (x:A#B) = (a:A),(b:B))
                    ==> (?(x':num#num).
                             (x:A#B) = (f:num#num->A#B) (x':num#num) /\
                             (?(m:num) (n:num).
                                  (x':num#num) = (m:num),(n:num))) [52]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (TYPE_THEN (parse_term "(\\ (u,v) . (f u,f' v))") EXISTS_TAC),10,12,13;
            ?(f:num#num->A#B).
                !(x:A#B).
                    (x:A#B) IN
                    {(a:A),(b:B) | (A:A->bool) (a:A) /\
                                   (B:B->bool) (b:B)}
                    ==> (?(x':num#num).
                             (x:A#B) = (f:num#num->A#B) (x':num#num) /\
                             (x':num#num) IN
                             {(m:num),(n:num) | 
                             (T:bool)}) [53]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [IN_ELIM_THM]),10,12,52;
            (COUNTABLE:(num#num->bool)->bool)
            {(m:num),(n:num) | (T:bool)} /\
            (?(f:num#num->A#B).
                 {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} SUBSET
                 (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                 (f:num#num->A#B)
                 {(m:num),(n:num) | (T:bool)}) [54]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REWRITE_TAC [NUM2_COUNTABLE; SUBSET; IN_IMAGE]),10,12,53;
            ?(A':num#num->bool).
                (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
                (?(f:num#num->A#B).
                     {(a:A),(b:B) | (A:A->bool) (a:A) /\
                                    (B:B->bool) (b:B)} SUBSET
                     (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                     (f:num#num->A#B)
                     (A':num#num->bool)) [55]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (TYPE_THEN (parse_term "{(m:num,n:num) | T}") EXISTS_TAC),10,12,54;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),10,12,55;
          ?(A':num#num->bool).
              (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
              (?(f:num#num->A#B).
                   {(a:A),(b:B) | (A:A->bool) (a:A) /\
                                  (B:B->bool) (b:B)} SUBSET
                   (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                   (f:num#num->A#B)
                   (A':num#num->bool)) [56]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (CHO 1),8,10,11;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),8,10,56;
        ?(A':num#num->bool).
            (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
            (?(f:num#num->A#B).
                 {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} SUBSET
                 (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
                 (f:num#num->A#B)
                 (A':num#num->bool)) [57]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (CHO 0),6,8,9;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),6,8,57;
      ?(A':num#num->bool).
          (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
          (?(f:num#num->A#B).
               {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} SUBSET
               (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
               (f:num#num->A#B)
               (A':num#num->bool)) [58]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 1 (REWRITE_RULE [COUNTABLE; GE_C; IN_UNIV])),4,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,6,58;
    ?(A':num#num->bool).
        (COUNTABLE:(num#num->bool)->bool) (A':num#num->bool) /\
        (?(f:num#num->A#B).
             {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} SUBSET
             (IMAGE:(num#num->A#B)->(num#num->bool)->A#B->bool)
             (f:num#num->A#B)
             (A':num#num->bool)) [59]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 0 (REWRITE_RULE [COUNTABLE; GE_C; IN_UNIV])),4,3,5;
    (COUNTABLE:(A#B->bool)->bool)
    {(a:A),(b:B) | (A:A->bool) (a:A) /\ (B:B->bool) (b:B)} [60]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (IMATCH_MP_TAC
  (INST_TYPE [((parse_type "num#num"), (parse_type "A"))] COUNTABLE_IMAGE)),4,3,59;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,60;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;

  (* }}} *)

let IMAGE_I = prove_by_refinement(
  `!(A:A->bool). IMAGE I A = A`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:410:4:IMAGE_I:0", {miz|!(A:A->bool). (IMAGE I A = A)
proof
  forall (A :A->bool).
      {y | exists x. (A :A->bool) x /\ y = x} = (A :A->bool) [sufficient]
  proof
    let A be A->bool;
    forall x. {y | exists x. A x /\ y = x} x <=> A x [sufficient2]
    proof
      let x be A;
      (exists x'. A x' /\ x = x') <=> A x [sufficient3] by ASM_MESON_TAC [];
    qed by REWRITE_TAC [IN_ELIM_THM'], sufficient3;
  qed by MATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [IMAGE; IN; I_DEF], sufficient;
|miz}))]);;
  (* }}} *)

let EMPTY_NOT_EXISTS = prove_by_refinement(
  `!X. (X = {}) <=> (~(?(u:A). X u))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:422:4:EMPTY_NOT_EXISTS:0", {miz|!(X:A->bool). (X = {} <=> ~(exists u. X u)) by MESON_TAC [IN; EMPTY_EXISTS];
|miz}))]);;
  (* }}} *)

let DIFF_SURJ = prove_by_refinement(
  `!(f : A->B) X Y. (BIJ f X Y) ==>
  (! t. (t SUBSET X) ==> ((IMAGE f (X DIFF t)) = (Y DIFF (IMAGE f t))))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:430:4:DIFF_SURJ:0", {miz|!(f:A->B) X Y. (BIJ f X Y
==> (forall t. t SUBSET X ==> IMAGE f (X DIFF t) = Y DIFF IMAGE f t))
proof
  forall f (X :A->bool) (Y :B->bool).
      ((forall x. (X :A->bool) x ==> (Y :B->bool) (f x)) /\
       (forall x y.
            (X :A->bool) x /\ (X :A->bool) y /\ f x = f y ==> x = y)) /\
      (forall x. (X :A->bool) x ==> (Y :B->bool) (f x)) /\
      (forall x.
           (Y :B->bool) x ==> (exists y. (X :A->bool) y /\ f y = x))
      ==> (forall t.
               t SUBSET (X :A->bool)
               ==> IMAGE f ((X :A->bool) DIFF t) =
                   (Y :B->bool) DIFF IMAGE f t) [sufficient]
  proof
    let f be A->B;
    let X be A->bool;
    let Y be B->bool;
    assume ((forall x. X x ==> Y (f x)) /\
     (forall x y. X x /\ X y /\ f x = f y ==> x = y)) /\
    (forall x. X x ==> Y (f x)) /\
    (forall x. Y x ==> (exists y. X y /\ f y = x)) [hyp];
    let t be A->bool;
    assume t SUBSET X [hyp2];
    now [sufficient5]
      let y be B;
      thus (exists x'. (X DIFF t) x' /\ y = f x') <=>
      (Y DIFF {y | exists x. t x /\ y = f x}) y
      proof
        (exists x'. (X x' /\ ~t x') /\ y = f x') <=>
        Y y /\ ~(exists x. t x /\ y = f x) [sufficient7] by ASM_MESON_TAC [SUBSET; IN], hyp, hyp2;
        (exists x'. (X x' /\ ~t x') /\ y = f x') <=>
        Y y /\ ~{y | exists x. t x /\ y = f x} y [sufficient6] by REWRITE_TAC [IN_ELIM_THM'], sufficient7;
      qed by REWRITE_TAC [REWRITE_RULE [IN] IN_DIFF], sufficient6;
    end;
    forall x.
        (exists x'. (X DIFF t) x' /\ x = f x') <=>
        (Y DIFF {y | exists x. t x /\ y = f x}) x [sufficient4] by X_GEN_TAC `y:B`, hyp, hyp2, sufficient5;
    forall x.
        {y | exists x. (X DIFF t) x /\ y = f x} x <=>
        (Y DIFF {y | exists x. t x /\ y = f x}) x [sufficient3] by REWRITE_TAC [IN_ELIM_THM'], sufficient4;
    {y | exists x. (X DIFF t) x /\ y = f x} =
    Y DIFF {y | exists x. t x /\ y = f x} [sufficient2] by IMATCH_MP_TAC EQ_EXT, hyp, hyp2, sufficient3;
  qed by REWRITE_TAC [IMAGE; IN], sufficient2;
qed by REWRITE_TAC [BIJ; INJ; SURJ; IN], sufficient;
|miz}))]);;

  (* }}} *)

let union_subset = prove_by_refinement(
  `!Z1 Z2 A. ((Z1 UNION Z2) SUBSET (A:A->bool)) <=>
     (Z1 SUBSET A) /\ (Z2 SUBSET A)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:451:4:union_subset:0", {miz|!(Z1:A->bool) (Z2:A->bool) (A:A->bool). (Z1 UNION Z2 SUBSET A <=> Z1 SUBSET A /\ Z2 SUBSET A)
proof
  let Z1 Z2 A be A->bool;
  (forall x. Z1 x \/ Z2 x ==> A x) <=>
  (forall x. Z1 x ==> A x) /\ (forall x. Z2 x ==> A x) [sufficient] by ASM_MESON_TAC [];
qed by REWRITE_TAC [UNION; SUBSET; IN; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let preimage_disjoint = prove_by_refinement(
  `!(f:A->B) A B X. (A INTER B = EMPTY) ==>
    (preimage X f A INTER (preimage X f B) = EMPTY )`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:462:4:preimage_disjoint:0", {miz|!(f:A->B) (A:B->bool) (B:B->bool) (X:A->bool).
    (A:B->bool) INTER (B:B->bool) = {}
    ==> (preimage:(A->bool)->(A->B)->(B->bool)->A->bool) (X:A->bool)
        (f:A->B)
        (A:B->bool) INTER
        (preimage:(A->bool)->(A->B)->(B->bool)->A->bool) (X:A->bool)
        (f:A->B)
        (B:B->bool) =
        {} [1]
proof
  !(A:B->bool) (B:B->bool) (X:A->bool) (f:A->B).
      (A:B->bool) INTER (B:B->bool) = {}
      ==> (preimage:(A->bool)->(A->B)->(B->bool)->A->bool) (X:A->bool)
          (f:A->B)
          (A:B->bool) INTER
          (preimage:(A->bool)->(A->B)->(B->bool)->A->bool) (X:A->bool)
          (f:A->B)
          (B:B->bool) =
          {} [2]
  proof
    let A B be B->bool;
    let X be A->bool;
    let f be A->B;
    assume (A:B->bool) INTER (B:B->bool) = {} [3];
    !(x:A).
    ({(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (A:B->bool)} INTER
    {(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (B:B->bool)})
    (x:A)
    ==> (F:bool) [4]
    proof
      let x be A;
      assume ({(x:A) | (x:A) IN (X:A->bool) /\
                       (f:A->B) (x:A) IN (A:B->bool)} INTER
              {(x:A) | (x:A) IN (X:A->bool) /\
                       (f:A->B) (x:A) IN (B:B->bool)})
             (x:A) [5];
      ((X:A->bool) (x:A) /\ (A:B->bool) ((f:A->B) (x:A))) /\
      (X:A->bool) (x:A) /\
      (B:B->bool) ((f:A->B) (x:A))
      ==> (F:bool) [6]
      proof
        assume ((X:A->bool) (x:A) /\ (A:B->bool) ((f:A->B) (x:A))) /\
               (X:A->bool) (x:A) /\
               (B:B->bool) ((f:A->B) (x:A)) [7];
        (!(x:B). ~((A:B->bool) (x:B) /\ (B:B->bool) (x:B)))
        ==> (F:bool) [8]
        proof
          assume !(x:B). ~((A:B->bool) (x:B) /\ (B:B->bool) (x:B)) [9];
          (F:bool) [10]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC []),7,9;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (LABEL_ALL_TAC),7,9,10;
        (F:bool) [11]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 0 (REWRITE_RULE [EQ_EMPTY; INTER; IN; IN_ELIM_THM'])),3,7,8;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,7,11;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (REWRITE_RULE [INTER; IN; IN_ELIM_THM'])),3,5,6;
    !(x:A).
    ~({(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (A:B->bool)} INTER
    {(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (B:B->bool)})
    (x:A) [12] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),3,4;
    {(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (A:B->bool)} INTER
    {(x:A) | (x:A) IN (X:A->bool) /\ (f:A->B) (x:A) IN (B:B->bool)} =
    {} [13]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (PURE_REWRITE_TAC [EQ_EMPTY]),3,12;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (PURE_REWRITE_TAC [preimage]),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let preimage_union = prove_by_refinement(
  `!(f:A->B) A B X Z.
       (Z SUBSET ((preimage X f A) UNION (preimage X f B))) <=>
     (Z SUBSET X) /\ (IMAGE f Z SUBSET (A UNION B))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:477:4:preimage_union:0", {miz|!(f:A->B) (A:B->bool) (B:B->bool) (X:A->bool) (Z:A->bool). (Z SUBSET preimage X f A UNION preimage X f B <=>
Z SUBSET X /\ IMAGE f Z SUBSET A UNION B)
proof
  let f be A->B;
  let A B be B->bool;
  let X Z be A->bool;
  (forall x. Z x ==> X x /\ A (f x) \/ X x /\ B (f x)) <=>
  (forall x. Z x ==> X x) /\
  (forall x. (exists x'. Z x' /\ x = f x') ==> A x \/ B x) [sufficient] by MESON_TAC [];
qed by REWRITE_TAC [preimage; IMAGE; UNION; SUBSET; IN; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let subset_preimage = prove_by_refinement(
  `!(f:A->B) A X Z. (Z SUBSET (preimage X f A)) <=> (Z SUBSET X) /\
        (IMAGE f Z SUBSET A)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:489:4:subset_preimage:0", {miz|!(f:A->B) (A:B->bool) (X:A->bool) (Z:A->bool). (Z SUBSET preimage X f A <=> Z SUBSET X /\ IMAGE f Z SUBSET A)
proof
  (((!) :((A->B)->bool)->bool)
   (\(f :A->B).
    (((!) :((B->bool)->bool)->bool)
     (\(A :B->bool).
      (((!) :((A->bool)->bool)->bool)
       (\(X :A->bool).
        (((!) :((A->bool)->bool)->bool)
         (\(Z :A->bool).
          ((((=) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(x :A).
              ((((==>) :bool->bool->bool) ((Z :A->bool) (x :A)))
               ((((/\) :bool->bool->bool) ((X :A->bool) (x :A)))
                ((A :B->bool) ((f :A->B) (x :A))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(A->bool)->bool)
              (\(x :A).
               ((((==>) :bool->bool->bool) ((Z :A->bool) (x :A)))
                ((X :A->bool) (x :A))))))
            (((!) :(B->bool)->bool)
             (\(x :B).
              ((((==>) :bool->bool->bool)
                (((?) :(A->bool)->bool)
                 (\(x' :A).
                  ((((/\) :bool->bool->bool) ((Z :A->bool) (x' :A)))
                   ((((=) :B->B->bool) (x :B)) ((f :A->B) (x' :A)))))))
               ((A :B->bool) (x :B))))))))))))))) [sufficient]
  proof
    let f be A->B;
    let A be B->bool;
    let X Z be A->bool;
  qed by MESON_TAC [];
qed by REWRITE_TAC [SUBSET; preimage; IMAGE; IN; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let preimage_unions = prove_by_refinement(
  `!dom (f:A->B) C. preimage dom f (UNIONS C) =
     (UNIONS (IMAGE (preimage dom f) C))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:499:4:preimage_unions:0", {miz|!dom (f:A->B) C. (preimage dom f (UNIONS C) = UNIONS (IMAGE (preimage dom f) C))
proof
  forall (dom :A->bool) f (C :(B->bool)->bool).
      {x | (dom :A->bool) x /\
           (exists t. (C :(B->bool)->bool) t /\ t (f x))} =
      {x | exists u.
               (exists x.
                    u = {x' | (dom :A->bool) x' /\ x (f x')} /\
                    (C :(B->bool)->bool) x) /\
               u x} [sufficient3]
  proof
    let dom be A->bool;
    let f be A->B;
    let C be (B->bool)->bool;
    forall x.
        {x | dom x /\ (exists t. C t /\ t (f x))} x <=>
        {x | exists u.
                 (exists x. u = {x' | dom x' /\ x (f x')} /\ C x) /\ u x}
        x [sufficient4]
    proof
      let x be A;
      dom x /\ (exists t. C t /\ t (f x)) <=>
      (exists x'. C x' /\ dom x /\ x' (f x)) [sufficient6] by MESON_TAC [];
      dom x /\ (exists t. C t /\ t (f x)) <=>
      (exists u. (exists x. u = {x' | dom x' /\ x (f x')} /\ C x) /\ u x) [sufficient5] by REWRITE_TAC [Q_ELIM_THM; IN_ELIM_THM'], sufficient6;
    qed by REWRITE_TAC [IN_ELIM_THM'], sufficient5;
  qed by IMATCH_MP_TAC EQ_EXT, sufficient4;
  forall dom f C.
      {(x :A) | (x :A) IN dom /\
                (exists (t :B->bool).
                     (t :B->bool) IN C /\ f (x :A) IN (t :B->bool))} =
      {(x :A) | exists u.
                    (exists x. u = preimage dom f x /\ x IN C) /\
                    (x :A) IN u} [sufficient2] by REWRITE_TAC [preimage; IN], sufficient3;
  forall dom f C.
      {(x :A) | (x :A) IN dom /\
                (exists (t :B->bool).
                     (t :B->bool) IN C /\ f (x :A) IN (t :B->bool))} =
      UNIONS (IMAGE (preimage dom f) C) [sufficient] by REWRITE_TAC [UNIONS; IN_IMAGE], sufficient2;
qed by REWRITE_TAC [preimage; IN_UNIONS], sufficient;
|miz}))]);;
  (* }}} *)

let preimage_subset = prove_by_refinement(
  `!(f:A->B) X  A B. (A SUBSET B) ==>
   (preimage X f A SUBSET (preimage X f B))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:516:4:preimage_subset:0", {miz|!(f:A->B) X A B. (A SUBSET B ==> preimage X f A SUBSET preimage X f B)
proof
  forall f (X :A->bool) (A :B->bool) B.
      (forall x. (A :B->bool) x ==> B x)
      ==> (forall x.
               (X :A->bool) x /\ (A :B->bool) (f x)
               ==> (X :A->bool) x /\ B (f x)) [sufficient2] by MESON_TAC [];
  forall f X A B.
      (forall (x :B). (x :B) IN A ==> (x :B) IN B)
      ==> (forall (x :A).
               (x :A) IN X /\ f (x :A) IN A
               ==> (x :A) IN X /\ f (x :A) IN B) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [SUBSET; in_preimage], sufficient;
|miz}))]);;
  (* }}} *)

(* to fix two varying descriptions of ((INTER) Y): *)
let INTER_THM = prove_by_refinement(
  `!(X:A->bool). ((\B. B INTER X) = ((INTER) X)) /\
    ((\B. X INTER B) = ((INTER) X))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:528:4:INTER_THM:0", {miz|!(X:A->bool). ((\B. B INTER X) = (INTER) X /\ (\B. X INTER B) = (INTER) X)
proof
  forall X. (\(B :A->bool). (B :A->bool) INTER X) = (INTER) X [sufficient]
  proof
    let X be A->bool;
    forall x. x INTER X = X INTER x [sufficient3] by REWRITE_TAC [INTER_COMM];
    forall x. (\B. B INTER X) x = X INTER x [sufficient2] by BETA_TAC, sufficient3;
  qed by MATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [INTER_COMM], sufficient;
|miz}))]);;
 (* }}} *)


(* ------------------------------------------------------------------ *)
(* Real Preliminaries *)
(* ------------------------------------------------------------------ *)

let REAL_SUM_SQUARE_POS = prove_by_refinement(
  `!m n x . &.0 <=. sum(m,n) (\i. (x i)*.(x i))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:545:4:REAL_SUM_SQUARE_POS:0", {miz|forall m n x. &0 <= sum (m,n) (\i. x i * x i)
proof
  let m n be num;
  let x be num->real;
  forall n. m <=| n ==> &0 <= (\i. x i * x i) n [sufficient]
  proof
    now [sufficient2]
      let n be num;
      thus &0 <= x n * x n by REWRITE_TAC [REAL_LE_SQUARE];
    end;
  qed by !EVERY_STEP_TAC, sufficient2;
qed by MATCH_MP_TAC SUM_POS_GEN, sufficient;
|miz}))]);;
  (* }}} *)

(* twopow , DUPLICATE OF TWOPOW_MK_POS *)
let twopow_pos = prove_by_refinement(
  `!n. (&.0 <. twopow(n))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:558:4:twopow_pos:0", {miz|!(n:int).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((twopow:int->real) (n:int)) [1]
proof
  let n be int;
  (?(n':num). (n:int) = (int_of_num:num->int)(n':num))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((twopow:int->real) (n:int)) [2]
  proof
    assume ?(n':num). (n:int) = (int_of_num:num->int)(n':num) [3];
    !(n':num).
        (n:int) = (int_of_num:num->int)(n':num)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((twopow:int->real) (n:int)) [4]
    proof
      let n' be num;
      assume (n:int) = (int_of_num:num->int)(n':num) [5];
      ~(2 = 0) \/ (n':num) = 0 [6]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ARITH_TAC),5;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n':num)) [7]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REDUCE_TAC),5,6;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((twopow:int->real) (n:int)) [8]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC [TWOPOW_POS]),5,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,8;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((twopow:int->real) (n:int)) [9]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CHO 0),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,9;
  (?(n':num).
       (n:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((twopow:int->real) (n:int)) [10]
  proof
    assume ?(n':num).
               (n:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n':num)) [11];
    !(n':num).
        (n:int) = (int_neg:int->int) ((int_of_num:num->int)(n':num))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((twopow:int->real) (n:int)) [12]
    proof
      let n' be num;
      assume (n:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n':num)) [13];
      ~(2 = 0) \/ (n':num) = 0 [14]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ARITH_TAC),13;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n':num))) [15]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REDUCE_TAC),13,14;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((twopow:int->real) (n:int)) [16]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC [TWOPOW_NEG]),13,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),13,16;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((twopow:int->real) (n:int)) [17]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CHO 0),11,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),11,17;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((twopow:int->real) (n:int)) [18]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "n:int") INT_IMAGE)),2,10;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),18;
|miz}))]);;
  (* }}} *)

let twopow_double = prove_by_refinement(
  `!n. &.2 * (twopow (--: (&: (n+1)))) = twopow (--: (&:n))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:575:4:twopow_double:0", {miz|forall n. &2 * twopow (--: (&:(n +| 1))) = twopow (--: (&:n))
proof
  let n be num;
  &2 * inv (&2 pow n) * inv (&2) = inv (&2 pow n) [sufficient]
  proof
    (&2 * inv (&2)) * inv (&2 pow n) = inv (&2 pow n) [sufficient2]
    proof
      &1 * inv (&2 pow n) = inv (&2 pow n) [sufficient3] by REAL_ARITH_TAC;
    qed by REWRITE_TAC [REAL_RINV_2], sufficient3;
  qed by REWRITE_TAC [REAL_ARITH (parse_term "a*b*cc = (a*cc)*b")], sufficient2;
qed by REWRITE_TAC [TWOPOW_NEG; REAL_POW_ADD; POW_1; REAL_INV_MUL], sufficient;
|miz}))]);;
  (* }}} *)


let min_finite = prove_by_refinement(
  `!X.  (FINITE X) /\ (~(X = EMPTY )) ==>
     (?delta. (X delta) /\ (!x. (X x) ==> (delta <=. x)))`,
  (* {{{ proof *)

  [
  TYPE_THEN `(!X k. FINITE X /\ (~(X = EMPTY )) /\ (X HAS_SIZE k) ==> (?delta. X delta /\ (!x. X x ==> delta <= x))) ==>(!X. FINITE X /\ (~(X = EMPTY )) ==> (?delta. X delta /\ (!x. X x ==> delta <= x)))` SUBGOAL_TAC ;
  DISCH_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `X` (USE 0 o SPEC);
  TYPE_THEN `CARD X` (USE 0 o SPEC);
  UND 0;
  DISCH_THEN IMATCH_MP_TAC ;
  ASM_REWRITE_TAC[HAS_SIZE ];
  DISCH_THEN IMATCH_MP_TAC ;
  CONV_TAC (quant_left_CONV "k");
  INDUCT_TAC;
  REWRITE_TAC[HAS_SIZE_0];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[EMPTY];
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  USE 3(REWRITE_RULE[HAS_SIZE]);
  TYPE_THEN `X DELETE (CHOICE X)` (USE 0 o SPEC);
  ASM_CASES_TAC `k=0`;
  REWR 3;
  USE 3 (REWRITE_RULE [ARITH_RULE `SUC 0=1`]);
  TYPE_THEN `SING X` SUBGOAL_TAC ;
  IMATCH_MP_TAC  CARD_SING_CONV;
  ASM_MESON_TAC [HAS_SIZE];
  REWRITE_TAC[SING];
  DISCH_TAC ;
  CHO 5;
  TYPE_THEN `x` EXISTS_TAC ;
  ASM_REWRITE_TAC[REWRITE_RULE[IN] IN_SING ];
  REAL_ARITH_TAC;
  TYPE_THEN `FINITE (X DELETE CHOICE X) /\ ~(X DELETE CHOICE X = {}) /\ (X DELETE CHOICE X HAS_SIZE k ) ` SUBGOAL_TAC;
  REWRITE_TAC[FINITE_DELETE;HAS_SIZE ];
  ASM_REWRITE_TAC[];
  REWR 3;
  IMATCH_MP_TAC  (TAUT `(a /\ b) ==> (b /\ a)`);
  SUBCONJ_TAC;
  IMATCH_MP_TAC  (ARITH_RULE `(SUC x = SUC y) ==> (x = y)`);
  COPY 3;
  UND 3;
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  IMATCH_MP_TAC  CARD_DELETE_CHOICE;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC  (TAUT `(b ==> ~a ) ==> (a ==> ~b)`);
  DISCH_THEN (fun t-> ASM_REWRITE_TAC[t;CARD_CLAUSES]);
  DISCH_TAC;
  REWR 0;
  CHO 0;
  ALL_TAC; (* "ccx" *)
  TYPE_THEN `if (delta < (CHOICE X)) then delta else (CHOICE X)` EXISTS_TAC;
  (* REWRITE_TAC[min_real]; *)
  COND_CASES_TAC ;
  CONJ_TAC;
  UND 0;
  REWRITE_TAC[DELETE;IN ;IN_ELIM_THM' ];
  MESON_TAC[];
  GEN_TAC;
  UND 0;
  REWRITE_TAC[DELETE;IN ;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  TYPE_THEN  `x = CHOICE X` ASM_CASES_TAC ;
  ASM_REWRITE_TAC[];
  UND 6;
  REAL_ARITH_TAC;
  ASM_MESON_TAC[];
  SUBCONJ_TAC;
  IMATCH_MP_TAC  (REWRITE_RULE[IN ] CHOICE_DEF);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `x = CHOICE X` ASM_CASES_TAC ;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  UND 0;
    REWRITE_TAC[DELETE;IN ;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  TYPE_THEN `x` (USE 11 o SPEC);
  REWR 11;
  UND 11;
  UND 6;
  REAL_ARITH_TAC;
  ]);;

  (* }}} *)

let min_finite_delta = prove_by_refinement(
  `!c X.  (FINITE X) /\ ( !x. (X x) ==> (c <. x) ) ==>
     (?delta. (c <. delta) /\ (!x. (X x) ==> (delta <=. x)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:678:4:min_finite_delta:0", {miz|!(c:real) (X:real->bool).
    (FINITE:(real->bool)->bool) (X:real->bool) /\
    (!(x:real).
         (X:real->bool) (x:real)
         ==> (real_lt:real->real->bool) (c:real) (x:real))
    ==> (?(delta:real).
             (real_lt:real->real->bool) (c:real) (delta:real) /\
             (!(x:real).
                  (X:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (delta:real) (x:real))) [1]
proof
  !(c:real) (X:real->bool).
      (FINITE:(real->bool)->bool) (X:real->bool)
      ==> (!(x:real).
               (X:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (c:real) (x:real))
      ==> (?(delta:real).
               (real_lt:real->real->bool) (c:real) (delta:real) /\
               (!(x:real).
                    (X:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (delta:real)
                        (x:real))) [2]
  proof
    let c be real;
    let X be real->bool;
    assume (FINITE:(real->bool)->bool) (X:real->bool) [3];
    assume !(x:real).
               (X:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (c:real) (x:real) [4];
    ~((X:real->bool) = {})
    ==> (?(delta:real).
             (real_lt:real->real->bool) (c:real) (delta:real) /\
             (!(x:real).
                  (X:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (delta:real) (x:real))) [5]
    proof
      assume ~((X:real->bool) = {}) [6];
      (FINITE:(real->bool)->bool) (X:real->bool) /\
      ~((X:real->bool) = {})
      ==> (?(delta:real).
               (real_lt:real->real->bool) (c:real) (delta:real) /\
               (!(x:real).
                    (X:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (delta:real)
                        (x:real))) [7]
      proof
        assume (FINITE:(real->bool)->bool) (X:real->bool) /\
               ~((X:real->bool) = {}) [8];
        (?(delta:real).
             (X:real->bool) (delta:real) /\
             (!(x:real).
                  (X:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (delta:real) (x:real)))
        ==> (?(delta:real).
                 (real_lt:real->real->bool) (c:real) (delta:real) /\
                 (!(x:real).
                      (X:real->bool) (x:real)
                      ==> (real_le:real->real->bool) (delta:real)
                          (x:real))) [9]
        proof
          assume ?(delta:real).
                   (X:real->bool) (delta:real) /\
                   (!(x:real).
                        (X:real->bool) (x:real)
                        ==> (real_le:real->real->bool) (delta:real)
                            (x:real)) [10];
          !(delta:real).
              (X:real->bool) (delta:real) /\
              (!(x:real).
                   (X:real->bool) (x:real)
                   ==> (real_le:real->real->bool) (delta:real) (x:real))
              ==> (?(delta:real).
                       (real_lt:real->real->bool) (c:real) (delta:real) /\
                       (!(x:real).
                            (X:real->bool) (x:real)
                            ==> (real_le:real->real->bool) (delta:real)
                                (x:real))) [11]
          proof
            let delta be real;
            assume (X:real->bool) (delta:real) /\
                   (!(x:real).
                        (X:real->bool) (x:real)
                        ==> (real_le:real->real->bool) (delta:real)
                            (x:real)) [12];
            (real_lt:real->real->bool) (c:real) (delta:real) [13]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC []),4,12;
            (real_lt:real->real->bool) (c:real) (delta:real) /\
            (!(x:real).
                 (X:real->bool) (x:real)
                 ==> (real_le:real->real->bool) (delta:real) (x:real)) [14]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),4,12,13;
            ?(delta:real).
                (real_lt:real->real->bool) (c:real) (delta:real) /\
                (!(x:real).
                     (X:real->bool) (x:real)
                     ==> (real_le:real->real->bool) (delta:real)
                         (x:real)) [15]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (TYPE_THEN (parse_term "delta") EXISTS_TAC),4,12,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,15;
          ?(delta:real).
              (real_lt:real->real->bool) (c:real) (delta:real) /\
              (!(x:real).
                   (X:real->bool) (x:real)
                   ==> (real_le:real->real->bool) (delta:real) (x:real)) [16]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (CHO 0),4,10,11;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,10,16;
        ?(delta:real).
            (real_lt:real->real->bool) (c:real) (delta:real) /\
            (!(x:real).
                 (X:real->bool) (x:real)
                 ==> (real_le:real->real->bool) (delta:real) (x:real)) [17]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 0 (MATCH_MP min_finite)),4,8,9;
      qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,8,17;
      ?(delta:real).
          (real_lt:real->real->bool) (c:real) (delta:real) /\
          (!(x:real).
               (X:real->bool) (x:real)
               ==> (real_le:real->real->bool) (delta:real) (x:real)) [18]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (JOIN 0 2),4,3,6,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,6,18;
    ~ ~((X:real->bool) = {})
    ==> (?(delta:real).
             (real_lt:real->real->bool) (c:real) (delta:real) /\
             (!(x:real).
                  (X:real->bool) (x:real)
                  ==> (real_le:real->real->bool) (delta:real) (x:real))) [19]
    proof
      assume ~ ~((X:real->bool) = {}) [20];
      (X:real->bool) = {}
      ==> (?(delta:real).
               (real_lt:real->real->bool) (c:real) (delta:real) /\
               (!(x:real).
                    (X:real->bool) (x:real)
                    ==> (real_le:real->real->bool) (delta:real)
                        (x:real))) [21]
      proof
        assume (X:real->bool) = {} [22];
        (real_lt:real->real->bool) (c:real)
        ((real_add:real->real->real) (c:real)
        ((real_of_num:num->real)1)) [23]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (REAL_ARITH_TAC),4,3,22;
        ?(delta:real). (real_lt:real->real->bool) (c:real) (delta:real) [24]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (TYPE_THEN (parse_term "c +. (&.1)") EXISTS_TAC),4,3,22,23;
        ?(delta:real).
            (real_lt:real->real->bool) (c:real) (delta:real) /\
            (!(x:real).
                 (X:real->bool) (x:real)
                 ==> (real_le:real->real->bool) (delta:real) (x:real)) [25]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASM_REWRITE_TAC [EMPTY]),4,3,22,24;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,22,25;
      ?(delta:real).
          (real_lt:real->real->bool) (c:real) (delta:real) /\
          (!(x:real).
               (X:real->bool) (x:real)
               ==> (real_le:real->real->bool) (delta:real) (x:real)) [26]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWR 2),4,3,20,21;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,20,26;
    ?(delta:real).
        (real_lt:real->real->bool) (c:real) (delta:real) /\
        (!(x:real).
             (X:real->bool) (x:real)
             ==> (real_le:real->real->bool) (delta:real) (x:real)) [27]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (TYPE_THEN (parse_term "~(X = EMPTY)") ASM_CASES_TAC),4,3,5,19;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let union_closed_interval = prove_by_refinement(
  `!a b c. (a <=. b) /\ (b <=. c) ==>
    ({x | a <= x /\ x < b} UNION {x | b <= x /\ x <= c} =
     { x | a <= x /\ x <= c})`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:698:4:union_closed_interval:0", {miz|forall a b c.
    a <= b /\ b <= c
    ==> {x | a <= x /\ x < b} UNION {x | b <= x /\ x <= c} =
        {x | a <= x /\ x <= c}
proof
  let a b c be real;
  assume a <= b /\ b <= c [hyp];
  b <= c
  ==> a <= b
  ==> (forall x.
           a <= x /\ x < b \/ b <= x /\ x <= c <=> a <= x /\ x <= c) [sufficient5] by REAL_ARITH_TAC;
  a <= b
  ==> (forall x.
           a <= x /\ x < b \/ b <= x /\ x <= c <=> a <= x /\ x <= c) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
  forall x. a <= x /\ x < b \/ b <= x /\ x <= c <=> a <= x /\ x <= c [sufficient3] by MATCH_MP_TAC, sufficient4, hyp;
  forall x.
      {x | a <= x /\ x < b \/ b <= x /\ x <= c} x <=>
      {x | a <= x /\ x <= c} x [sufficient2] by REWRITE_TAC [IN_ELIM_THM'], sufficient3;
  {x | a <= x /\ x < b \/ b <= x /\ x <= c} = {x | a <= x /\ x <= c} [sufficient] by IMATCH_MP_TAC EQ_EXT, hyp, sufficient2;
qed by REWRITE_TAC [UNION; IN; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let real_half_LT = prove_by_refinement(
  `!x y z. ((x < z/(&.2)) /\ (y < z/(&.2)) ==> (x + y < z))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:714:4:real_half_LT:0", {miz|forall x y z. x < z / &2 /\ y < z / &2 ==> x + y < z
proof
  let x y z be real;
  assume x < z / &2 /\ y < z / &2 [hyp];
  y < z / &2 ==> x < z / &2 ==> x + y < z / &2 + z / &2 [sufficient3] by REAL_ARITH_TAC;
  x < z / &2 ==> x + y < z / &2 + z / &2 [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  x + y < z / &2 + z / &2 [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_HALF_DOUBLE], hyp, sufficient;
|miz}))]);;
  (* }}} *)

let real_half_LE = prove_by_refinement(
  `!x y z. ((x < z/(&.2)) /\ (y <= z/(&.2)) ==> (x + y < z))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:726:4:real_half_LE:0", {miz|forall x y z. x < z / &2 /\ y <= z / &2 ==> x + y < z
proof
  let x y z be real;
  assume x < z / &2 /\ y <= z / &2 [hyp];
  y <= z / &2 ==> x < z / &2 ==> x + y < z / &2 + z / &2 [sufficient3] by REAL_ARITH_TAC;
  x < z / &2 ==> x + y < z / &2 + z / &2 [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  x + y < z / &2 + z / &2 [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_HALF_DOUBLE], hyp, sufficient;
|miz}))]);;
  (* }}} *)

let real_half_EL = prove_by_refinement(
  `!x y z. ((x <= z/(&.2)) /\ (y < z/(&.2)) ==> (x + y < z))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:738:4:real_half_EL:0", {miz|forall x y z. x <= z / &2 /\ y < z / &2 ==> x + y < z
proof
  let x y z be real;
  assume x <= z / &2 /\ y < z / &2 [hyp];
  y < z / &2 ==> x <= z / &2 ==> x + y < z / &2 + z / &2 [sufficient3] by REAL_ARITH_TAC;
  x <= z / &2 ==> x + y < z / &2 + z / &2 [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  x + y < z / &2 + z / &2 [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_HALF_DOUBLE], hyp, sufficient;
|miz}))]);;
  (* }}} *)

let real_half_LLE = prove_by_refinement(
  `!x y z. ((x <= z/(&.2)) /\ (y <= z/(&.2)) ==> (x + y <= z))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:750:4:real_half_LLE:0", {miz|forall x y z. x <= z / &2 /\ y <= z / &2 ==> x + y <= z
proof
  let x y z be real;
  assume x <= z / &2 /\ y <= z / &2 [hyp];
  y <= z / &2 ==> x <= z / &2 ==> x + y <= z / &2 + z / &2 [sufficient3] by REAL_ARITH_TAC;
  x <= z / &2 ==> x + y <= z / &2 + z / &2 [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  x + y <= z / &2 + z / &2 [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
qed by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_HALF_DOUBLE], hyp, sufficient;
|miz}))]);;
  (* }}} *)

let interval_finite = prove_by_refinement(
  `!N. FINITE {x | ?j. (abs x = &.j) /\ (j <=| N)}`,
  (* {{{ proof *)
  [
  GEN_TAC;
  ABBREV_TAC `inter = {n | n <=| N}`;
  SUBGOAL_TAC `FINITE {y | ?x. (x IN inter /\ (y = (&. x)))}`;
  MATCH_MP_TAC FINITE_IMAGE_EXPAND;
  EXPAND_TAC "inter";
  REWRITE_TAC[FINITE_NUMSEG_LE];
  SUBGOAL_TAC `FINITE {y | ?x. (x IN inter /\ (y = --.(&. x)))}`;
  MATCH_MP_TAC FINITE_IMAGE_EXPAND;
  EXPAND_TAC "inter";
  REWRITE_TAC[FINITE_NUMSEG_LE];
  DISCH_ALL_TAC;
  JOIN 1 2;
  USE 1 (REWRITE_RULE[GSYM FINITE_UNION]);
  UND 1;
  SUBGOAL_TAC `!a b. ((a:real->bool) = b) ==> (FINITE a ==> FINITE b)`;
  REP_GEN_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  DISCH_THEN (fun t-> MATCH_MP_TAC t);
  MATCH_MP_TAC EQ_EXT;
  X_GEN_TAC `c:real`;
  REWRITE_TAC[IN_ELIM_THM';UNION];
  EXPAND_TAC "inter";
  REWRITE_TAC[IN_ELIM_THM'];
  REWRITE_TAC[real_abs];
  EQ_TAC;
  MATCH_MP_TAC (TAUT `(a==>b) /\ (c==>b) ==> (a \/ c ==> b)`);
  CONJ_TAC;
  DISCH_THEN CHOOSE_TAC;
  AND 1;
  ASM_REWRITE_TAC[];
  EXISTS_TAC `x:num`;
  ASM_REWRITE_TAC [REAL_LE;LE_0];
  DISCH_THEN CHOOSE_TAC;
  AND 1;
  EXISTS_TAC `x:num`;
  ASM_REWRITE_TAC[REAL_NEG_NEG];
  COND_CASES_TAC;
  UND 3;
  REDUCE_TAC;
  ARITH_TAC;
  REDUCE_TAC;
  DISCH_THEN CHOOSE_TAC;
  AND 1;
  UND 2;
  COND_CASES_TAC;
  ASM_MESON_TAC[];
  DISCH_TAC;
  DISJ2_TAC;
  EXISTS_TAC `j:num`;
  ASM_REWRITE_TAC[];
  UND 3;
  REAL_ARITH_TAC;
  ]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Euclidean Space *)
(* ------------------------------------------------------------------ *)

let euclid_add_closure = prove_by_refinement(
  `!f g n. (euclid n f) /\ (euclid n g) ==> (euclid n (f + g))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:826:4:euclid_add_closure:0", {miz|forall f g n. euclid n f /\ euclid n g ==> euclid n (euclid_plus f g)
proof
  forall f g n.
      (forall m. n <=| m ==> f m = &0) /\
      (forall m. n <=| m ==> g m = &0)
      ==> (forall m. n <=| m ==> f m + g m = &0) [sufficient] by ASM_MESON_TAC [REAL_ARITH `&0 +. (&.0) = (&.0)`];
qed by REWRITE_TAC [euclid; euclid_plus], sufficient;
|miz}))]);;
(* }}} *)

let euclid_scale_closure = prove_by_refinement(
  `!n t f. (euclid n f) ==> (euclid n ((t:real) *# f))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:835:4:euclid_scale_closure:0", {miz|forall n t f. euclid n f ==> euclid n (t *# f)
proof
  forall n t f.
      (forall m. n <=| m ==> f m = &0)
      ==> (forall m. n <=| m ==> t * f m = &0) [sufficient] by MESON_TAC [REAL_ARITH `t *.(&.0) = (&.0)`];
qed by REWRITE_TAC [euclid; euclid_scale], sufficient;
|miz}))]);;
(* }}} *)

let euclid_neg_closure = prove_by_refinement(
  `!f n. (euclid n f) ==> (euclid n (-- f))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:844:4:euclid_neg_closure:0", {miz|forall f n. euclid n f ==> euclid n (--f)
proof
  forall f n.
      (forall m. n <=| m ==> f m = &0)
      ==> (forall m. n <=| m ==> --f m = &0) [sufficient]
  proof
    let f be num->real;
    let n be num;
    assume forall m. n <=| m ==> f m = &0 [hyp];
  qed by ASM_REWRITE_TAC [REAL_ARITH `(--x = &.0) <=> (x = &.0)`], hyp;
qed by REWRITE_TAC [euclid; euclid_neg], sufficient;
|miz}))]);;

(* }}} *)

let euclid_sub_closure = prove_by_refinement(
  `!f g n. (euclid n f ) /\ (euclid n g) ==> (euclid n (f - g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:856:4:euclid_sub_closure:0", {miz|forall f g n. euclid n f /\ euclid n g ==> euclid n (euclid_minus f g)
proof
  forall f g n.
      (forall m. n <=| m ==> f m = &0) /\
      (forall m. n <=| m ==> g m = &0)
      ==> (forall m. n <=| m ==> f m - g m = &0) [sufficient] by ASM_MESON_TAC [REAL_ARITH `&.0 -. (&.0) = (&.0)`];
qed by REWRITE_TAC [euclid; euclid_minus], sufficient;
|miz}))]);;

(* }}} *)

let neg_dim = prove_by_refinement(
  `!f n. (euclid n f) = (euclid n (--f))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:867:4:neg_dim:0", {miz|forall f n. euclid n f <=> euclid n (--f)
proof
  let f be num->real;
  let n be num;
  euclid n f ==> euclid n (--f) [forward] by REWRITE_TAC [euclid_neg_closure];
  euclid n (--f) ==> euclid n f [backward]
  proof
    (forall m. n <=| m ==> --f m = &0) ==> (forall m. n <=| m ==> f m = &0) [sufficient]
    proof
      assume forall m. n <=| m ==> --f m = &0 [hyp];
    qed by ONCE_REWRITE_TAC [REAL_ARITH `(x = &.0) <=> (--x = &.0)`], hyp;
  qed by REWRITE_TAC [euclid; euclid_neg], sufficient;
qed by EQ_TAC, forward, backward;
|miz}))]);;

(* }}} *)

let euclid_updim = prove_by_refinement (
 `!f m n. (m <=| n) /\ (euclid m f) ==> (euclid n f)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:883:4:euclid_updim:0", {miz|forall f m n. m <=| n /\ euclid m f ==> euclid n f
proof
  forall f m n.
      m <=| n /\ (forall m'. m <=| m' ==> f m' = &0)
      ==> (forall m. n <=| m ==> f m = &0) [sufficient] by MESON_TAC [LE_TRANS];
qed by REWRITE_TAC [euclid], sufficient;
|miz}))]);;
(* }}} *)

let euclidean_add_closure = prove_by_refinement(
 `!f g. (euclidean f) /\ (euclidean g) ==> (euclidean (f+g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:892:4:euclidean_add_closure:0", {miz|!(f:num->real) (g:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real)
    ==> (euclid'euclidean:(num->real)->bool)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [1]
proof
  !(f:num->real) (g:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                (f:num->real)
               (g:num->real))) [2]
  proof
    let f g be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real) [4];
    !(n:num).
        (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
        ==> (?(n:num).
                 (euclid'euclid:num->(num->real)->bool) (n:num)
                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                  (f:num->real)
                 (g:num->real))) [5]
    proof
      let n be num;
      assume (euclid'euclid:num->(num->real)->bool) (n:num)
             (f:num->real) [6];
      !(n':num).
          (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
          ==> (?(n:num).
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    (f:num->real)
                   (g:num->real))) [7]
      proof
        let n' be num;
        assume (euclid'euclid:num->(num->real)->bool) (n':num)
               (g:num->real) [8];
        (n:num) <= (n:num) + (n':num)
        ==> (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [9]
        proof
          assume (n:num) <= (n:num) + (n':num) [10];
          (n':num) <= (n:num) + (n':num)
          ==> (euclid'euclid:num->(num->real)->bool)
              ((n:num) + (n':num))
              ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
               (f:num->real)
              (g:num->real)) [11]
          proof
            assume (n':num) <= (n:num) + (n':num) [12];
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [13]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_MESON_TAC [euclid_add_closure; euclid_updim]),6,8,10,12;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),6,8,10,12,13;
          (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real)) [14]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "n' <=| n+n'"))),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),6,8,10,14;
        (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [15]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "n <=| n+n'"))),6,8,9;
        ?(n:num).
            (euclid'euclid:num->(num->real)->bool) (n:num)
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [16]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "n+|n'")),6,8,15;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),6,8,16;
      ?(n:num).
          (euclid'euclid:num->(num->real)->bool) (n:num)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real)) [17]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC),4,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,6,17;
    ?(n:num).
        (euclid'euclid:num->(num->real)->bool) (n:num)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [18]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "euclid") CHOOSE_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,18;
  !(f:num->real) (g:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                (f:num->real)
               (g:num->real))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),19;
|miz}))]);;

(* }}} *)

let euclidean_sub_closure = prove_by_refinement(
  `!f g. (euclidean f) /\ (euclidean g) ==> (euclidean (f-g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:909:4:euclidean_sub_closure:0", {miz|!(f:num->real) (g:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real)
    ==> (euclid'euclidean:(num->real)->bool)
        ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [1]
proof
  !(f:num->real) (g:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
                (f:num->real)
               (g:num->real))) [2]
  proof
    let f g be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real) [4];
    !(n:num).
        (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
        ==> (?(n:num).
                 (euclid'euclid:num->(num->real)->bool) (n:num)
                 ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
                  (f:num->real)
                 (g:num->real))) [5]
    proof
      let n be num;
      assume (euclid'euclid:num->(num->real)->bool) (n:num)
             (f:num->real) [6];
      !(n':num).
          (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
          ==> (?(n:num).
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
                    (f:num->real)
                   (g:num->real))) [7]
      proof
        let n' be num;
        assume (euclid'euclid:num->(num->real)->bool) (n':num)
               (g:num->real) [8];
        (n:num) <= (n:num) + (n':num)
        ==> (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [9]
        proof
          assume (n:num) <= (n:num) + (n':num) [10];
          (n':num) <= (n:num) + (n':num)
          ==> (euclid'euclid:num->(num->real)->bool)
              ((n:num) + (n':num))
              ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
               (f:num->real)
              (g:num->real)) [11]
          proof
            assume (n':num) <= (n:num) + (n':num) [12];
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [13]
              by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"; "Z-2"; "Z-3"] (ASM_MESON_TAC [euclid_sub_closure; euclid_updim]),6,8,10,12;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),6,8,10,12,13;
          (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real)) [14]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "n' <=| n+n'"))),6,8,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),6,8,10,14;
        (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
        ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [15]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "n <=| n+n'"))),6,8,9;
        ?(n:num).
            (euclid'euclid:num->(num->real)->bool) (n:num)
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real)) [16]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (EXISTS_TAC (parse_term "n+|n'")),6,8,15;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),6,8,16;
      ?(n:num).
          (euclid'euclid:num->(num->real)->bool) (n:num)
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real)) [17]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC),4,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,6,17;
    ?(n:num).
        (euclid'euclid:num->(num->real)->bool) (n:num)
        ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real)) [18]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "euclid") CHOOSE_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,18;
  !(f:num->real) (g:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
                (f:num->real)
               (g:num->real))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),19;
|miz}))]);;

(* }}} *)

let euclidean_scale_closure = prove_by_refinement(
  `!s f. (euclidean f) ==> (euclidean (s *# f))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:926:4:euclidean_scale_closure:0", {miz|forall s f. euclidean f ==> euclidean (s *# f)
proof
  forall s f. (exists n. euclid n f) ==> (exists n. euclid n (s *# f)) [sufficient]
  proof
    let s be real;
    let f be num->real;
    assume exists n. euclid n f [given];
    consider n such that euclid n f [given_fact] by MESON_TAC, given;
    euclid n (s *# f) [sufficient2] by ASM_MESON_TAC [euclid_scale_closure], given_fact;
  qed by EXISTS_TAC `n:num`, given_fact, sufficient2;
qed by REWRITE_TAC [euclidean], sufficient;
|miz}))]);;
(* }}} *)

let euclidean_neg_closure = prove_by_refinement(
  `!f. (euclidean f) ==> (euclidean (-- f))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:938:4:euclidean_neg_closure:0", {miz|forall f. euclidean f ==> euclidean (--f)
proof
  forall f. (exists n. euclid n f) ==> (exists n. euclid n (--f)) [sufficient]
  proof
    let f be num->real;
    assume exists n. euclid n f [given];
    consider n such that euclid n f [given_fact] by MESON_TAC, given;
    euclid n (--f) [sufficient2] by ASM_MESON_TAC [euclid_neg_closure], given_fact;
  qed by EXISTS_TAC `n:num`, given_fact, sufficient2;
qed by REWRITE_TAC [euclidean], sufficient;
|miz}))]);;
(* }}} *)

let euclid_add_comm = prove_by_refinement(
  `!(f:num->real) g. (f + g = g + f)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:950:4:euclid_add_comm:0", {miz|forall f g. euclid_plus f g = euclid_plus g f by REWRITE_TAC [euclid_plus; REAL_ARITH `a+.b = b+.a`];
|miz}))]);;
(* }}} *)

let euclid_add_assoc = prove_by_refinement(
  `!(f:num->real) g h. (f + g)+h = f + g + h`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:958:4:euclid_add_assoc:0", {miz|forall f g h.
    euclid_plus (euclid_plus f g) h = euclid_plus f (euclid_plus g h) by REWRITE_TAC [euclid_plus; REAL_ARITH `(a+.b)+.c = a+b+c`];
|miz}))]);;
(* }}} *)

let euclid_lzero = prove_by_refinement(
  `!f. euclid0 + f = f`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:966:4:euclid_lzero:0", {miz|forall f. euclid_plus euclid0 f = f
proof
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    ((((=) :(num->real)->(num->real)->bool)
      (\(i :num). ((f :num->real) (i :num)))) (f :num->real)))) [sufficient] by ACCEPT_TAC
    (INST_TYPE
       [((parse_type "num"), (parse_type "A"));
       ((parse_type "real"), (parse_type "B"))] ETA_AX);
qed by REWRITE_TAC [euclid_plus; euclid0; REAL_ARITH `&.0+a=a`], sufficient;
|miz}))]);;
(* }}} *)

let euclid_rzero = prove_by_refinement(
  `!f. f + euclid0  = f`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:975:4:euclid_rzero:0", {miz|forall f. euclid_plus f euclid0 = f
proof
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    ((((=) :(num->real)->(num->real)->bool)
      (\(i :num). ((f :num->real) (i :num)))) (f :num->real)))) [sufficient] by ACCEPT_TAC
    (INST_TYPE
       [((parse_type "num"), (parse_type "A"));
       ((parse_type "real"), (parse_type "B"))] ETA_AX);
qed by REWRITE_TAC [euclid_plus; euclid0; REAL_ARITH `a+(&.0)=a`], sufficient;
|miz}))]);;
(* }}} *)

let euclid_ldistrib = prove_by_refinement(
  `!f g r. r *# (f + g) = (r *# f) + (r *# g)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:984:4:euclid_ldistrib:0", {miz|forall f g r. r *# euclid_plus f g = euclid_plus (r *# f) (r *# g) by REWRITE_TAC
  [euclid_plus; euclid_scale; REAL_ARITH `a*(b+.c)=a*b+a*c`];
|miz}))]);;
(* }}} *)

let euclid_rdistrib = prove_by_refinement(
  `!f r s.  (r+s)*# f  = (r *# f) + (s *# f)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:992:4:euclid_rdistrib:0", {miz|forall f r s. (r + s) *# f = euclid_plus (r *# f) (s *# f) by REWRITE_TAC
  [euclid_plus; euclid_scale; REAL_ARITH `(a+b)*c= a*c+b*c`];
|miz}))]);;
(* }}} *)

let euclid_scale_act = prove_by_refinement(
  `!r s f. r *# (s *# f) = (r *s) *# f`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1000:4:euclid_scale_act:0", {miz|forall r s f. r *# s *# f = (r * s) *# f by REWRITE_TAC [euclid_scale; REAL_ARITH `(a*b)*c = a*(b*c)`];
|miz}))]);;
(* }}} *)

let euclid_scale_one = prove_by_refinement(
  `!f. (&.1) *# f = f`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1008:4:euclid_scale_one:0", {miz|forall f. &1 *# f = f
proof
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    ((((=) :(num->real)->(num->real)->bool)
      (\(i :num). ((f :num->real) (i :num)))) (f :num->real)))) [sufficient2] by MESON_TAC [ETA_AX];
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    ((((=) :(num->real)->(num->real)->bool)
      (\(i :num).
       (((real_mul :real->real->real)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((f :num->real) (i :num))))) (f :num->real)))) [sufficient] by REDUCE_TAC, sufficient2;
qed by REWRITE_TAC [euclid_scale], sufficient;
|miz}))]);;
(* }}} *)

let euclid_neg_sum = prove_by_refinement(
  `!x y .  euclid_minus (--x) (--y) = -- (euclid_minus x y)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1018:4:euclid_neg_sum:0", {miz|forall x y. euclid_minus (--x) (--y) = --euclid_minus x y
proof
  (((!) :((num->real)->bool)->bool)
   (\(x :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(y :num->real).
      ((((=) :(num->real)->(num->real)->bool)
        (\(i :num).
         (((real_sub :real->real->real)
           ((real_neg :real->real) ((x :num->real) (i :num))))
          ((real_neg :real->real) ((y :num->real) (i :num))))))
       (\(i :num).
        ((real_neg :real->real)
         (((real_sub :real->real->real) ((x :num->real) (i :num)))
          ((y :num->real) (i :num)))))))))) [sufficient]
  proof
    let x y be num->real;
    forall x'. --x x' - --y x' = --(x x' - y x') [sufficient3] by REAL_ARITH_TAC;
    forall x'. (\i. --x i - --y i) x' = (\i. --(x i - y i)) x' [sufficient2] by BETA_TAC, sufficient3;
  qed by IMATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [euclid_neg; euclid_minus], sufficient;
|miz}))]);;
  (* }}} *)

let trivial_lin_combo = prove_by_refinement(
  `!x t.  ((t *# x) + (&.1 - t) *# x = x)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1030:4:trivial_lin_combo:0", {miz|forall x t. euclid_plus (t *# x) ((&1 - t) *# x) = x
proof
  let x be num->real;
  let t be real;
  forall x'. t * x x' + (&1 - t) * x x' = x x' [sufficient3] by REAL_ARITH_TAC;
  forall x'. (\i. t * x i + (&1 - t) * x i) x' = x x' [sufficient2] by BETA_TAC, sufficient3;
  (\i. t * x i + (&1 - t) * x i) = x [sufficient] by IMATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [euclid_plus; euclid_scale], sufficient;
|miz}))]);;
  (* }}} *)


(* DOT PRODUCT  *)

let dot_euclid = prove_by_refinement(
 `!p f g. (euclid p f) /\ (euclid p g) ==>
   (dot f g = sum (0,p) (\i. (f i)* (g i)))`,
(* {{{ *)

  [
  REWRITE_TAC[dot];
    LET_TAC;
  REPEAT GEN_TAC;
  ABBREV_TAC `(P:num->bool) = \m. (euclid m f) /\ (euclid m g)`;
  DISCH_ALL_TAC;
  SUBGOAL_TAC `(P:num->bool) (p:num)`;
  EXPAND_TAC "P";
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  SUBGOAL_TAC `min_num P <=| p`;
  ASM_MESON_TAC[min_least];
  DISCH_TAC;
  SUBGOAL_TAC
    `euclid (min_num (P:num->bool)) f /\ (euclid (min_num (P:num->bool)) g)`;
  ASM_MESON_TAC[min_least];
  DISCH_ALL_TAC;
  ABBREV_TAC `q = min_num P`;
  MP_TAC (SPECL [`q:num`;`p:num`] LE_EXISTS);
  ASM_REWRITE_TAC[];
  DISCH_THEN CHOOSE_TAC;
  ASM_REWRITE_TAC[GSYM SUM_TWO];
  MATCH_MP_TAC (REAL_ARITH `(u = (&.0)) ==> (x = x + u)`);
  SUBGOAL_THEN `!n. n>=| q  ==> ((\i. f i *. g i) n = (&.0))` (fun th -> MATCH_MP_TAC (MATCH_MP SUM_ZERO th));
  GEN_TAC THEN BETA_TAC;
  DISCH_TAC;
  SUBGOAL_THEN `(f:num->real) n = (&.0)` (fun th -> REWRITE_TAC[th;REAL_ARITH `(&.0)*.a =(&.0)`]);
  UNDISCH_TAC `euclid q f`;
  UNDISCH_TAC `n >=| q`;
  MESON_TAC[euclid;ARITH_RULE `(a<=|b) <=> (b >=| a)`];
  ACCEPT_TAC (ARITH_RULE `q >=| q`);
  ]);;

(* }}} *)

let dot_updim = prove_by_refinement (
 `!f g m n. (m <=|n) /\ (euclid m f) /\ (euclid m g) ==>
   (dot f g = sum (0,n) (\i. (f i)* (g i)))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1084:4:dot_updim:0", {miz|forall f g m n.
    m <=| n /\ euclid m f /\ euclid m g
    ==> dot f g = sum (0,n) (\i. f i * g i)
proof
  let f g be num->real;
  let m n be num;
  assume m <=| n /\ euclid m f /\ euclid m g [hyp];
  euclid n f /\ euclid n g [first] by ASM_MESON_TAC [euclid_updim], hyp;
  euclid n f /\ euclid n g ==> dot f g = sum (0,n) (\i. f i * g i) [second] by MATCH_ACCEPT_TAC dot_euclid, hyp;
qed by SUBGOAL_TAC `(euclid n f) /\ (euclid n g)`, hyp, first, second;
|miz}))]
);;
(* }}} *)

let dot_nonneg = prove_by_refinement(
 `!f. (&.0 <= (dot f f))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1097:4:dot_nonneg:0", {miz|!(f:num->real).
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (f:num->real)) [1]
proof
  !(f:num->real).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((psum:num#num->(num->real)->real)
       (0,
        (min_num:(num->bool)->num)
        (\(m:num).
             (euclid'euclid:num->(num->real)->bool) (m:num)
             (f:num->real)))
      (\(i:num).
           (real_mul:real->real->real) ((f:num->real) (i:num))
           ((f:num->real) (i:num)))) [2]
  proof
    let f be num->real;
    !(n:num).
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((f:num->real) (n:num))
        ((f:num->real) (n:num))) [3] by REWRITE_TAC [REAL_LE_SQUARE];
    !(n:num).
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((\(i:num).
              (real_mul:real->real->real) ((f:num->real) (i:num))
              ((f:num->real) (i:num)))
        (n:num)) [4]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (BETA_TAC)),3;
    ((!(n:num).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((\(i:num).
                (real_mul:real->real->real) ((f:num->real) (i:num))
                ((f:num->real) (i:num)))
          (n:num)))
     ==> (!(m:num) (n:num).
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((psum:num#num->(num->real)->real) ((m:num),(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num))))))
    ==> (!(n:num).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num)))
             (n:num)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((psum:num#num->(num->real)->real)
         (0,
          (min_num:(num->bool)->num)
          (\(m:num).
               (euclid'euclid:num->(num->real)->bool) (m:num)
               (f:num->real)))
        (\(i:num).
             (real_mul:real->real->real) ((f:num->real) (i:num))
             ((f:num->real) (i:num)))) [5]
    proof
      assume (!(n:num).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((\(i:num).
               (real_mul:real->real->real) ((f:num->real) (i:num))
               ((f:num->real) (i:num)))
             (n:num)))
             ==> (!(m:num) (n:num).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((psum:num#num->(num->real)->real) ((m:num),(n:num))
             (\(i:num).
                  (real_mul:real->real->real) ((f:num->real) (i:num))
                  ((f:num->real) (i:num))))) [6];
      (!(n:num).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((\(i:num).
                 (real_mul:real->real->real) ((f:num->real) (i:num))
                 ((f:num->real) (i:num)))
           (n:num)))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((psum:num#num->(num->real)->real)
           (0,
            (min_num:(num->bool)->num)
            (\(m:num).
                 (euclid'euclid:num->(num->real)->bool) (m:num)
                 (f:num->real)))
          (\(i:num).
               (real_mul:real->real->real) ((f:num->real) (i:num))
               ((f:num->real) (i:num)))) [7]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT ["Z-0"] (ASM_MESON_TAC [])),6;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC)),6,7;
    (!(n:num).
         (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((\(i:num).
               (real_mul:real->real->real) ((f:num->real) (i:num))
               ((f:num->real) (i:num)))
         (n:num)))
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((psum:num#num->(num->real)->real)
         (0,
          (min_num:(num->bool)->num)
          (\(m:num).
               (euclid'euclid:num->(num->real)->bool) (m:num)
               (f:num->real)))
        (\(i:num).
             (real_mul:real->real->real) ((f:num->real) (i:num))
             ((f:num->real) (i:num)))) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC (parse_term "\\i. (f:num->real) i *. f i") SUM_POS))),5;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((psum:num#num->(num->real)->real)
     (0,
      (min_num:(num->bool)->num)
      (\(m:num).
           (euclid'euclid:num->(num->real)->bool) (m:num) (f:num->real)))
    (\(i:num).
         (real_mul:real->real->real) ((f:num->real) (i:num))
         ((f:num->real) (i:num)))) [9]
      by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_TAC (parse_term "(!n. (&.0 <=. (\\(i:num). f i *. f i) n))")),4,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),9;
  !(f:num->real).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      (let (n:num) =
           (min_num:(num->bool)->num)
           (\(m:num).
                (euclid'euclid:num->(num->real)->bool) (m:num)
                (f:num->real)) in
       (psum:num#num->(num->real)->real) (0,(n:num))
       (\(i:num).
            (real_mul:real->real->real) ((f:num->real) (i:num))
            ((f:num->real) (i:num)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (LET_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [dot]),10;
|miz}))]);;
(* }}} *)

let dot_comm = prove_by_refinement(
  `!f g. (dot f g = dot g f)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1111:4:dot_comm:0", {miz|forall f g. dot f g = dot g f
proof
  forall f g.
      (let n = min_num (\m. euclid m f /\ euclid m g) in
       sum (0,n) (\i. f i * g i)) =
      (let n = min_num (\m. euclid m g /\ euclid m f) in
       sum (0,n) (\i. g i * f i)) [sufficient] by REWRITE_TAC
    [REAL_ARITH `a*.b = b*.a`;
    TAUT `a/\b <=> b/\a`];
qed by REWRITE_TAC [dot], sufficient;
|miz}))]);;
(* }}} *)

let dot_neg = prove_by_refinement(
  `!f g. (dot (--f) g) = --. (dot f g)`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1120:4:dot_neg:0", {miz|forall f g. dot (--f) g = --dot f g
proof
  forall f g.
      sum (0,min_num (\m. euclid m f /\ euclid m g)) (\i. --f i * g i) =
      sum (0,min_num (\m. euclid m f /\ euclid m g)) (\n. --(f n * g n)) [sufficient5]
  proof
    let f g be num->real;
    forall x. --f x * g x = --(f x * g x) [sufficient8]
    proof
      let x be num;
    qed by REWRITE_TAC [REAL_ARITH `(--x) * y = --. (x *y)`];
    forall x. (\i. --f i * g i) x = (\n. --(f n * g n)) x [sufficient7] by BETA_TAC, sufficient8;
    (\i. --f i * g i) = (\n. --(f n * g n)) [sufficient6] by MATCH_MP_TAC EQ_EXT, sufficient7;
  qed by AP_TERM_TAC, sufficient6;
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(g :num->real).
      ((((=) :real->real->bool)
        (((psum :num#num->(num->real)->real)
          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
           ((min_num :(num->bool)->num)
            (\(m :num).
             ((((/\) :bool->bool->bool)
               (((euclid'euclid :num->(num->real)->bool) (m :num))
                (f :num->real)))
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (g :num->real)))))))
         (\(i :num).
          (((real_mul :real->real->real)
            (((euclid'euclid_neg :(num->real)->num->real) (f :num->real))
             (i :num))) ((g :num->real) (i :num))))))
       (((psum :num#num->(num->real)->real)
         ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
          ((min_num :(num->bool)->num)
           (\(m :num).
            ((((/\) :bool->bool->bool)
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (f :num->real)))
             (((euclid'euclid :num->(num->real)->bool) (m :num))
              (g :num->real)))))))
        (\(n :num).
         ((real_neg :real->real)
          ((\(i :num).
            (((real_mul :real->real->real) ((f :num->real) (i :num)))
             ((g :num->real) (i :num)))) (n :num)))))))))) [sufficient4] by REWRITE_TAC [euclid_neg], sufficient5;
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(g :num->real).
      ((((=) :real->real->bool)
        (((psum :num#num->(num->real)->real)
          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
           ((min_num :(num->bool)->num)
            (\(m :num).
             ((((/\) :bool->bool->bool)
               (((euclid'euclid :num->(num->real)->bool) (m :num))
                (f :num->real)))
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (g :num->real)))))))
         (\(i :num).
          (((real_mul :real->real->real)
            (((euclid'euclid_neg :(num->real)->num->real) (f :num->real))
             (i :num))) ((g :num->real) (i :num))))))
       ((real_neg :real->real)
        (((psum :num#num->(num->real)->real)
          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
           ((min_num :(num->bool)->num)
            (\(m :num).
             ((((/\) :bool->bool->bool)
               (((euclid'euclid :num->(num->real)->bool) (m :num))
                (f :num->real)))
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (g :num->real)))))))
         (\(i :num).
          (((real_mul :real->real->real) ((f :num->real) (i :num)))
           ((g :num->real) (i :num))))))))))) [sufficient3] by ONCE_REWRITE_TAC [GSYM SUM_NEG], sufficient4;
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(g :num->real).
      ((((=) :real->real->bool)
        (((psum :num#num->(num->real)->real)
          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
           ((min_num :(num->bool)->num)
            (\(m :num).
             ((((/\) :bool->bool->bool)
               (((euclid'euclid :num->(num->real)->bool) (m :num))
                ((euclid'euclid_neg :(num->real)->num->real)
                 (f :num->real))))
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (g :num->real)))))))
         (\(i :num).
          (((real_mul :real->real->real)
            (((euclid'euclid_neg :(num->real)->num->real) (f :num->real))
             (i :num))) ((g :num->real) (i :num))))))
       ((real_neg :real->real)
        (((psum :num#num->(num->real)->real)
          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
           ((min_num :(num->bool)->num)
            (\(m :num).
             ((((/\) :bool->bool->bool)
               (((euclid'euclid :num->(num->real)->bool) (m :num))
                (f :num->real)))
              (((euclid'euclid :num->(num->real)->bool) (m :num))
               (g :num->real)))))))
         (\(i :num).
          (((real_mul :real->real->real) ((f :num->real) (i :num)))
           ((g :num->real) (i :num))))))))))) [sufficient2] by REWRITE_TAC [GSYM neg_dim], sufficient3;
  (((!) :((num->real)->bool)->bool)
   (\(f :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(g :num->real).
      ((((=) :real->real->bool)
        (((LET :(num->real)->num->real)
          (\(n :num).
           ((LET_END :real->real)
            (((psum :num#num->(num->real)->real)
              ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
               (n :num)))
             (\(i :num).
              (((real_mul :real->real->real)
                (((euclid'euclid_neg :(num->real)->num->real)
                  (f :num->real)) (i :num))) ((g :num->real) (i :num))))))))
         ((min_num :(num->bool)->num)
          (\(m :num).
           ((((/\) :bool->bool->bool)
             (((euclid'euclid :num->(num->real)->bool) (m :num))
              ((euclid'euclid_neg :(num->real)->num->real)
               (f :num->real))))
            (((euclid'euclid :num->(num->real)->bool) (m :num))
             (g :num->real)))))))
       ((real_neg :real->real)
        (((LET :(num->real)->num->real)
          (\(n :num).
           ((LET_END :real->real)
            (((psum :num#num->(num->real)->real)
              ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
               (n :num)))
             (\(i :num).
              (((real_mul :real->real->real) ((f :num->real) (i :num)))
               ((g :num->real) (i :num))))))))
         ((min_num :(num->bool)->num)
          (\(m :num).
           ((((/\) :bool->bool->bool)
             (((euclid'euclid :num->(num->real)->bool) (m :num))
              (f :num->real)))
            (((euclid'euclid :num->(num->real)->bool) (m :num))
             (g :num->real)))))))))))) [sufficient] by LET_TAC, sufficient2;
qed by REWRITE_TAC [dot], sufficient;
|miz}))]);;
(* }}} *)

let dot_neg2 = prove_by_refinement(
  `!f g. (dot f (--g)) = --. (dot f g)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1138:4:dot_neg2:0", {miz|forall f g. dot f (--g) = --dot f g
proof
  forall f g. dot (--g) f = --dot g f [sufficient] by REWRITE_TAC [dot_neg];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;
(* }}} *)

let dot_scale = prove_by_refinement(
 `!n f g s. (euclid n f) /\ (euclid n g) ==>
  (dot (s *# f) g = s *. (dot f g))`,
(* {{{ *)
 [
 REWRITE_TAC[euclid_scale];
 REPEAT GEN_TAC;
   DISCH_THEN (fun th -> ASSUME_TAC th THEN ASSUME_TAC (MATCH_MP dot_euclid th));
   SUBGOAL_THEN (`euclid n (\ (i:num). (s *. f i) ) /\ (euclid n g)`) ASSUME_TAC;
 ASM_REWRITE_TAC[];
 ASSUME_TAC(REWRITE_RULE[euclid_scale](SPECL [`n:num`;`s:real`;`f:num->real`] euclid_scale_closure));
 ASM_MESON_TAC[];
 IMP_RES_THEN ASSUME_TAC dot_euclid;
 ASM_REWRITE_TAC[];
 REWRITE_TAC[GSYM SUM_CMUL];
 AP_TERM_TAC;
 MATCH_MP_TAC EQ_EXT;
 GEN_TAC;
 BETA_TAC;
 REWRITE_TAC[REAL_ARITH `a*.(b*.c) = (a*b)*c`];
 ]);;
(* }}} *)

let dot_scale_euclidean = prove_by_refinement(
  `!f g s. (euclidean f) /\ (euclidean g) ==>
  (dot (s *# f) g = s *. (dot f g))`,
(* {{{ *)

 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1170:4:dot_scale_euclidean:0", {miz|!(f:num->real) (g:num->real) (s:real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real)
    ==> (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
        (f:num->real))
        (g:num->real) =
        (real_mul:real->real->real) (s:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)) [1]
proof
  !(s:real) (f:num->real) (g:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
          (f:num->real))
          (g:num->real) =
          (real_mul:real->real->real) (s:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)) [2]
  proof
    let s be real;
    let f g be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real) [4];
    !(n':num) (n:num).
        (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool) (n:num)
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (s:real)
            (f:num->real))
            (g:num->real) =
            (real_mul:real->real->real) (s:real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)) [5]
    proof
      let n' n be num;
      (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
          (f:num->real))
          (g:num->real) =
          (real_mul:real->real->real) (s:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)) [6]
      proof
        assume (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [7];
        assume (euclid'euclid:num->(num->real)->bool) (n':num)
               (g:num->real) [8];
        (n':num) <= (n:num) + (n':num)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (s:real)
            (f:num->real))
            (g:num->real) =
            (real_mul:real->real->real) (s:real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)) [9]
        proof
          assume (n':num) <= (n:num) + (n':num) [10];
          (n:num) <= (n:num) + (n':num)
          ==> (euclid'dot:(num->real)->(num->real)->real)
              ((euclid'euclid_scale:real->(num->real)->num->real)
               (s:real)
              (f:num->real))
              (g:num->real) =
              (real_mul:real->real->real) (s:real)
              ((euclid'dot:(num->real)->(num->real)->real)
               (f:num->real)
              (g:num->real)) [11]
          proof
            assume (n:num) <= (n:num) + (n':num) [12];
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            (f:num->real) /\
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            (g:num->real) [13]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"] (ASM_MESON_TAC [euclid_updim]),8,7,10,12;
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            (f:num->real) /\
            (euclid'euclid:num->(num->real)->bool) ((n:num) + (n':num))
            (g:num->real)
            ==> (euclid'dot:(num->real)->(num->real)->real)
                ((euclid'euclid_scale:real->(num->real)->num->real)
                 (s:real)
                (f:num->real))
                (g:num->real) =
                (real_mul:real->real->real) (s:real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real)) [14]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"] (MESON_TAC [dot_scale]),8,7,10,12;
            (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (s:real)
            (f:num->real))
            (g:num->real) =
            (real_mul:real->real->real) (s:real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)) [15]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 2 (SUBGOAL_TAC (parse_term "euclid (n+|n') f /\\ euclid (n+n') g")),8,7,10,12,13,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),8,7,10,12,15;
          (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
          (f:num->real))
          (g:num->real) =
          (real_mul:real->real->real) (s:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)) [16]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "(n <=| n+n')"))),8,7,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),8,7,10,16;
        (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
        (f:num->real))
        (g:num->real) =
        (real_mul:real->real->real) (s:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)) [17]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASSUME_TAC (ARITH_RULE (parse_term "(n' <=| n+n')"))),8,7,9;
      qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),8,7,17;
      (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
          (f:num->real))
          (g:num->real) =
          (real_mul:real->real->real) (s:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),6;
    qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),18;
    (euclid'dot:(num->real)->(num->real)->real)
    ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
    (f:num->real))
    (g:num->real) =
    (real_mul:real->real->real) (s:real)
    ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (g:num->real)) [19]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REPEAT (UNDISCH_FIND_THEN (parse_term "euclid") (CHOOSE_THEN MP_TAC))),4,3,5;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,19;
  !(f:num->real) (g:num->real) (s:real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (g:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (s:real)
          (f:num->real))
          (g:num->real) =
          (real_mul:real->real->real) (s:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),20;
|miz}))]);;

(* }}} *)

let dot_scale2 = prove_by_refinement(
 `!n f g s. (euclid n f) /\ (euclid n g) ==>
  (dot f (s *# g) = s *. (dot f g))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1189:4:dot_scale2:0", {miz|forall n f g s.
    euclid n f /\ euclid n g ==> dot f (s *# g) = s * dot f g
proof
  forall n f g s.
      euclid n f /\ euclid n g ==> dot (s *# g) f = s * dot g f [sufficient] by MESON_TAC [dot_scale];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;
(* }}} *)

let dot_scale2_euclidean = prove_by_refinement(
  `!f g s. (euclidean f) /\ (euclidean g) ==>
  (dot f (s *# g) = s *. (dot f g))`,
(* {{{ *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1199:4:dot_scale2_euclidean:0", {miz|forall f g s.
    euclidean f /\ euclidean g ==> dot f (s *# g) = s * dot f g
proof
  forall f g s.
      euclidean f /\ euclidean g ==> dot (s *# g) f = s * dot g f [sufficient] by MESON_TAC [dot_scale_euclidean];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;
(* }}} *)

let dot_linear = prove_by_refinement(
 `!n f g h. (euclid n f) /\ (euclid n g) /\ (euclid n h) ==>
    ((dot (f + g) h ) = (dot f h) +. (dot g h))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1209:4:dot_linear:0", {miz|forall n f g h.
    euclid n f /\ euclid n g /\ euclid n h
    ==> dot (euclid_plus f g) h = dot f h + dot g h
proof
  let n be num;
  let f g h be num->real;
  assume euclid n f /\ euclid n g /\ euclid n h [hyp];
  euclid n (euclid_plus f g) [first] by ASM_MESON_TAC [euclid_add_closure], hyp;
  euclid n (euclid_plus f g)
  ==> dot (euclid_plus f g) h = dot f h + dot g h [second]
  proof
    assume euclid n (euclid_plus f g) [hyp2];
    dot (euclid_plus f g) h = sum (0,n) (\i. euclid_plus f g i * h i)
    ==> dot g h = sum (0,n) (\i. g i * h i)
    ==> dot f h = sum (0,n) (\i. f i * h i)
    ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient4]
    proof
      assume dot (euclid_plus f g) h = sum (0,n) (\i. euclid_plus f g i * h i) [hyp3];
      assume dot g h = sum (0,n) (\i. g i * h i) [hyp4];
      assume dot f h = sum (0,n) (\i. f i * h i) [hyp5];
      forall x.
          (\i. euclid_plus f g i * h i) x = (\n. f n * h n + g n * h n) x [sufficient8]
      proof
        let x be num;
        (f x + g x) * h x = f x * h x + g x * h x [sufficient10] by REWRITE_TAC [REAL_ARITH `(a+.b)*.c = a*c + b*c`];
        euclid_plus f g x * h x = f x * h x + g x * h x [sufficient9] by REWRITE_TAC [euclid_plus], sufficient10;
      qed by BETA_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient9;
      (\i. euclid_plus f g i * h i) = (\n. f n * h n + g n * h n) [sufficient7] by MATCH_MP_TAC EQ_EXT, sufficient8;
      sum (0,n) (\i. euclid_plus f g i * h i) =
      sum (0,n) (\n. f n * h n + g n * h n) [sufficient6] by AP_TERM_TAC, sufficient7;
      sum (0,n) (\i. euclid_plus f g i * h i) =
      sum (0,n) (\i. f i * h i) + sum (0,n) (\i. g i * h i) [sufficient5] by REWRITE_TAC [GSYM SUM_ADD], sufficient6;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
    (euclid n (euclid_plus f g) /\ euclid n h
     ==> dot (euclid_plus f g) h = sum (0,n) (\i. euclid_plus f g i * h i))
    ==> (euclid n g /\ euclid n h ==> dot g h = sum (0,n) (\i. g i * h i))
    ==> (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
    (euclid n g /\ euclid n h ==> dot g h = sum (0,n) (\i. g i * h i))
    ==> (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient2] by MP_TAC
      (SPECL
         [`n:num`;
         `(f+g):num->real`;
         `h:num->real`] dot_euclid), hyp, hyp2, sufficient3;
    (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient] by MP_TAC
      (SPECL
         [`n:num`; `g:num->real`; `h:num->real`]
         dot_euclid), hyp, hyp2, sufficient2;
  qed by MP_TAC
    (SPECL
       [`n:num`; `f:num->real`; `h:num->real`]
       dot_euclid), hyp, hyp2, sufficient;
qed by SUBGOAL_TAC `euclid n (f+g)`, hyp, first, second;
|miz}))]);;
(* }}} *)

let dot_minus_linear = prove_by_refinement(
 `!n f g h. (euclid n f) /\ (euclid n g) /\ (euclid n h) ==>
    ((dot (f - g) h ) = (dot f h) -. (dot g h))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1231:4:dot_minus_linear:0", {miz|forall n f g h.
    euclid n f /\ euclid n g /\ euclid n h
    ==> dot (euclid_minus f g) h = dot f h - dot g h
proof
  let n be num;
  let f g h be num->real;
  assume euclid n f /\ euclid n g /\ euclid n h [hyp];
  euclid n (euclid_minus f g) [first] by ASM_MESON_TAC [euclid_sub_closure], hyp;
  euclid n (euclid_minus f g)
  ==> dot (euclid_minus f g) h = dot f h - dot g h [second]
  proof
    assume euclid n (euclid_minus f g) [hyp2];
    dot (euclid_minus f g) h = sum (0,n) (\i. euclid_minus f g i * h i)
    ==> dot g h = sum (0,n) (\i. g i * h i)
    ==> dot f h = sum (0,n) (\i. f i * h i)
    ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient4]
    proof
      assume dot (euclid_minus f g) h = sum (0,n) (\i. euclid_minus f g i * h i) [hyp3];
      assume dot g h = sum (0,n) (\i. g i * h i) [hyp4];
      assume dot f h = sum (0,n) (\i. f i * h i) [hyp5];
      forall x.
          (\i. euclid_minus f g i * h i) x = (\n. f n * h n - g n * h n) x [sufficient8]
      proof
        let x be num;
        (f x - g x) * h x = f x * h x - g x * h x [sufficient10] by REWRITE_TAC [REAL_ARITH `(a-.b)*.c = a*c - b*c`];
        euclid_minus f g x * h x = f x * h x - g x * h x [sufficient9] by REWRITE_TAC [euclid_minus], sufficient10;
      qed by BETA_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient9;
      (\i. euclid_minus f g i * h i) = (\n. f n * h n - g n * h n) [sufficient7] by MATCH_MP_TAC EQ_EXT, sufficient8;
      sum (0,n) (\i. euclid_minus f g i * h i) =
      sum (0,n) (\n. f n * h n - g n * h n) [sufficient6] by AP_TERM_TAC, sufficient7;
      sum (0,n) (\i. euclid_minus f g i * h i) =
      sum (0,n) (\i. f i * h i) - sum (0,n) (\i. g i * h i) [sufficient5] by REWRITE_TAC [GSYM SUM_SUB], sufficient6;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient5;
    (euclid n (euclid_minus f g) /\ euclid n h
     ==> dot (euclid_minus f g) h =
         sum (0,n) (\i. euclid_minus f g i * h i))
    ==> (euclid n g /\ euclid n h ==> dot g h = sum (0,n) (\i. g i * h i))
    ==> (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
    (euclid n g /\ euclid n h ==> dot g h = sum (0,n) (\i. g i * h i))
    ==> (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient2] by MP_TAC
      (SPECL
         [`n:num`;
         `(f-g):num->real`;
         `h:num->real`] dot_euclid), hyp, hyp2, sufficient3;
    (euclid n f /\ euclid n h ==> dot f h = sum (0,n) (\i. f i * h i))
    ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient] by MP_TAC
      (SPECL
         [`n:num`; `g:num->real`; `h:num->real`]
         dot_euclid), hyp, hyp2, sufficient2;
  qed by MP_TAC
    (SPECL
       [`n:num`; `f:num->real`; `h:num->real`]
       dot_euclid), hyp, hyp2, sufficient;
qed by SUBGOAL_TAC `euclid n (f-g)`, hyp, first, second;
|miz}))]);;

(* }}} *)

let dot_linear_euclidean = prove_by_refinement(
 `!f g h. (euclidean f) /\ (euclidean g) /\ (euclidean h) ==>
    ((dot (f + g) h ) = (dot f h) +. (dot g h))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1256:4:dot_linear_euclidean:0", {miz|!(f:num->real) (g:num->real) (h:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real) /\
    (euclid'euclidean:(num->real)->bool) (h:num->real)
    ==> (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real))
        (h:num->real) =
        (real_add:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (h:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (h:num->real)) [1]
proof
  !(f:num->real) (g:num->real) (h:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (h:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_add:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [2]
  proof
    let f g h be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real) [4];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (h:num->real) [5];
    !(n'':num) (n':num) (n:num).
        (euclid'euclid:num->(num->real)->bool) (n'':num) (h:num->real)
        ==> (euclid'euclid:num->(num->real)->bool) (n':num)
            (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool) (n:num)
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_add:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [6]
    proof
      let n'' n' n be num;
      (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n'':num)
          (h:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_add:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [7]
      proof
        assume (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [8];
        assume (euclid'euclid:num->(num->real)->bool) (n':num)
               (g:num->real) [9];
        assume (euclid'euclid:num->(num->real)->bool) (n'':num)
               (h:num->real) [10];
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (f:num->real) [11]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (g:num->real) [12]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n' <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (h:num->real) [13]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n'' <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (h:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_add:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [14]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (MESON_TAC [dot_linear]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_add:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [15]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') h)")),10,9,8,13,14;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_add:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [16]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') g)")),10,9,8,12,15;
        (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real))
        (h:num->real) =
        (real_add:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (h:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (h:num->real)) [17]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') f)")),10,9,8,11,16;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),10,9,8,17;
      (euclid'euclid:num->(num->real)->bool) (n'':num) (h:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_add:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),7;
    qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),18;
    (euclid'dot:(num->real)->(num->real)->real)
    ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
     (f:num->real)
    (g:num->real))
    (h:num->real) =
    (real_add:real->real->real)
    ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (h:num->real))
    ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
    (h:num->real)) [19]
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (REPEAT (UNDISCH_FIND_THEN (parse_term "euclid") (CHOOSE_THEN MP_TAC))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,3,19;
  !(f:num->real) (g:num->real) (h:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (g:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (h:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_add:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),20;
|miz}))]);;
(* }}} *)

let dot_minus_linear_euclidean = prove_by_refinement(
 `!f g h. (euclidean f) /\ (euclidean g) /\ (euclidean h) ==>
    ((dot (f - g) h ) = (dot f h) -. (dot g h))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1274:4:dot_minus_linear_euclidean:0", {miz|!(f:num->real) (g:num->real) (h:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real) /\
    (euclid'euclidean:(num->real)->bool) (h:num->real)
    ==> (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real))
        (h:num->real) =
        (real_sub:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (h:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (h:num->real)) [1]
proof
  !(f:num->real) (g:num->real) (h:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real))
      ==> (?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (h:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_sub:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [2]
  proof
    let f g h be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (g:num->real) [4];
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (h:num->real) [5];
    !(n'':num) (n':num) (n:num).
        (euclid'euclid:num->(num->real)->bool) (n'':num) (h:num->real)
        ==> (euclid'euclid:num->(num->real)->bool) (n':num)
            (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool) (n:num)
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_sub:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [6]
    proof
      let n'' n' n be num;
      (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n'':num)
          (h:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_sub:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [7]
      proof
        assume (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [8];
        assume (euclid'euclid:num->(num->real)->bool) (n':num)
               (g:num->real) [9];
        assume (euclid'euclid:num->(num->real)->bool) (n'':num)
               (h:num->real) [10];
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (f:num->real) [11]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (g:num->real) [12]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n' <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (h:num->real) [13]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [ARITH_RULE (parse_term "n'' <=| n+n'+n''"); euclid_updim]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (h:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_sub:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [14]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (MESON_TAC [dot_minus_linear]),10,9,8;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (g:num->real)
        ==> (euclid'euclid:num->(num->real)->bool)
            ((n:num) + (n':num) + (n'':num))
            (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_sub:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [15]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') h)")),10,9,8,13,14;
        (euclid'euclid:num->(num->real)->bool)
        ((n:num) + (n':num) + (n'':num))
        (f:num->real)
        ==> (euclid'dot:(num->real)->(num->real)->real)
            ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
             (f:num->real)
            (g:num->real))
            (h:num->real) =
            (real_sub:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (h:num->real))
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (h:num->real)) [16]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') g)")),10,9,8,12,15;
        (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
         (f:num->real)
        (g:num->real))
        (h:num->real) =
        (real_sub:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (h:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (h:num->real)) [17]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "(euclid (n+n'+n'') f)")),10,9,8,11,16;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),10,9,8,17;
      (euclid'euclid:num->(num->real)->bool) (n'':num) (h:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n':num) (g:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_sub:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [18]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),7;
    qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),18;
    (euclid'dot:(num->real)->(num->real)->real)
    ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
     (f:num->real)
    (g:num->real))
    (h:num->real) =
    (real_sub:real->real->real)
    ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (h:num->real))
    ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
    (h:num->real)) [19]
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (REPEAT (UNDISCH_FIND_THEN (parse_term "euclid") (CHOOSE_THEN MP_TAC))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,3,19;
  !(f:num->real) (g:num->real) (h:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (g:num->real)) /\
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (h:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_minus:(num->real)->(num->real)->num->real)
           (f:num->real)
          (g:num->real))
          (h:num->real) =
          (real_sub:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (h:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (h:num->real)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),20;
|miz}))]);;

(* }}} *)

let dot_linear2 = prove_by_refinement(
  `!n f g h. (euclid n f) /\ (euclid n g) /\ (euclid n h) ==>
    ((dot h (f + g)) = (dot h f) +. (dot h g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1295:4:dot_linear2:0", {miz|forall n f g h.
    euclid n f /\ euclid n g /\ euclid n h
    ==> dot h (euclid_plus f g) = dot h f + dot h g
proof
  let n be num;
  let f g h be num->real;
  euclid n f /\ euclid n g /\ euclid n h
  ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient] by MESON_TAC [dot_linear];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;

(* }}} *)

let dot_linear2_euclidean = prove_by_refinement(
  `!f g h. (euclidean f) /\ (euclidean g) /\ (euclidean h) ==>
    ((dot h (f + g)) = (dot h f) +. (dot h g))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1308:4:dot_linear2_euclidean:0", {miz|forall f g h.
    euclidean f /\ euclidean g /\ euclidean h
    ==> dot h (euclid_plus f g) = dot h f + dot h g
proof
  let f g h be num->real;
  euclidean f /\ euclidean g /\ euclidean h
  ==> dot (euclid_plus f g) h = dot f h + dot g h [sufficient] by MESON_TAC [dot_linear_euclidean];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;
(* }}} *)

let dot_minus_linear2 = prove_by_refinement(
  `!n f g h. (euclid n f) /\ (euclid n g) /\ (euclid n h) ==>
    ((dot h (f - g)) = (dot h f) -. (dot h g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1319:4:dot_minus_linear2:0", {miz|forall n f g h.
    euclid n f /\ euclid n g /\ euclid n h
    ==> dot h (euclid_minus f g) = dot h f - dot h g
proof
  let n be num;
  let f g h be num->real;
  euclid n f /\ euclid n g /\ euclid n h
  ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient] by MESON_TAC [dot_minus_linear];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;

(* }}} *)

let dot_minus_linear2_euclidean = prove_by_refinement(
  `!f g h. (euclidean f) /\ (euclidean g) /\ (euclidean h) ==>
    ((dot h (f - g)) = (dot h f) -. (dot h g))`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1332:4:dot_minus_linear2_euclidean:0", {miz|forall f g h.
    euclidean f /\ euclidean g /\ euclidean h
    ==> dot h (euclid_minus f g) = dot h f - dot h g
proof
  let f g h be num->real;
  euclidean f /\ euclidean g /\ euclidean h
  ==> dot (euclid_minus f g) h = dot f h - dot g h [sufficient] by MESON_TAC [dot_minus_linear_euclidean];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;

(* }}} *)

let dot_rzero = prove_by_refinement(
  `!f. (dot f euclid0) = &.0`,
(* {{{ *)
   [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1345:4:dot_rzero:0", {miz|forall f. dot f euclid0 = &0
proof
  forall f.
      sum (0,min_num (\m. euclid m f /\ euclid m (\i. &0)))
      (\i. f i * &0) =
      &0 [sufficient2]
  proof
    let f be num->real;
    (\i. f i * &0) = (\r. &0) [first] by REWRITE_TAC [REAL_ARITH `a*.(&.0) = (&.0)`];
    sum (0,min_num (\m. euclid m f /\ euclid m (\i. &0))) (\r. &0) = &0 [second] by MESON_TAC [SUM_0];
  qed by SUBGOAL_THEN
    `(\ (i:num). (f i *. (&.0))) = (\ (r:num). (&.0))`
    (fun t -> REWRITE_TAC [t]), first, second;
  forall f.
      (let n = min_num (\m. euclid m f /\ euclid m (\i. &0)) in
       sum (0,n) (\i. f i * &0)) =
      &0 [sufficient] by LET_TAC, sufficient2;
qed by REWRITE_TAC [dot; euclid0], sufficient;
|miz}))]);;
(* }}} *)

let dot_lzero = prove_by_refinement(
   `!f. (dot euclid0 f ) = &.0`,
(* {{{ *)
   [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1358:4:dot_lzero:0", {miz|forall f. dot euclid0 f = &0
proof
  forall f. dot f euclid0 = &0 [sufficient] by REWRITE_TAC [dot_rzero];
qed by ONCE_REWRITE_TAC [dot_comm], sufficient;
|miz}))]);;
(* }}} *)

let dot_zero = prove_by_refinement(
  `!f n. (euclid n f) /\ (dot f f = (&.0)) ==> (f = euclid0)`,
(* {{{ *)
   [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1367:4:dot_zero:0", {miz|!(f:num->real) (n:num).
    (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real) /\
    (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (f:num->real) =
    (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [1]
proof
  !(n:num) (f:num->real).
      (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
      ==> (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (f:num->real) =
          (real_of_num:num->real)0
      ==> (f:num->real) = (euclid'euclid0:num->real) [2]
  proof
    let n be num;
    let f be num->real;
    assume (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real) [3];
    assume (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real) =
           (real_of_num:num->real)0 [4];
    (psum:num#num->(num->real)->real) (0,(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((f:num->real) (i:num))
         ((f:num->real) (i:num))) =
    (real_of_num:num->real)0
    ==> (f:num->real) = (\(i:num). (real_of_num:num->real)0) [5]
    proof
      assume (psum:num#num->(num->real)->real) (0,(n:num))
             (\(i:num).
                  (real_mul:real->real->real) ((f:num->real) (i:num))
                  ((f:num->real) (i:num))) =
             (real_of_num:num->real)0 [6];
      !(x:num).
          (f:num->real) (x:num) =
          (\(i:num). (real_of_num:num->real)0) (x:num) [7]
      proof
        let x be num;
        (x:num) < (n:num)
        ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [8]
        proof
          assume (x:num) < (n:num) [9];
          (SUC:num->num) (x:num) <= (n:num)
          ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [10]
          proof
            assume (SUC:num->num) (x:num) <= (n:num) [11];
            !(d:num).
                (n:num) = (SUC:num->num) (x:num) + (d:num)
                ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [12]
            proof
              let d be num;
              assume (n:num) = (SUC:num->num) (x:num) + (d:num) [13];
              !(a:num) (b:num).
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((psum:num#num->(num->real)->real) ((a:num),(b:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((f:num->real) (i:num))
                       ((f:num->real) (i:num)))) [14]
              proof
                let a b be num;
                (!(m:num) (n:num).
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((psum:num#num->(num->real)->real)
                      ((m:num),(n:num))
                     (\(i:num).
                          (real_mul:real->real->real)
                          ((f:num->real) (i:num))
                          ((f:num->real) (i:num)))))
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((psum:num#num->(num->real)->real)
                     ((a:num),(b:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((f:num->real) (i:num))
                         ((f:num->real) (i:num)))) [15]
                  by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-3"; "Z-4"] (MESON_TAC []),3,9,11,13;
                ((!(n:num).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_mul:real->real->real)
                       ((f:num->real) (n:num))
                      ((f:num->real) (n:num))))
                 ==> (!(m:num) (n:num).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((psum:num#num->(num->real)->real)
                           ((m:num),(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((f:num->real) (i:num))
                               ((f:num->real) (i:num))))))
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((psum:num#num->(num->real)->real)
                     ((a:num),(b:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((f:num->real) (i:num))
                         ((f:num->real) (i:num)))) [16]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (REWRITE_TAC [REAL_LE_SQUARE]),3,9,11,13,15;
                ((!(n:num).
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((\(i:num).
                            (real_mul:real->real->real)
                            ((f:num->real) (i:num))
                            ((f:num->real) (i:num)))
                      (n:num)))
                 ==> (!(m:num) (n:num).
                          (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((psum:num#num->(num->real)->real)
                           ((m:num),(n:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((f:num->real) (i:num))
                               ((f:num->real) (i:num))))))
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((psum:num#num->(num->real)->real)
                     ((a:num),(b:num))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((f:num->real) (i:num))
                         ((f:num->real) (i:num)))) [17]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (BETA_TAC)),3,9,11,13,16;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((psum:num#num->(num->real)->real) ((a:num),(b:num))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((f:num->real) (i:num))
                     ((f:num->real) (i:num)))) [18]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (MP_TAC (SPEC (parse_term "\\ (i:num). f i *. f i") SUM_POS)),3,9,11,13,17;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (!EVERY_STEP_TAC),3,9,11,13,18;
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((psum:num#num->(num->real)->real) (0,(x:num))
               (\(i:num).
                    (real_mul:real->real->real) ((f:num->real) (i:num))
                    ((f:num->real) (i:num))))
              ((real_mul:real->real->real) ((f:num->real) (x:num))
              ((f:num->real) (x:num))))
              ((psum:num#num->(num->real)->real)
               ((SUC:num->num) (x:num),(d:num))
              (\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num)))) =
              (real_of_num:num->real)0
              ==> (!(a:num) (b:num).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((psum:num#num->(num->real)->real)
                        ((a:num),(b:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((f:num->real) (i:num))
                            ((f:num->real) (i:num)))))
              ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [19]
              proof
                assume (real_add:real->real->real)
                       ((real_add:real->real->real)
                        ((psum:num#num->(num->real)->real) (0,(x:num))
                        (\(i:num).
                             (real_mul:real->real->real)
                             ((f:num->real) (i:num))
                             ((f:num->real) (i:num))))
                       ((real_mul:real->real->real)
                        ((f:num->real) (x:num))
                       ((f:num->real) (x:num))))
                       ((psum:num#num->(num->real)->real)
                        ((SUC:num->num) (x:num),(d:num))
                       (\(i:num).
                            (real_mul:real->real->real)
                            ((f:num->real) (i:num))
                            ((f:num->real) (i:num)))) =
                       (real_of_num:num->real)0 [20];
                assume !(a:num) (b:num).
                           (real_le:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((psum:num#num->(num->real)->real)
                            ((a:num),(b:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((f:num->real) (i:num))
                                ((f:num->real) (i:num)))) [21];
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((psum:num#num->(num->real)->real) (0,(x:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((f:num->real) (i:num))
                      ((f:num->real) (i:num))))
                ((real_mul:real->real->real) ((f:num->real) (x:num))
                ((f:num->real) (x:num))))
                ((real_of_num:num->real)0)
                ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [22]
                proof
                  assume (real_le:real->real->bool)
                         ((real_add:real->real->real)
                          ((psum:num#num->(num->real)->real)
                           (0,(x:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((f:num->real) (i:num))
                               ((f:num->real) (i:num))))
                         ((real_mul:real->real->real)
                          ((f:num->real) (x:num))
                         ((f:num->real) (x:num))))
                         ((real_of_num:num->real)0) [23];
                  !(a:real).
                      (f:num->real) (x:num) = (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_add:real->real->real)
                           ((psum:num#num->(num->real)->real)
                            (0,(x:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((f:num->real) (i:num))
                                ((f:num->real) (i:num))))
                          ((real_mul:real->real->real) (a:real)
                          (a:real)))
                          ((real_of_num:num->real)0)
                      ==> (real_add:real->real->real)
                          ((real_add:real->real->real)
                           ((psum:num#num->(num->real)->real)
                            (0,(x:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((f:num->real) (i:num))
                                ((f:num->real) (i:num))))
                          ((real_mul:real->real->real) (a:real)
                          (a:real)))
                          ((psum:num#num->(num->real)->real)
                           ((SUC:num->num) (x:num),(d:num))
                          (\(i:num).
                               (real_mul:real->real->real)
                               ((f:num->real) (i:num))
                               ((f:num->real) (i:num)))) =
                          (real_of_num:num->real)0
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          (a:real))
                          ((real_of_num:num->real)0)
                      ==> (a:real) = (real_of_num:num->real)0 [24]
                  proof
                    let a be real;
                    assume (f:num->real) (x:num) = (a:real) [25];
                    assume (real_le:real->real->bool)
                           ((real_add:real->real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(x:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((f:num->real) (i:num))
                                 ((f:num->real) (i:num))))
                           ((real_mul:real->real->real) (a:real)
                           (a:real)))
                           ((real_of_num:num->real)0) [26];
                    assume (real_add:real->real->real)
                           ((real_add:real->real->real)
                            ((psum:num#num->(num->real)->real)
                             (0,(x:num))
                            (\(i:num).
                                 (real_mul:real->real->real)
                                 ((f:num->real) (i:num))
                                 ((f:num->real) (i:num))))
                           ((real_mul:real->real->real) (a:real)
                           (a:real)))
                           ((psum:num#num->(num->real)->real)
                            ((SUC:num->num) (x:num),(d:num))
                           (\(i:num).
                                (real_mul:real->real->real)
                                ((f:num->real) (i:num))
                                ((f:num->real) (i:num)))) =
                           (real_of_num:num->real)0 [27];
                    (real_le:real->real->bool)
                    ((real_mul:real->real->real) (a:real) (a:real))
                    ((real_of_num:num->real)0)
                    ==> (a:real) = (real_of_num:num->real)0 [28] by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; "Z-6"; "Z-7"] (MESON_TAC
  [REAL_LE_SQUARE;
  REAL_ARITH (parse_term "a <=. (&.0) /\\ (&.0 <=. a) ==> (a = (&.0))");
  REAL_ENTIRE]),3,9,11,13,21,27,26,25;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),3,9,11,13,21,27,26,25,28;
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real) ((f:num->real) (x:num))
                  ((f:num->real) (x:num)))
                  ((real_of_num:num->real)0)
                  ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [29]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; "Z-6"] 1 (ABBREV_TAC (parse_term "a = (f:num->real) x")),3,9,11,13,21,20,23,24;
                  ((real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((psum:num#num->(num->real)->real) (0,(x:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((f:num->real) (i:num))
                        ((f:num->real) (i:num))))
                   ==> (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((f:num->real) (x:num))
                       ((f:num->real) (x:num)))
                       ((real_of_num:num->real)0))
                  ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [30]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; "Z-6"] 1 (ASM_REWRITE_TAC []),3,9,11,13,21,20,23,29;
                  (f:num->real) (x:num) = (real_of_num:num->real)0 [31]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; "Z-6"] 1 (IMP_RES_THEN MP_TAC
  (REAL_ARITH
     (parse_term "(a+b <=. &.0) ==> ((&.0 <=. a) ==> (b <=. (&.0)))"))),3,9,11,13,21,20,23,30;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),3,9,11,13,21,20,23,31;
                ((real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((psum:num#num->(num->real)->real)
                  ((SUC:num->num) (x:num),(d:num))
                 (\(i:num).
                      (real_mul:real->real->real)
                      ((f:num->real) (i:num))
                      ((f:num->real) (i:num))))
                 ==> (real_le:real->real->bool)
                     ((real_add:real->real->real)
                      ((psum:num#num->(num->real)->real) (0,(x:num))
                      (\(i:num).
                           (real_mul:real->real->real)
                           ((f:num->real) (i:num))
                           ((f:num->real) (i:num))))
                     ((real_mul:real->real->real)
                      ((f:num->real) (x:num))
                     ((f:num->real) (x:num))))
                     ((real_of_num:num->real)0))
                ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [32]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"] 1 (ASM_REWRITE_TAC []),3,9,11,13,21,20,22;
                (f:num->real) (x:num) = (real_of_num:num->real)0 [33]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"] 1 (IMP_RES_THEN MP_TAC
  (REAL_ARITH (parse_term "(a+.b = &.0) ==> ((&.0 <=. b) ==> (a <=. (&.0)))"))),3,9,11,13,21,20,32;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-1"] 1 (!EVERY_STEP_TAC),3,9,11,13,21,20,33;
              (!(a:num) (b:num).
                   (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((psum:num#num->(num->real)->real) ((a:num),(b:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((f:num->real) (i:num))
                        ((f:num->real) (i:num)))))
              ==> (real_add:real->real->real)
                  ((real_add:real->real->real)
                   ((psum:num#num->(num->real)->real) (0,(x:num))
                   (\(i:num).
                        (real_mul:real->real->real)
                        ((f:num->real) (i:num))
                        ((f:num->real) (i:num))))
                  ((real_mul:real->real->real) ((f:num->real) (x:num))
                  ((f:num->real) (x:num))))
                  ((psum:num#num->(num->real)->real)
                   ((SUC:num->num) (x:num),(d:num))
                  (\(i:num).
                       (real_mul:real->real->real)
                       ((f:num->real) (i:num))
                       ((f:num->real) (i:num)))) =
                  (real_of_num:num->real)0
              ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [34]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (DISCH_ALL_TAC),3,9,11,13,19;
              (real_add:real->real->real)
              ((real_add:real->real->real)
               ((psum:num#num->(num->real)->real) (0,(x:num))
               (\(i:num).
                    (real_mul:real->real->real) ((f:num->real) (i:num))
                    ((f:num->real) (i:num))))
              ((real_mul:real->real->real) ((f:num->real) (x:num))
              ((f:num->real) (x:num))))
              ((psum:num#num->(num->real)->real)
               ((SUC:num->num) (x:num),(d:num))
              (\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num)))) =
              (real_of_num:num->real)0
              ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [35]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 2 (SUBGOAL_TAC (parse_term "!a b. (&.0 <=. sum(a,b) (\\ (i:num). f i *. f i))")),3,9,11,13,14,34;
              (psum:num#num->(num->real)->real)
              (0,(SUC:num->num) (x:num) + (d:num))
              (\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num))) =
              (real_of_num:num->real)0
              ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [36]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (REWRITE_TAC [GSYM SUM_TWO; sum; ARITH_RULE (parse_term "0+| x = x")]),3,9,11,13,35;
              (psum:num#num->(num->real)->real) (0,(n:num))
              (\(i:num).
                   (real_mul:real->real->real) ((f:num->real) (i:num))
                   ((f:num->real) (i:num))) =
              (real_of_num:num->real)0
              ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [37]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (ASM_REWRITE_TAC []),3,9,11,13,36;
              (f:num->real) (x:num) = (real_of_num:num->real)0 [38]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"; "Z-4"] 1 (UNDISCH_TAC (parse_term "sum(0,n) (\\ (i:num). f i *. f i) = (&.0)")),3,6,9,11,13,37;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),3,6,9,11,13,38;
            (f:num->real) (x:num) = (real_of_num:num->real)0 [39] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; "Z-3"] 1 (CLEAN_THEN (SPECL [parse_term "SUC x"; parse_term "n:num"] LE_EXISTS)
  CHOOSE_TAC),3,6,9,11,12;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),3,6,9,11,39;
          (f:num->real) (x:num) = (real_of_num:num->real)0 [40]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (CLEAN_ASSUME_TAC (ARITH_RULE (parse_term "(x <|n) ==> (SUC x <=| n)"))),3,6,9,10;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),3,6,9,40;
        (n:num) <= (x:num)
        ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [41]
        proof
          assume (n:num) <= (x:num) [42];
          (!(m:num).
               (n:num) <= (m:num)
               ==> (f:num->real) (m:num) = (real_of_num:num->real)0)
          ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [43]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-2"] (ASM_MESON_TAC []),6,42;
          (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
          ==> (f:num->real) (x:num) = (real_of_num:num->real)0 [44]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"] 1 (REWRITE_TAC [euclid]),6,42,43;
          (f:num->real) (x:num) = (real_of_num:num->real)0 [45]
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; "Z-2"] 1 (UNDISCH_TAC (parse_term "euclid n f")),3,6,42,44;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),3,6,42,45;
        (f:num->real) (x:num) = (real_of_num:num->real)0 [46]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "x <| n \\/ (n <=| x)"))),3,6,8,41;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (BETA_TAC)),3,6,46;
      (f:num->real) = (\(i:num). (real_of_num:num->real)0) [47]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (MATCH_MP_TAC EQ_EXT),3,6,7;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),3,6,47;
    (psum:num#num->(num->real)->real) (0,(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((f:num->real) (i:num))
         ((f:num->real) (i:num))) =
    (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [48]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [euclid0]),3,5;
    (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (f:num->real) =
    (psum:num#num->(num->real)->real) (0,(n:num))
    (\(i:num).
         (real_mul:real->real->real) ((f:num->real) (i:num))
         ((f:num->real) (i:num)))
    ==> (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real) =
        (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [49]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN (fun th -> REWRITE_TAC [th])),3,48;
    ((euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real) /\
     (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
     ==> (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real) =
         (psum:num#num->(num->real)->real) (0,(n:num))
         (\(i:num).
              (real_mul:real->real->real) ((f:num->real) (i:num))
              ((f:num->real) (i:num))))
    ==> (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real) =
        (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [50]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC []),3,49;
    (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (f:num->real) =
    (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [51] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MP_TAC
  (SPECL
     [parse_term "n:num"; parse_term "f:num->real"; parse_term "f:num->real"]
     dot_euclid)),3,50;
    (f:num->real) = (euclid'euclid0:num->real) [52]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_TAC (parse_term "dot f f = (&.0)")),4,3,51;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,52;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
(* }}} *)

let dot_zero_euclidean = prove_by_refinement(
  `!f. (euclidean f) /\ (dot f f = (&.0)) ==> (f = euclid0)`,
(* {{{ *)
   [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1406:4:dot_zero_euclidean:0", {miz|!(f:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (f:num->real) =
    (real_of_num:num->real)0
    ==> (f:num->real) = (euclid'euclid0:num->real) [1]
proof
  !(f:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real))
      ==> (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (f:num->real) =
          (real_of_num:num->real)0
      ==> (f:num->real) = (euclid'euclid0:num->real) [2]
  proof
    let f be num->real;
    assume ?(n:num).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (f:num->real) [3];
    assume (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real) =
           (real_of_num:num->real)0 [4];
    !(n:num).
        (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)
        ==> (f:num->real) = (euclid'euclid0:num->real) [5]
    proof
      let n be num;
      assume (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real) [6];
      (f:num->real) = (euclid'euclid0:num->real) [7]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [dot_zero]),4,6;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,6,7;
    (f:num->real) = (euclid'euclid0:num->real) [8]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "euclid") CHOOSE_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,8;
  !(f:num->real).
      (?(n:num).
           (euclid'euclid:num->(num->real)->bool) (n:num) (f:num->real)) /\
      (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
      (f:num->real) =
      (real_of_num:num->real)0
      ==> (f:num->real) = (euclid'euclid0:num->real) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclidean]),9;
|miz}))]);;
(* }}} *)

(* norm *)

let norm_nonneg = prove_by_refinement(
   `!f. (&.0 <=. norm f)`,
(* {{{ *)
   [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1419:4:norm_nonneg:0", {miz|forall f. &0 <= norm f
proof
  forall f. sqrt (&0) <= sqrt (dot f f) [sufficient2]
  proof
    let f be num->real;
    &0 <= dot f f [sufficient3] by REWRITE_TAC [dot_nonneg];
  qed by MATCH_MP_TAC SQRT_MONO_LE, sufficient3;
  forall f. &0 <= sqrt (dot f f) [sufficient] by ONCE_REWRITE_TAC [GSYM SQRT_0], sufficient2;
qed by REWRITE_TAC [norm], sufficient;
|miz}))]);;
(* }}} *)

let norm_neg = prove_by_refinement(
  `!f. norm (--f) = norm f`,
(* {{{ *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1431:4:norm_neg:0", {miz|forall f. norm (--f) = norm f
proof
  forall f. sqrt (-- --dot f f) = sqrt (dot f f) [sufficient] by REWRITE_TAC [REAL_ARITH `--(--. x) = x`];
qed by REWRITE_TAC [norm; dot_neg; dot_neg2], sufficient;
|miz}))]);;

(* }}} *)

let cauchy_schwartz = prove_by_refinement(
  `!f g. (euclidean f) /\ (euclidean g) ==>
   ((abs(dot f g)) <=. (norm f)*. (norm g))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1442:4:cauchy_schwartz:0", {miz|!(f:num->real) (g:num->real).
    (euclid'euclidean:(num->real)->bool) (f:num->real) /\
    (euclid'euclidean:(num->real)->bool) (g:num->real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)))
        ((real_mul:real->real->real)
         ((euclid'norm:(num->real)->real) (f:num->real))
        ((euclid'norm:(num->real)->real) (g:num->real))) [1]
proof
  !(f:num->real) (g:num->real).
      (euclid'euclidean:(num->real)->bool) (f:num->real)
      ==> (euclid'euclidean:(num->real)->bool) (g:num->real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
          ((real_mul:real->real->real)
           ((euclid'norm:(num->real)->real) (f:num->real))
          ((euclid'norm:(num->real)->real) (g:num->real))) [2]
  proof
    let f g be num->real;
    assume (euclid'euclidean:(num->real)->bool) (f:num->real) [3];
    assume (euclid'euclidean:(num->real)->bool) (g:num->real) [4];
    (f:num->real) = (euclid'euclid0:num->real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)))
        ((real_mul:real->real->real)
         ((euclid'norm:(num->real)->real) (f:num->real))
        ((euclid'norm:(num->real)->real) (g:num->real))) [5]
    proof
      assume (f:num->real) = (euclid'euclid0:num->real) [6];
      (real_le:real->real->bool)
      ((real_abs:real->real) ((real_of_num:num->real)0))
      ((real_of_num:num->real)0) [7]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (REWRITE_TAC [ABS_0; REAL_ARITH (parse_term "x <=. x")]),4,3,6;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
      (g:num->real)))
      ((real_mul:real->real->real)
       ((euclid'norm:(num->real)->real) (f:num->real))
      ((euclid'norm:(num->real)->real) (g:num->real))) [8]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASM_REWRITE_TAC
  [dot_lzero; norm; SQRT_0; REAL_ARITH (parse_term "&.0 *. x = (&.0)")]),4,3,6,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,6,8;
    ~((f:num->real) = (euclid'euclid0:num->real))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)))
        ((real_mul:real->real->real)
         ((euclid'norm:(num->real)->real) (f:num->real))
        ((euclid'norm:(num->real)->real) (g:num->real))) [9]
    proof
      assume ~((f:num->real) = (euclid'euclid0:num->real)) [10];
      !(a:real) (b:real).
          (euclid'dot:(num->real)->(num->real)->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (a:real)
           (f:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
          (g:num->real)))
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (a:real)
           (f:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
          (g:num->real))) =
          (real_add:real->real->real)
          ((real_mul:real->real->real) (a:real)
          ((real_mul:real->real->real) (a:real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (f:num->real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real) (a:real)
           ((real_mul:real->real->real) (b:real)
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (g:num->real)))))
          ((real_mul:real->real->real) (b:real)
          ((real_mul:real->real->real) (b:real)
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (g:num->real))))) [11]
      proof
        let a b be real;
        (euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real) =
        (euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (f:num->real) [12]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (REWRITE_TAC [dot_comm]),4,3,10;
        (real_add:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (f:num->real)) =
        (real_mul:real->real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real))
        ((real_of_num:num->real)2) [13]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "(a=b)==> (a+.b = a*(&.2))"))),4,3,10,12;
        (real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (b:real)
        ((real_add:real->real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (f:num->real)))) =
        (real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real))
        ((real_of_num:num->real)2))) [14]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REPEAT AP_TERM_TAC),4,3,10,13;
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real))))
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (f:num->real)))) =
        (real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real))
        ((real_of_num:num->real)2))) [15]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWRITE_TAC [GSYM REAL_LDISTRIB]),4,3,10,14;
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (a:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_mul:real->real->real) (b:real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_mul:real->real->real) (b:real)
         ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
         (f:num->real))))
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real)))))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (a:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((real_mul:real->real->real) (b:real)
         ((real_mul:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real))
         ((real_of_num:num->real)2))))
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real))))) [16]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "(b+. c=e) ==> (a+b+c+d = a+ e+d)"))),4,3,10,15;
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real)))
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)))))
        ((real_mul:real->real->real) (b:real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (a:real)
         ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
         (f:num->real)))
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real))))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (a:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real) (a:real)
         ((real_mul:real->real->real) (b:real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real)))))
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real))))) [17]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWRITE_TAC [REAL_MUL_AC; REAL_ADD_AC; REAL_ADD_LDISTRIB]),4,3,10,16;
        (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (a:real)
         (f:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
        (g:num->real)))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (a:real)
         (f:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
        (g:num->real))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) (a:real)
        ((real_mul:real->real->real) (a:real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real) (a:real)
         ((real_mul:real->real->real) (b:real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real)))))
        ((real_mul:real->real->real) (b:real)
        ((real_mul:real->real->real) (b:real)
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real))))) [18] by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASM_SIMP_TAC
  [euclidean_scale_closure;
  euclidean_add_closure;
  dot_linear_euclidean;
  dot_linear2_euclidean;
  dot_scale_euclidean;
  dot_scale2_euclidean]),4,3,10,17;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,10,18;
      (!(a:real) (b:real).
           (euclid'dot:(num->real)->(num->real)->real)
           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (a:real)
            (f:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
           (g:num->real)))
           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (a:real)
            (f:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real) (b:real)
           (g:num->real))) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) (a:real)
           ((real_mul:real->real->real) (a:real)
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real))))
           ((real_add:real->real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            ((real_mul:real->real->real) (a:real)
            ((real_mul:real->real->real) (b:real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))))
           ((real_mul:real->real->real) (b:real)
           ((real_mul:real->real->real) (b:real)
           ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
           (g:num->real))))))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
          ((real_mul:real->real->real)
           ((euclid'norm:(num->real)->real) (f:num->real))
          ((euclid'norm:(num->real)->real) (g:num->real))) [19]
      proof
        assume !(a:real) (b:real).
                   (euclid'dot:(num->real)->(num->real)->real)
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    ((euclid'euclid_scale:real->(num->real)->num->real)
                     (a:real)
                    (f:num->real))
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    (b:real)
                   (g:num->real)))
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    ((euclid'euclid_scale:real->(num->real)->num->real)
                     (a:real)
                    (f:num->real))
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    (b:real)
                   (g:num->real))) =
                   (real_add:real->real->real)
                   ((real_mul:real->real->real) (a:real)
                   ((real_mul:real->real->real) (a:real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (f:num->real))))
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_mul:real->real->real) (a:real)
                    ((real_mul:real->real->real) (b:real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))))
                   ((real_mul:real->real->real) (b:real)
                   ((real_mul:real->real->real) (b:real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (g:num->real)
                   (g:num->real))))) [20];
        (euclid'dot:(num->real)->(num->real)->real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_neg:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
         (f:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real))
        (g:num->real)))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_neg:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
         (f:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real))
        (g:num->real))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_neg:real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real)))
        ((real_mul:real->real->real)
         ((real_neg:real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real)))
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (f:num->real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_mul:real->real->real)
          ((real_neg:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
         ((real_mul:real->real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (f:num->real))
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (g:num->real)))))
        ((real_mul:real->real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real))
        ((real_mul:real->real->real)
         ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
         (f:num->real))
        ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
        (g:num->real)))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
            ((real_mul:real->real->real)
             ((euclid'norm:(num->real)->real) (f:num->real))
            ((euclid'norm:(num->real)->real) (g:num->real))) [21]
        proof
          assume (euclid'dot:(num->real)->(num->real)->real)
                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                  ((euclid'euclid_scale:real->(num->real)->num->real)
                   ((real_neg:real->real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (g:num->real)))
                  (f:num->real))
                 ((euclid'euclid_scale:real->(num->real)->num->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (f:num->real))
                 (g:num->real)))
                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                  ((euclid'euclid_scale:real->(num->real)->num->real)
                   ((real_neg:real->real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (g:num->real)))
                  (f:num->real))
                 ((euclid'euclid_scale:real->(num->real)->num->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (f:num->real))
                 (g:num->real))) =
                 (real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))))
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)2)
                  ((real_mul:real->real->real)
                   ((real_neg:real->real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (g:num->real)))
                  ((real_mul:real->real->real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (f:num->real))
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))))
                 ((real_mul:real->real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (f:num->real))
                 ((real_mul:real->real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (f:num->real))
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (g:num->real)
                 (g:num->real))))) [22];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_neg:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
           ((real_mul:real->real->real)
            ((real_neg:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_mul:real->real->real)
            ((real_neg:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
           ((real_mul:real->real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (f:num->real))
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (g:num->real)))))
          ((real_mul:real->real->real)
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real))
          ((real_mul:real->real->real)
           ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
           (f:num->real))
          ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
          (g:num->real))))))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((euclid'dot:(num->real)->(num->real)->real)
               (f:num->real)
              (g:num->real)))
              ((real_mul:real->real->real)
               ((euclid'norm:(num->real)->real) (f:num->real))
              ((euclid'norm:(num->real)->real) (g:num->real))) [23]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_neg:real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (g:num->real)))
                    ((real_mul:real->real->real)
                     ((real_neg:real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (g:num->real)))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (f:num->real))))
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_of_num:num->real)2)
                    ((real_mul:real->real->real)
                     ((real_neg:real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (g:num->real)))
                    ((real_mul:real->real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (f:num->real))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))))
                   ((real_mul:real->real->real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (f:num->real))
                   ((real_mul:real->real->real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (f:num->real))
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (g:num->real)
                   (g:num->real)))))) [24];
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (f:num->real))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real)))
                ((real_mul:real->real->real)
                 ((sqrt:real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real)))
                ((sqrt:real->real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real)))) [25]
            proof
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (f:num->real)) [26];
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((euclid'dot:(num->real)->(num->real)->real)
               (g:num->real)
              (g:num->real))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                  ((real_mul:real->real->real)
                   ((sqrt:real->real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (f:num->real)))
                  ((sqrt:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (g:num->real)
                  (g:num->real)))) [27]
              proof
                assume (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((euclid'dot:(num->real)->(num->real)->real)
                        (g:num->real)
                       (g:num->real)) [28];
                ~((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                  (f:num->real) =
                  (real_of_num:num->real)0) [29]
                  by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] (ASM_MESON_TAC [dot_zero_euclidean]),4,3,10,20,22,24,26,28;
                ~((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                  (f:num->real) =
                  (real_of_num:num->real)0) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (f:num->real)) [30]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (ASM_REWRITE_TAC []),4,3,10,20,22,24,26,28,29;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (f:num->real)) [31]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "~(x = &.0) /\\ (&.0 <=. x) ==> (&.0 <. x)"))),4,3,10,20,22,24,26,28,30;
                !(a:real).
                    (euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                    (f:num->real) =
                    (a:real)
                    ==> (euclid'dot:(num->real)->(num->real)->real)
                        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                         ((euclid'euclid_scale:real->(num->real)->num->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         (f:num->real))
                        ((euclid'euclid_scale:real->(num->real)->num->real)
                         (a:real)
                        (g:num->real)))
                        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                         ((euclid'euclid_scale:real->(num->real)->num->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         (f:num->real))
                        ((euclid'euclid_scale:real->(num->real)->num->real)
                         (a:real)
                        (g:num->real))) =
                        (real_add:real->real->real)
                        ((real_mul:real->real->real)
                         ((real_neg:real->real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                         (g:num->real)))
                        ((real_mul:real->real->real)
                         ((real_neg:real->real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                         (g:num->real)))
                        (a:real)))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         ((real_mul:real->real->real) (a:real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                         (g:num->real)))))
                        ((real_mul:real->real->real) (a:real)
                        ((real_mul:real->real->real) (a:real)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real)))))
                    ==> (!(a':real) (b:real).
                             (euclid'dot:(num->real)->(num->real)->real)
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               (a':real)
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (b:real)
                             (g:num->real)))
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               (a':real)
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (b:real)
                             (g:num->real))) =
                             (real_add:real->real->real)
                             ((real_mul:real->real->real) (a':real)
                             ((real_mul:real->real->real) (a':real)
                             (a:real)))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_mul:real->real->real) (a':real)
                              ((real_mul:real->real->real) (b:real)
                              ((euclid'dot:(num->real)->(num->real)->real)
                               (f:num->real)
                              (g:num->real)))))
                             ((real_mul:real->real->real) (b:real)
                             ((real_mul:real->real->real) (b:real)
                             ((euclid'dot:(num->real)->(num->real)->real)
                              (g:num->real)
                             (g:num->real))))))
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         (a:real)))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         ((real_mul:real->real->real) (a:real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                         (g:num->real)))))
                        ((real_mul:real->real->real) (a:real)
                        ((real_mul:real->real->real) (a:real)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real))))))
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                         (g:num->real))
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (f:num->real)
                        (g:num->real)))
                        ((real_mul:real->real->real) (a:real)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real))) [32]
                proof
                  let a be real;
                  assume (euclid'dot:(num->real)->(num->real)->real)
                         (f:num->real)
                         (f:num->real) =
                         (a:real) [33];
                  assume (euclid'dot:(num->real)->(num->real)->real)
                         ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                          ((euclid'euclid_scale:real->(num->real)->num->real)
                           ((real_neg:real->real)
                           ((euclid'dot:(num->real)->(num->real)->real)
                            (f:num->real)
                           (g:num->real)))
                          (f:num->real))
                         ((euclid'euclid_scale:real->(num->real)->num->real)
                          (a:real)
                         (g:num->real)))
                         ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                          ((euclid'euclid_scale:real->(num->real)->num->real)
                           ((real_neg:real->real)
                           ((euclid'dot:(num->real)->(num->real)->real)
                            (f:num->real)
                           (g:num->real)))
                          (f:num->real))
                         ((euclid'euclid_scale:real->(num->real)->num->real)
                          (a:real)
                         (g:num->real))) =
                         (real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         ((real_mul:real->real->real)
                          ((real_neg:real->real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))
                         (a:real)))
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_mul:real->real->real)
                           ((real_neg:real->real)
                           ((euclid'dot:(num->real)->(num->real)->real)
                            (f:num->real)
                           (g:num->real)))
                          ((real_mul:real->real->real) (a:real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                          (g:num->real)))))
                         ((real_mul:real->real->real) (a:real)
                         ((real_mul:real->real->real) (a:real)
                         ((euclid'dot:(num->real)->(num->real)->real)
                          (g:num->real)
                         (g:num->real))))) [34];
                  assume !(a':real) (b:real).
                             (euclid'dot:(num->real)->(num->real)->real)
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               (a':real)
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (b:real)
                             (g:num->real)))
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               (a':real)
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (b:real)
                             (g:num->real))) =
                             (real_add:real->real->real)
                             ((real_mul:real->real->real) (a':real)
                             ((real_mul:real->real->real) (a':real)
                             (a:real)))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_mul:real->real->real) (a':real)
                              ((real_mul:real->real->real) (b:real)
                              ((euclid'dot:(num->real)->(num->real)->real)
                               (f:num->real)
                              (g:num->real)))))
                             ((real_mul:real->real->real) (b:real)
                             ((real_mul:real->real->real) (b:real)
                             ((euclid'dot:(num->real)->(num->real)->real)
                              (g:num->real)
                             (g:num->real))))) [35];
                  !(b:real).
                      (euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                      (g:num->real) =
                      (b:real)
                      ==> (euclid'dot:(num->real)->(num->real)->real)
                          (f:num->real)
                          (f:num->real) =
                          (a:real)
                      ==> (euclid'dot:(num->real)->(num->real)->real)
                          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                           ((euclid'euclid_scale:real->(num->real)->num->real)
                            ((real_neg:real->real) (b:real))
                           (f:num->real))
                          ((euclid'euclid_scale:real->(num->real)->num->real)
                           (a:real)
                          (g:num->real)))
                          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                           ((euclid'euclid_scale:real->(num->real)->num->real)
                            ((real_neg:real->real) (b:real))
                           (f:num->real))
                          ((euclid'euclid_scale:real->(num->real)->num->real)
                           (a:real)
                          (g:num->real))) =
                          (real_add:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_neg:real->real) (b:real))
                          ((real_mul:real->real->real)
                           ((real_neg:real->real) (b:real))
                          (a:real)))
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)2)
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           ((real_mul:real->real->real) (a:real)
                           (b:real))))
                          ((real_mul:real->real->real) (a:real)
                          ((real_mul:real->real->real) (a:real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (g:num->real)
                          (g:num->real)))))
                      ==> (!(a':real) (b':real).
                               (euclid'dot:(num->real)->(num->real)->real)
                               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                ((euclid'euclid_scale:real->(num->real)->num->real)
                                 (a':real)
                                (f:num->real))
                               ((euclid'euclid_scale:real->(num->real)->num->real)
                                (b':real)
                               (g:num->real)))
                               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                ((euclid'euclid_scale:real->(num->real)->num->real)
                                 (a':real)
                                (f:num->real))
                               ((euclid'euclid_scale:real->(num->real)->num->real)
                                (b':real)
                               (g:num->real))) =
                               (real_add:real->real->real)
                               ((real_mul:real->real->real) (a':real)
                               ((real_mul:real->real->real) (a':real)
                               (a:real)))
                               ((real_add:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((real_mul:real->real->real) (a':real)
                                ((real_mul:real->real->real) (b':real)
                                (b:real))))
                               ((real_mul:real->real->real) (b':real)
                               ((real_mul:real->real->real) (b':real)
                               ((euclid'dot:(num->real)->(num->real)->real)
                                (g:num->real)
                               (g:num->real))))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           (a:real)))
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)2)
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           ((real_mul:real->real->real) (a:real)
                           (b:real))))
                          ((real_mul:real->real->real) (a:real)
                          ((real_mul:real->real->real) (a:real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (g:num->real)
                          (g:num->real))))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (g:num->real)
                          (g:num->real))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          ((euclid'dot:(num->real)->(num->real)->real)
                           (g:num->real)
                          (g:num->real))) [36]
                  proof
                    let b be real;
                    assume (euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                           (g:num->real) =
                           (b:real) [37];
                    assume (euclid'dot:(num->real)->(num->real)->real)
                           (f:num->real)
                           (f:num->real) =
                           (a:real) [38];
                    assume (euclid'dot:(num->real)->(num->real)->real)
                           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                            ((euclid'euclid_scale:real->(num->real)->num->real)
                             ((real_neg:real->real) (b:real))
                            (f:num->real))
                           ((euclid'euclid_scale:real->(num->real)->num->real)
                            (a:real)
                           (g:num->real)))
                           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                            ((euclid'euclid_scale:real->(num->real)->num->real)
                             ((real_neg:real->real) (b:real))
                            (f:num->real))
                           ((euclid'euclid_scale:real->(num->real)->num->real)
                            (a:real)
                           (g:num->real))) =
                           (real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           ((real_mul:real->real->real)
                            ((real_neg:real->real) (b:real))
                           (a:real)))
                           ((real_add:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)2)
                            ((real_mul:real->real->real)
                             ((real_neg:real->real) (b:real))
                            ((real_mul:real->real->real) (a:real)
                            (b:real))))
                           ((real_mul:real->real->real) (a:real)
                           ((real_mul:real->real->real) (a:real)
                           ((euclid'dot:(num->real)->(num->real)->real)
                            (g:num->real)
                           (g:num->real))))) [39];
                    assume !(a':real) (b':real).
                               (euclid'dot:(num->real)->(num->real)->real)
                               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                ((euclid'euclid_scale:real->(num->real)->num->real)
                                 (a':real)
                                (f:num->real))
                               ((euclid'euclid_scale:real->(num->real)->num->real)
                                (b':real)
                               (g:num->real)))
                               ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                ((euclid'euclid_scale:real->(num->real)->num->real)
                                 (a':real)
                                (f:num->real))
                               ((euclid'euclid_scale:real->(num->real)->num->real)
                                (b':real)
                               (g:num->real))) =
                               (real_add:real->real->real)
                               ((real_mul:real->real->real) (a':real)
                               ((real_mul:real->real->real) (a':real)
                               (a:real)))
                               ((real_add:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((real_mul:real->real->real) (a':real)
                                ((real_mul:real->real->real) (b':real)
                                (b:real))))
                               ((real_mul:real->real->real) (b':real)
                               ((real_mul:real->real->real) (b':real)
                               ((euclid'dot:(num->real)->(num->real)->real)
                                (g:num->real)
                               (g:num->real))))) [40];
                    !(c:real).
                        (euclid'dot:(num->real)->(num->real)->real)
                        (g:num->real)
                        (g:num->real) =
                        (c:real)
                        ==> (euclid'dot:(num->real)->(num->real)->real)
                            (f:num->real)
                            (g:num->real) =
                            (b:real)
                        ==> (euclid'dot:(num->real)->(num->real)->real)
                            (f:num->real)
                            (f:num->real) =
                            (a:real)
                        ==> (euclid'dot:(num->real)->(num->real)->real)
                            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              ((real_neg:real->real) (b:real))
                             (f:num->real))
                            ((euclid'euclid_scale:real->(num->real)->num->real)
                             (a:real)
                            (g:num->real)))
                            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              ((real_neg:real->real) (b:real))
                             (f:num->real))
                            ((euclid'euclid_scale:real->(num->real)->num->real)
                             (a:real)
                            (g:num->real))) =
                            (real_add:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_neg:real->real) (b:real))
                            ((real_mul:real->real->real)
                             ((real_neg:real->real) (b:real))
                            (a:real)))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)2)
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             ((real_mul:real->real->real) (a:real)
                             (b:real))))
                            ((real_mul:real->real->real) (a:real)
                            ((real_mul:real->real->real) (a:real)
                            (c:real))))
                        ==> (!(a':real) (b':real).
                                 (euclid'dot:(num->real)->(num->real)->real)
                                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                  ((euclid'euclid_scale:real->(num->real)->num->real)
                                   (a':real)
                                  (f:num->real))
                                 ((euclid'euclid_scale:real->(num->real)->num->real)
                                  (b':real)
                                 (g:num->real)))
                                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                  ((euclid'euclid_scale:real->(num->real)->num->real)
                                   (a':real)
                                  (f:num->real))
                                 ((euclid'euclid_scale:real->(num->real)->num->real)
                                  (b':real)
                                 (g:num->real))) =
                                 (real_add:real->real->real)
                                 ((real_mul:real->real->real) (a':real)
                                 ((real_mul:real->real->real) (a':real)
                                 (a:real)))
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real)
                                   (a':real)
                                  ((real_mul:real->real->real)
                                   (b':real)
                                  (b:real))))
                                 ((real_mul:real->real->real) (b':real)
                                 ((real_mul:real->real->real) (b':real)
                                 (c:real)))))
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             (a:real)))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)2)
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             ((real_mul:real->real->real) (a:real)
                             (b:real))))
                            ((real_mul:real->real->real) (a:real)
                            ((real_mul:real->real->real) (a:real)
                            (c:real)))))
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (c:real)
                        ==> (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (a:real)
                        ==> (real_le:real->real->bool)
                            ((real_mul:real->real->real) (b:real)
                            (b:real))
                            ((real_mul:real->real->real) (a:real)
                            (c:real)) [41]
                    proof
                      let c be real;
                      assume (euclid'dot:(num->real)->(num->real)->real)
                             (g:num->real)
                             (g:num->real) =
                             (c:real) [42];
                      assume (euclid'dot:(num->real)->(num->real)->real)
                             (f:num->real)
                             (g:num->real) =
                             (b:real) [43];
                      assume (euclid'dot:(num->real)->(num->real)->real)
                             (f:num->real)
                             (f:num->real) =
                             (a:real) [44];
                      assume (euclid'dot:(num->real)->(num->real)->real)
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               ((real_neg:real->real) (b:real))
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (a:real)
                             (g:num->real)))
                             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                              ((euclid'euclid_scale:real->(num->real)->num->real)
                               ((real_neg:real->real) (b:real))
                              (f:num->real))
                             ((euclid'euclid_scale:real->(num->real)->num->real)
                              (a:real)
                             (g:num->real))) =
                             (real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             ((real_mul:real->real->real)
                              ((real_neg:real->real) (b:real))
                             (a:real)))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_mul:real->real->real)
                               ((real_neg:real->real) (b:real))
                              ((real_mul:real->real->real) (a:real)
                              (b:real))))
                             ((real_mul:real->real->real) (a:real)
                             ((real_mul:real->real->real) (a:real)
                             (c:real)))) [45];
                      assume !(a':real) (b':real).
                                 (euclid'dot:(num->real)->(num->real)->real)
                                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                  ((euclid'euclid_scale:real->(num->real)->num->real)
                                   (a':real)
                                  (f:num->real))
                                 ((euclid'euclid_scale:real->(num->real)->num->real)
                                  (b':real)
                                 (g:num->real)))
                                 ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                                  ((euclid'euclid_scale:real->(num->real)->num->real)
                                   (a':real)
                                  (f:num->real))
                                 ((euclid'euclid_scale:real->(num->real)->num->real)
                                  (b':real)
                                 (g:num->real))) =
                                 (real_add:real->real->real)
                                 ((real_mul:real->real->real) (a':real)
                                 ((real_mul:real->real->real) (a':real)
                                 (a:real)))
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real)
                                   (a':real)
                                  ((real_mul:real->real->real)
                                   (b':real)
                                  (b:real))))
                                 ((real_mul:real->real->real) (b':real)
                                 ((real_mul:real->real->real) (b':real)
                                 (c:real)))) [46];
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (a:real)
                          ((real_mul:real->real->real) (b:real)
                          (b:real)))
                          ((real_mul:real->real->real) (a:real)
                          ((real_mul:real->real->real) (a:real)
                          (c:real)))
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [47]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (a:real) [48];
                        assume (real_le:real->real->bool)
                               ((real_of_num:num->real)0)
                               (c:real) [49];
                        assume (real_le:real->real->bool)
                               ((real_of_num:num->real)0)
                               (a:real) [50];
                        assume (real_le:real->real->bool)
                               ((real_mul:real->real->real) (a:real)
                               ((real_mul:real->real->real) (b:real)
                               (b:real)))
                               ((real_mul:real->real->real) (a:real)
                               ((real_mul:real->real->real) (a:real)
                               (c:real))) [51];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real) /\
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real) (a:real)
                        ((real_mul:real->real->real) (b:real) (b:real)))
                        ((real_mul:real->real->real) (a:real)
                        ((real_mul:real->real->real) (a:real) (c:real))) [52]
                          by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"] (ASM_REWRITE_TAC []),51,50,49,48;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real) (b:real) (b:real))
                        ((real_mul:real->real->real) (a:real) (c:real)) [53]
                          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (MATCH_MP_TAC (SPEC (parse_term "a:real") REAL_LE_LCANCEL_IMP)),51,50,49,48,52;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),51,50,49,48,53;
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real) (a:real)
                      ((real_mul:real->real->real) (b:real) (b:real)))
                      ((real_mul:real->real->real) (a:real)
                      ((real_mul:real->real->real) (a:real) (c:real)))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [54]
                        by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),47;
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (a:real)
                       ((real_mul:real->real->real) (a:real) (c:real)))
                      ((real_mul:real->real->real)
                       ((real_neg:real->real) (b:real))
                      ((real_mul:real->real->real) (a:real) (b:real))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [55]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term "(&.0 <=. (a*.a*.c +. (--.b)*.a*.b)) <=> (a*b*b <=. a*a*c)")]),54;
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (a:real)
                       ((real_mul:real->real->real) (a:real) (c:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real)))
                      ((real_of_num:num->real)0)))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [56]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x +. (&.0) = x")]),55;
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (a:real)
                       ((real_mul:real->real->real) (a:real) (c:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real)))
                      ((real_mul:real->real->real) (b:real)
                      ((real_mul:real->real->real) (b:real) (a:real))))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [57]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(--. b) *. a*. b + b*.b*.a = (&.0)")]),56;
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (a:real)
                       ((real_mul:real->real->real) (a:real) (c:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real)))
                      ((real_mul:real->real->real)
                       ((real_neg:real->real) (b:real))
                      ((real_mul:real->real->real)
                       ((real_neg:real->real) (b:real))
                      (a:real))))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [58]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(a *. ((--. b)*.c) = --. (a *. (b*.c)))/\\ (--. ((--. a) *. b) = a *.b )")]),57;
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       (a:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)2)
                       ((real_mul:real->real->real)
                        ((real_neg:real->real) (b:real))
                       ((real_mul:real->real->real) (a:real) (b:real))))
                      ((real_mul:real->real->real) (a:real)
                      ((real_mul:real->real->real) (a:real) (c:real)))))
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          (c:real)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (a:real)
                      ==> (real_le:real->real->bool)
                          ((real_mul:real->real->real) (b:real)
                          (b:real))
                          ((real_mul:real->real->real) (a:real)
                          (c:real)) [59]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(&.2 *. x = x + x)"); REAL_ADD_AC]),58;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),4,3,10,46,45,44,43,42,59;
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_neg:real->real) (b:real))
                     ((real_mul:real->real->real)
                      ((real_neg:real->real) (b:real))
                     (a:real)))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)2)
                     ((real_mul:real->real->real)
                      ((real_neg:real->real) (b:real))
                     ((real_mul:real->real->real) (a:real) (b:real))))
                    ((real_mul:real->real->real) (a:real)
                    ((real_mul:real->real->real) (a:real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (g:num->real)
                    (g:num->real))))))
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (a:real)
                    ==> (real_le:real->real->bool)
                        ((real_mul:real->real->real) (b:real) (b:real))
                        ((real_mul:real->real->real) (a:real)
                        ((euclid'dot:(num->real)->(num->real)->real)
                         (g:num->real)
                        (g:num->real))) [60]
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"] 1 (ABBREV_TAC (parse_term "c = dot g g")),4,3,10,40,39,38,37,41;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,10,40,39,38,37,60;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))
                   ((real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))
                   (a:real)))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)2)
                   ((real_mul:real->real->real)
                    ((real_neg:real->real)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))
                   ((real_mul:real->real->real) (a:real)
                   ((euclid'dot:(num->real)->(num->real)->real)
                    (f:num->real)
                   (g:num->real)))))
                  ((real_mul:real->real->real) (a:real)
                  ((real_mul:real->real->real) (a:real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (g:num->real)
                  (g:num->real))))))
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (a:real)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((euclid'dot:(num->real)->(num->real)->real)
                       (g:num->real)
                      (g:num->real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (a:real)
                  ==> (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((euclid'dot:(num->real)->(num->real)->real)
                        (f:num->real)
                       (g:num->real))
                      ((euclid'dot:(num->real)->(num->real)->real)
                       (f:num->real)
                      (g:num->real)))
                      ((real_mul:real->real->real) (a:real)
                      ((euclid'dot:(num->real)->(num->real)->real)
                       (g:num->real)
                      (g:num->real))) [61]
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"] 1 (ABBREV_TAC (parse_term "b = dot f g")),4,3,10,35,34,33,36;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),4,3,10,35,34,33,61;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)2)
                 ((real_mul:real->real->real)
                  ((real_neg:real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (g:num->real)))
                 ((real_mul:real->real->real)
                  ((euclid'dot:(num->real)->(num->real)->real)
                   (f:num->real)
                  (f:num->real))
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (g:num->real)))))
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real))))))
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (f:num->real))
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (g:num->real)
                    (g:num->real))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (f:num->real))
                ==> (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (g:num->real))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))
                    ((real_mul:real->real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (f:num->real))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (g:num->real)
                    (g:num->real))) [62]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (ABBREV_TAC (parse_term "a = dot f f")),4,3,10,20,22,32;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (f:num->real))
                ==> (real_le:real->real->bool)
                    ((real_mul:real->real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (g:num->real))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (f:num->real)
                    (g:num->real)))
                    ((real_mul:real->real->real)
                     ((euclid'dot:(num->real)->(num->real)->real)
                      (f:num->real)
                     (f:num->real))
                    ((euclid'dot:(num->real)->(num->real)->real)
                     (g:num->real)
                    (g:num->real))) [63]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (REPEAT (UNDISCH_FIND_TAC (parse_term "(<=.)"))),4,3,10,20,22,24,26,28,62;
                (real_le:real->real->bool)
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (g:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real)))
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real))) [64]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 2 (SUBGOAL_TAC (parse_term "&.0 <. dot f f")),4,3,10,20,22,24,26,28,31,63;
                (real_le:real->real->bool)
                ((sqrt:real->real)
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (g:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real))))
                ((sqrt:real->real)
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real)))) [65]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (MATCH_MP_TAC SQRT_MONO_LE),4,3,10,20,22,24,26,28,64;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real)))
                ((sqrt:real->real)
                ((real_mul:real->real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real))
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real)))) [66]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (REWRITE_TAC [GSYM POW_2_SQRT_ABS; POW_2]),4,3,10,20,22,24,26,28,65;
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (f:num->real)
                (g:num->real)))
                ((real_mul:real->real->real)
                 ((sqrt:real->real)
                 ((euclid'dot:(num->real)->(num->real)->real)
                  (f:num->real)
                 (f:num->real)))
                ((sqrt:real->real)
                ((euclid'dot:(num->real)->(num->real)->real)
                 (g:num->real)
                (g:num->real)))) [67]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; "Z-7"] 1 (ASM_SIMP_TAC [GSYM SQRT_MUL]),4,3,10,20,22,24,26,28,66;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),4,3,10,20,22,24,26,28,67;
              (real_le:real->real->bool)
              ((real_abs:real->real)
              ((euclid'dot:(num->real)->(num->real)->real)
               (f:num->real)
              (g:num->real)))
              ((real_mul:real->real->real)
               ((sqrt:real->real)
               ((euclid'dot:(num->real)->(num->real)->real)
                (f:num->real)
               (f:num->real)))
              ((sqrt:real->real)
              ((euclid'dot:(num->real)->(num->real)->real)
               (g:num->real)
              (g:num->real)))) [68]
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; "Z-6"] 1 (ASSUME_TAC (SPEC (parse_term "g:num->real") dot_nonneg)),4,3,10,20,22,24,26,27;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,10,20,22,24,26,68;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
            ((real_mul:real->real->real)
             ((sqrt:real->real)
             ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
             (f:num->real)))
            ((sqrt:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (g:num->real)
            (g:num->real)))) [69]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"] 1 (ASSUME_TAC (SPEC (parse_term "f:num->real") dot_nonneg)),4,3,10,20,22,24,25;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
            (g:num->real)))
            ((real_mul:real->real->real)
             ((euclid'norm:(num->real)->real) (f:num->real))
            ((euclid'norm:(num->real)->real) (g:num->real))) [70]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"] 1 (REWRITE_TAC [norm]),4,3,10,20,22,24,69;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),4,3,10,20,22,24,70;
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
          (g:num->real)))
          ((real_mul:real->real->real)
           ((euclid'norm:(num->real)->real) (f:num->real))
          ((euclid'norm:(num->real)->real) (g:num->real))) [71] by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"] 1 (CLEAN_THEN
  (SPEC (parse_term "(--.(dot f g)) *# f + (dot f f)*# g") dot_nonneg)
  ASSUME_TAC),4,3,10,20,22,23;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),4,3,10,20,22,71;
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
        (g:num->real)))
        ((real_mul:real->real->real)
         ((euclid'norm:(num->real)->real) (f:num->real))
        ((euclid'norm:(num->real)->real) (g:num->real))) [72]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (FIRST_ASSUM
  (fun th ->
     ASSUME_TAC
       (SPECL [parse_term " --. (dot f g)"; parse_term "dot f f"] th))),4,3,10,20,21;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,3,10,20,72;
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
      (g:num->real)))
      ((real_mul:real->real->real)
       ((euclid'norm:(num->real)->real) (f:num->real))
      ((euclid'norm:(num->real)->real) (g:num->real))) [73] by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 2 (SUBGOAL_THEN
  (parse_term
     "!a b. (dot (a *# f + b *# g) (a *# f + b *# g)) = a*a*(dot f f) + (&.2)*a*b*(dot f g) + b*b*(dot g g)")
  ASSUME_TAC),4,3,10,11,19;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,10,73;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((euclid'dot:(num->real)->(num->real)->real) (f:num->real)
    (g:num->real)))
    ((real_mul:real->real->real)
     ((euclid'norm:(num->real)->real) (f:num->real))
    ((euclid'norm:(num->real)->real) (g:num->real))) [74]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (DISJ_CASES_TAC (TAUT (parse_term "(f = euclid0 ) \\/ ~(f = euclid0)"))),4,3,5,9;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,74;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
(* }}} *)

let norm_dot = prove_by_refinement(
  `!h. norm(h) * norm(h) = (dot h h)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1489:4:norm_dot:0", {miz|forall h. norm h * norm h = dot h h
proof
  forall h. sqrt (dot h h) pow 2 = dot h h [sufficient2] by REWRITE_TAC [SQRT_POW2; dot_nonneg];
  forall h. sqrt (dot h h) * sqrt (dot h h) = dot h h [sufficient] by ONCE_REWRITE_TAC [GSYM POW_2], sufficient2;
qed by REWRITE_TAC [norm], sufficient;
|miz}))]);;
(* }}} *)

let norm_triangle = prove_by_refinement(
  `!f g. (euclidean f) /\ (euclidean g) ==>
    (norm (f+g) <=. norm(f) + norm(g))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1499:4:norm_triangle:0", {miz|forall f g.
    euclidean f /\ euclidean g
    ==> norm (euclid_plus f g) <= norm f + norm g
proof
  let f g be num->real;
  assume euclidean f /\ euclidean g [hyp];
  &0 <= norm f + norm g /\
  norm (euclid_plus f g) * norm (euclid_plus f g) <=
  (norm f + norm g) * (norm f + norm g) [sufficient2]
  proof
    thus &0 <= norm f + norm g
    proof
      &0 <= norm f /\ &0 <= norm g [sufficient10] by REWRITE_TAC [norm_nonneg];
    qed by MATCH_MP_TAC
      (REAL_ARITH `(&.0 <=. x) /\ (&.0 <=. y) ==> (&.0 <= x+y)`), sufficient10;
    thus norm (euclid_plus f g) * norm (euclid_plus f g) <=
    (norm f + norm g) * (norm f + norm g)
    proof
      dot f g = dot g f /\ dot f g <= norm f * norm g [sufficient9]
      proof
        thus dot f g = dot g f by REWRITE_TAC [dot_comm];
        thus dot f g <= norm f * norm g by ASM_MESON_TAC
          [cauchy_schwartz; REAL_LE_TRANS; REAL_ARITH `x <=. ||. x`], hyp;
      end;
      dot f g + dot g f + dot g g <=
      dot g g + norm f * norm g + norm f * norm g [sufficient8] by MATCH_MP_TAC
        (REAL_ARITH `(a=b)/\ (a<=. e) ==>((a+b+c) <= (c+e+e))`), sufficient9;
      dot f f + dot f g + dot g f + dot g g <=
      dot f f + dot g g + norm f * norm g + norm f * norm g [sufficient7] by MATCH_MP_TAC (REAL_ARITH `(b<=.c)==>((a+.b) <=. (a+c))`), sufficient8;
      (dot f f + dot f g) + dot g f + dot g g <=
      dot f f + norm f * norm g + norm f * norm g + dot g g [sufficient6] by REWRITE_TAC [REAL_ADD_AC], sufficient7;
      (dot f f + dot f g) + dot g f + dot g g <=
      dot f f + norm f * norm g + norm g * norm f + dot g g [sufficient5] by REWRITE_TAC [REAL_MUL_AC], sufficient6;
      dot (euclid_plus f g) (euclid_plus f g) <=
      dot f f + norm f * norm g + norm g * norm f + dot g g [sufficient4] by ASM_SIMP_TAC
        [euclidean_add_closure; dot_linear_euclidean; dot_linear2_euclidean], hyp, sufficient5;
      norm (euclid_plus f g) * norm (euclid_plus f g) <=
      norm f * norm f + norm f * norm g + norm g * norm f + norm g * norm g [sufficient3] by REWRITE_TAC [norm_dot], sufficient4;
    qed by REWRITE_TAC [REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB; REAL_ADD_AC], sufficient3;
  end;
  &0 <= norm (euclid_plus f g) /\
  &0 <= norm f + norm g /\
  norm (euclid_plus f g) * norm (euclid_plus f g) <=
  (norm f + norm g) * (norm f + norm g) [sufficient] by REWRITE_TAC [norm_nonneg], sufficient2;
qed by MATCH_MP_TAC square_le, sufficient;
|miz}))]);;
(* }}} *)



(* ------------------------------------------------------------------ *)
(* Metric Space *)
(* ------------------------------------------------------------------ *)

let metric_space_zero = prove_by_refinement(
 `!(X:A->bool) d a. (metric_space(X,d) /\ (X a) ==> (d a a = (&.0)))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1529:4:metric_space_zero:0", {miz|!(X:A->bool) d a. (metric_space (X,d) /\ X a ==> d a a = &0) by MESON_TAC [metric_space];
|miz}))]);;
(* }}} *)

let metric_space_symm = prove_by_refinement(
 `!(X:A->bool) d a b. (metric_space(X,d) /\ (X a) /\ (X b) ==>
   (d a b = d b a))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1536:4:metric_space_symm:0", {miz|!(X:A->bool) d a b. (metric_space (X,d) /\ X a /\ X b ==> d a b = d b a) by MESON_TAC [metric_space];
|miz}))]);;
(* }}} *)

let metric_space_triangle = prove_by_refinement(
 `!(X:A->bool) d a b c. (metric_space(X,d) /\ (X a) /\ (X b) /\ (X c)
   ==> (d a c <=. d a b +. d b c))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1545:4:metric_space_triangle:0", {miz|!(X:A->bool) d a b c. (metric_space (X,d) /\ X a /\ X b /\ X c ==> d a c <= d a b + d b c) by MESON_TAC [metric_space];
|miz}))]);;
(* }}} *)

let metric_subspace = prove_by_refinement(
  `!X Y d. (Y SUBSET (X:A->bool)) /\ (metric_space (X,d)) ==>
    (metric_space (Y,d))`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1554:4:metric_subspace:0", {miz|!(X:A->bool) (Y:A->bool) (d:A->A->real).
    (Y:A->bool) SUBSET (X:A->bool) /\
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real))
    ==> (euclid'metric_space:(A->bool)#(A->A->real)->bool)
        ((Y:A->bool),(d:A->A->real)) [1]
proof
  !(X:A->bool) (Y:A->bool) (d:A->A->real).
      (!(x:A). (Y:A->bool) (x:A) ==> (X:A->bool) (x:A))
      ==> (!(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))))
      ==> (!(x:A) (y:A) (z:A).
               (Y:A->bool) (x:A) /\
               (Y:A->bool) (y:A) /\
               (Y:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A)))) [2]
  proof
    let X Y be A->bool;
    let d be A->A->real;
    assume !(x:A). (Y:A->bool) (x:A) ==> (X:A->bool) (x:A) [3];
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [4];
    !(x:A) (y:A) (z:A).
    (Y:A->bool) (x:A)
    ==> (Y:A->bool) (y:A)
    ==> (Y:A->bool) (z:A)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((d:A->A->real) (x:A) (y:A)) /\
    ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
    (x:A) =
    (y:A) /\
    (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
    (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
    ((real_add:real->real->real) ((d:A->A->real) (x:A) (y:A))
    ((d:A->A->real) (y:A) (z:A))) [5]
    proof
      let x y z be A;
      assume (Y:A->bool) (x:A) [6];
      assume (Y:A->bool) (y:A) [7];
      assume (Y:A->bool) (z:A) [8];
      ((X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((d:A->A->real) (x:A) (y:A)) /\
           ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
           (x:A) =
           (y:A) /\
           (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
           (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
           ((real_add:real->real->real) ((d:A->A->real) (x:A) (y:A))
           ((d:A->A->real) (y:A) (z:A))))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((d:A->A->real) (x:A) (y:A)) /\
          ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
          (x:A) =
          (y:A) /\
          (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
          (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
          ((real_add:real->real->real) ((d:A->A->real) (x:A) (y:A))
          ((d:A->A->real) (y:A) (z:A))) [9]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-4"; "Z-3"; "Z-2"] (ASM_SIMP_TAC []),3,8,7,6;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-2"] 1 (UNDISCH_FIND_THEN (parse_term "( /\\ )")
  (fun t ->
     MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"; parse_term "z:A"] t))),4,3,8,7,6,9;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_ALL_TAC),4,3,5;
  !(X:A->bool) (Y:A->bool) (d:A->A->real).
      (!(x:A). (Y:A->bool) (x:A) ==> (X:A->bool) (x:A)) /\
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> (!(x:A) (y:A) (z:A).
               (Y:A->bool) (x:A) /\
               (Y:A->bool) (y:A) /\
               (Y:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; metric_space; IN]),10;
|miz}))]);;
(* }}} *)

let metric_euclidean = prove_by_refinement(
  `metric_space (euclidean,d_euclid)`,
(* {{{ *)
  [
  REWRITE_TAC[metric_space;d_euclid];
  DISCH_ALL_TAC;
  CONJ_TAC;
  REWRITE_TAC[norm_nonneg];
  CONJ_TAC;
  EQ_TAC;
  REWRITE_TAC[norm];
  ONCE_REWRITE_TAC[REAL_ARITH `(&.0 = x) <=> (x = (&.0))`];
  ASM_SIMP_TAC[dot_nonneg;SQRT_EQ_0];
  DISCH_TAC;
  SUBGOAL_TAC `x - y = euclid0`;
  ASM_MESON_TAC[dot_zero_euclidean;euclidean_sub_closure];
  REWRITE_TAC[euclid_minus;euclid0];
  DISCH_TAC THEN (MATCH_MP_TAC EQ_EXT);
  X_GEN_TAC `n:num`;
  FIRST_ASSUM  (fun t -> ASSUME_TAC (BETA_RULE (AP_THM t `n:num`)));
  ASM_MESON_TAC [REAL_ARITH `(a = b) <=> (a-.b = (&.0))`];
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  SUBGOAL_THEN `(y:num->real) - y = euclid0` (fun t-> REWRITE_TAC[t]);
  REWRITE_TAC[euclid0;euclid_minus];
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC THEN BETA_TAC;
  REAL_ARITH_TAC;
  REWRITE_TAC[norm;dot_lzero;SQRT_0];
  CONJ_TAC;
  SUBGOAL_THEN `x - y = (euclid_neg (y-x))` ASSUME_TAC;
  REWRITE_TAC[euclid_neg;euclid_minus];
  MATCH_MP_TAC EQ_EXT THEN GEN_TAC THEN BETA_TAC;
  REAL_ARITH_TAC;
  ASM_MESON_TAC[norm_neg];
  SUBGOAL_THEN `(x-z) = euclid_plus(x - y)  (y-z)` (fun t -> REWRITE_TAC[t]);
  REWRITE_TAC[euclid_plus;euclid_minus];
  MATCH_MP_TAC EQ_EXT THEN GEN_TAC THEN BETA_TAC THEN REAL_ARITH_TAC;
  ASM_SIMP_TAC[norm_triangle;euclidean_sub_closure;euclidean_sub_closure];
  ]);;
(* }}} *)

let metric_euclid = prove_by_refinement(
  `!n. metric_space (euclid n,d_euclid)`,
(* {{{ *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1608:4:metric_euclid:0", {miz|forall n. metric_space (euclid n,d_euclid)
proof
  let n be num;
  forall x. euclid n x ==> euclidean x [sufficient2] by MESON_TAC [euclidean];
  euclid n SUBSET euclidean /\ metric_space (euclidean,d_euclid) [sufficient] by REWRITE_TAC [metric_euclidean; SUBSET; IN], sufficient2;
qed by MATCH_MP_TAC (ISPEC `euclidean` metric_subspace), sufficient;
|miz}))]);;
(* }}} *)

let euclid1_abs = prove_by_refinement(
  `!x y. (euclid 1 x) /\ (euclid 1 y) ==>
     ((d_euclid x y) = (abs ((x 0) -. (y 0))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1619:4:euclid1_abs:0", {miz|forall x y. euclid 1 x /\ euclid 1 y ==> d_euclid x y = abs (x 0 - y 0)
proof
  forall x y.
      euclid 1 x /\ euclid 1 y
      ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) =
          abs (x 0 - y 0) [sufficient]
  proof
    let x y be num->real;
    assume euclid 1 x /\ euclid 1 y [hyp];
    euclid 1 (euclid_minus x y) [first] by ASM_MESON_TAC [euclid_sub_closure], hyp;
    euclid 1 (euclid_minus x y)
    ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) = abs (x 0 - y 0) [second]
    proof
      assume euclid 1 (euclid_minus x y) [hyp2];
      1 <=| 1 [fact] by MATCH_ACCEPT_TAC (prove (`1 <= 1`, ARITH_TAC));
      sqrt ((x 0 - y 0) * (x 0 - y 0)) = abs (x 0 - y 0) [sufficient9] by ASM_MESON_TAC [REAL_POW_2; POW_2_SQRT_ABS], hyp, hyp2, fact;
      sqrt (euclid_minus x y 0 * euclid_minus x y 0) = abs (x 0 - y 0) [sufficient8] by REWRITE_TAC [euclid_minus], sufficient9;
      sqrt (euclid_minus x y (0 +| 0) * euclid_minus x y (0 +| 0)) =
      abs (x 0 - y 0) [sufficient7] by REWRITE_TAC [ARITH_RULE `0 +| 0 = 0`], sufficient8;
      sqrt (&0 + euclid_minus x y (0 +| 0) * euclid_minus x y (0 +| 0)) =
      abs (x 0 - y 0) [sufficient6] by REWRITE_TAC [REAL_ARITH `&.0 + x = x`], sufficient7;
      sqrt (sum (0,SUC 0) (\i. euclid_minus x y i * euclid_minus x y i)) =
      abs (x 0 - y 0) [sufficient5] by REWRITE_TAC [sum], sufficient6;
      sqrt (sum (0,1) (\i. euclid_minus x y i * euclid_minus x y i)) =
      abs (x 0 - y 0) [sufficient4] by REWRITE_TAC [prove (`1 = SUC 0`, ARITH_TAC)], sufficient5;
      dot (euclid_minus x y) (euclid_minus x y) =
      sum (0,1) (\i. euclid_minus x y i * euclid_minus x y i)
      ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) = abs (x 0 - y 0) [sufficient3] by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp, hyp2, fact, sufficient4;
      (1 <=| 1 /\ euclid 1 (euclid_minus x y) /\ euclid 1 (euclid_minus x y)
       ==> dot (euclid_minus x y) (euclid_minus x y) =
           sum (0,1) (\i. euclid_minus x y i * euclid_minus x y i))
      ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) = abs (x 0 - y 0) [sufficient2] by ASM_REWRITE_TAC [], hyp, hyp2, fact, sufficient3;
    qed by MP_TAC
      (SPECL
         [`(x-y):num->real`;
         `(x-y):num->real`;
         `1`;
         `1`] dot_updim), hyp, hyp2, fact, sufficient2;
  qed by SUBGOAL_TAC `euclid 1 (x - y)`, hyp, first, second;
qed by REWRITE_TAC [d_euclid; norm], sufficient;
|miz}))]);;
  (* }}} *)

let coord_dirac = prove_by_refinement(
  `!i t. coord i (t *# dirac_delta i ) = t`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1642:4:coord_dirac:0", {miz|forall i t. coord i (t *# dirac_delta i) = t
proof
  forall t. t * &1 = t [sufficient] by ARITH_TAC;
qed by REWRITE_TAC [coord; dirac_delta; euclid_scale], sufficient;
|miz}))]);;

  (* }}} *)

let dirac_0 = prove_by_refinement(
  `!x. (x *# dirac_delta 0) 0 = x`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1653:4:dirac_0:0", {miz|forall x. (x *# dirac_delta 0) 0 = x
proof
  let x be real;
  x * &1 = x [sufficient] by REDUCE_TAC;
qed by REWRITE_TAC [dirac_delta; euclid_scale], sufficient;
|miz}))]);;
  (* }}} *)

let euclid1_dirac = prove_by_refinement(
  `!x. euclid 1 x <=> (x = (x 0) *# (dirac_delta 0))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1663:4:euclid1_dirac:0", {miz|!(x:num->real).
    (euclid'euclid:num->(num->real)->bool) 1 (x:num->real) =
    (x:num->real) =
    (euclid'euclid_scale:real->(num->real)->num->real)
    ((x:num->real) 0)
    ((dirac_delta:num->num->real) 0) [1]
proof
  let x be num->real;
  (!(m:num).
       1 <= (m:num)
       ==> (x:num->real) (m:num) = (real_of_num:num->real)0)
  ==> (x:num->real) =
      (\(i:num).
           (real_mul:real->real->real) ((x:num->real) 0)
           (if 0 = (i:num)
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0)) [2]
  proof
    assume !(m:num).
               1 <= (m:num)
               ==> (x:num->real) (m:num) = (real_of_num:num->real)0 [3];
    !(n:num).
        (x:num->real) (n:num) =
        (\(i:num).
             (real_mul:real->real->real) ((x:num->real) 0)
             (if 0 = (i:num)
              then (real_of_num:num->real)1
              else (real_of_num:num->real)0))
        (n:num) [4]
    proof
      let n be num;
      0 = (n:num)
      ==> (x:num->real) (n:num) =
          (real_mul:real->real->real) ((x:num->real) 0)
          ((real_of_num:num->real)1) [5]
      proof
        assume 0 = (n:num) [6];
        (x:num->real) (n:num) = (x:num->real) 0 [7]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_REWRITE_TAC []),3,6;
        (x:num->real) (n:num) =
        (real_mul:real->real->real) ((x:num->real) 0)
        ((real_of_num:num->real)1) [8]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REDUCE_TAC),3,6,7;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),3,6,8;
      ~(0 = (n:num))
      ==> (x:num->real) (n:num) =
          (real_mul:real->real->real) ((x:num->real) 0)
          ((real_of_num:num->real)0) [9]
      proof
        assume ~(0 = (n:num)) [10];
        (x:num->real) (n:num) = (real_of_num:num->real)0 [11]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_SIMP_TAC [ARITH_RULE (parse_term "(~(0=m))==>(1<=| m)")]),3,10;
        (x:num->real) (n:num) =
        (real_mul:real->real->real) ((x:num->real) 0)
        ((real_of_num:num->real)0) [12]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (REDUCE_TAC),3,10,11;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),3,10,12;
      (x:num->real) (n:num) =
      (real_mul:real->real->real) ((x:num->real) 0)
      (if 0 = (n:num)
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) [13]
        by MIZ3_HOL_BRANCHES ["Z-0"] 2 (COND_CASES_TAC),3,5,9;
      (x:num->real) (n:num) =
      (\(i:num).
           (real_mul:real->real->real) ((x:num->real) 0)
           (if 0 = (i:num)
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0))
      (n:num) [14]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"] 1 (BETA_TAC)),3,13;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC)),3,14;
    !(x':num).
        (x:num->real) (x':num) =
        (\(i:num).
             (real_mul:real->real->real) ((x:num->real) 0)
             (if 0 = (i:num)
              then (real_of_num:num->real)1
              else (real_of_num:num->real)0))
        (x':num) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"] 1 (X_GEN_TAC (parse_term "n:num"))),3,4;
    (x:num->real) =
    (\(i:num).
         (real_mul:real->real->real) ((x:num->real) 0)
         (if 0 = (i:num)
          then (real_of_num:num->real)1
          else (real_of_num:num->real)0)) [16]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (IMATCH_MP_TAC EQ_EXT),3,15;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),3,16;
  (x:num->real) =
  (\(i:num).
       (real_mul:real->real->real) ((x:num->real) 0)
       (if 0 = (i:num)
        then (real_of_num:num->real)1
        else (real_of_num:num->real)0))
  ==> (!(m:num).
           1 <= (m:num)
           ==> (x:num->real) (m:num) = (real_of_num:num->real)0) [17]
  proof
    assume (x:num->real) =
           (\(i:num).
                (real_mul:real->real->real) ((x:num->real) 0)
                (if 0 = (i:num)
                 then (real_of_num:num->real)1
                 else (real_of_num:num->real)0)) [18];
    !(m:num).
        1 <= (m:num)
        ==> (x:num->real) (m:num) = (real_of_num:num->real)0 [19]
    proof
      let m be num;
      assume 1 <= (m:num) [20];
      ~(0 = (m:num))
      ==> (x:num->real) (m:num) = (real_of_num:num->real)0 [21]
      proof
        assume ~(0 = (m:num)) [22];
        (real_mul:real->real->real) ((x:num->real) 0)
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [23]
          by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (REDUCE_TAC),18,22;
        (\(i:num).
             (real_mul:real->real->real) ((x:num->real) 0)
             (if 0 = (i:num)
              then (real_of_num:num->real)1
              else (real_of_num:num->real)0))
        (m:num) =
        (real_of_num:num->real)0 [24]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_REWRITE_TAC [])),18,22,23;
        (x:num->real) (m:num) = (real_of_num:num->real)0 [25]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM ONCE_REWRITE_TAC []),18,22,24;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),18,22,25;
      (x:num->real) (m:num) = (real_of_num:num->real)0 [26]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (MATCH_MP (ARITH_RULE (parse_term "1<= m ==> (~(0=m))")))),18,20,21;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),18,20,26;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),18,19;
  (!(m:num).
       1 <= (m:num)
       ==> (x:num->real) (m:num) = (real_of_num:num->real)0) =
  (x:num->real) =
  (\(i:num).
       (real_mul:real->real->real) ((x:num->real) 0)
       (if 0 = (i:num)
        then (real_of_num:num->real)1
        else (real_of_num:num->real)0)) [27]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,17;
  (euclid'euclid:num->(num->real)->bool) 1 (x:num->real) =
  (x:num->real) =
  (euclid'euclid_scale:real->(num->real)->num->real) ((x:num->real) 0)
  ((dirac_delta:num->num->real) 0) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclid; euclid_scale; dirac_delta]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),28;
|miz}))]);;
  (* }}} *)

(* projection onto the ith coordinate, as a euclidean vector *)
let proj = euclid_def
  `proj i x = (\j. (if (j=0) then (x (i:num)) else (&.0)))`;;

let proj_euclid1 = prove_by_refinement(
  `!i x. euclid 1 (proj i x)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1692:4:proj_euclid1:0", {miz|!(i:num) (x:num->real).
    (euclid'euclid:num->(num->real)->bool) 1
    ((euclid'proj:num->(num->real)->num->real) (i:num) (x:num->real)) [1]
proof
  !(m:num) (i:num) (x:num->real).
      1 <= (m:num)
      ==> (if (m:num) = 0
           then (x:num->real) (i:num)
           else (real_of_num:num->real)0) =
          (real_of_num:num->real)0 [2]
  proof
    let m i be num;
    let x be num->real;
    (m:num) = 0
    ==> 1 <= (m:num)
    ==> (x:num->real) (i:num) = (real_of_num:num->real)0 [3]
    proof
      assume (m:num) = 0 [4];
      1 <= 0 ==> (x:num->real) (i:num) = (real_of_num:num->real)0 [5]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ARITH_TAC),4;
      1 <= (m:num) ==> (x:num->real) (i:num) = (real_of_num:num->real)0 [6]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC []),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),4,6;
    ~((m:num) = 0)
    ==> 1 <= (m:num)
    ==> (real_of_num:num->real)0 = (real_of_num:num->real)0 [7]
    proof
      assume ~((m:num) = 0) [8];
      1 <= (m:num)
      ==> (real_of_num:num->real)0 = (real_of_num:num->real)0 [9]
        by MIZ3_HOL_CONTEXT ["Z-0"] (ARITH_TAC),8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),8,9;
    1 <= (m:num)
    ==> (if (m:num) = 0
         then (x:num->real) (i:num)
         else (real_of_num:num->real)0) =
        (real_of_num:num->real)0 [10]
      by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),10;
  !(i:num) (x:num->real) (m:num).
      1 <= (m:num)
      ==> (if (m:num) = 0
           then (x:num->real) (i:num)
           else (real_of_num:num->real)0) =
          (real_of_num:num->real)0 [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [proj; euclid]),11;
|miz}))]);;
  (* }}} *)

let d_euclid_n = prove_by_refinement(
  `!n x y. ((euclid n x) /\ (euclid n y)) ==> ((d_euclid x y) =
     sqrt(sum (0,n) (\i. (x i - y i) * (x i - y i))))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1705:4:d_euclid_n:0", {miz|forall n x y.
    euclid n x /\ euclid n y
    ==> d_euclid x y = sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i)))
proof
  let n be num;
  let x y be num->real;
  euclid n x /\ euclid n y
  ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) =
      sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) [sufficient]
  proof
    assume euclid n x /\ euclid n y [hyp];
    n <=| n [fact] by MATCH_ACCEPT_TAC (ARITH_RULE `n <=| n`);
    euclid n (euclid_minus x y) [first] by ASM_SIMP_TAC [euclid_sub_closure], hyp;
    euclid n (euclid_minus x y)
    ==> sqrt (dot (euclid_minus x y) (euclid_minus x y)) =
        sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) [second]
    proof
      assume euclid n (euclid_minus x y) [hyp2];
      now [sufficient2]
        assume dot (euclid_minus x y) (euclid_minus x y) =
        sum (0,n) (\i. euclid_minus x y i * euclid_minus x y i) [hyp3];
        thus sqrt (dot (euclid_minus x y) (euclid_minus x y)) =
        sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) by ASM_REWRITE_TAC [euclid_minus], hyp3;
      end;
    qed by CLEAN_ASSUME_TAC
      (SPECL
         [`(x-y):num->real`;
         `(x-y):num->real`;
         `n:num`;
         `n:num`] dot_updim), hyp, fact, hyp2, sufficient2;
  qed by SUBGOAL_TAC `euclid n (x - y)`, hyp, fact, first, second;
qed by REWRITE_TAC [d_euclid; norm], sufficient;
|miz}))]);;

  (* }}} *)

let norm_n = prove_by_refinement(
  `!n x. ((euclid n x) ) ==> ((norm x) =
     sqrt(sum (0,n) (\i. (x i ) * (x i ))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1724:4:norm_n:0", {miz|forall n x. euclid n x ==> norm x = sqrt (sum (0,n) (\i. x i * x i))
proof
  let n be num;
  let x be num->real;
qed by TYPEL_THEN [`x`; `x`; `n`; `n`]
  (fun t ->
     SIMP_TAC [norm; ISPECL t dot_updim; ARITH_RULE `n <=| n`]);
|miz}))]);;
  (* }}} *)

let proj_d_euclid = prove_by_refinement(
  `!i x y. d_euclid (proj i x) (proj i y) = abs (x i -. y i)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1734:4:proj_d_euclid:0", {miz|forall i x y. d_euclid (proj i x) (proj i y) = abs (x i - y i)
proof
  let i be num;
  let x y be num->real;
  sqrt ((x i - y i) * (x i - y i)) = abs (x i - y i) [sufficient5] by MESON_TAC [POW_2_SQRT_ABS; REAL_POW_2];
  sqrt (&0 + (x i - y i) * (x i - y i)) = abs (x i - y i) [sufficient4] by REWRITE_TAC [REAL_ARITH `&.0 + x = x`], sufficient5;
  sqrt (&0 + (proj i x 0 - proj i y 0) * (proj i x 0 - proj i y 0)) =
  abs (x i - y i) [sufficient3] by REWRITE_TAC [proj], sufficient4;
  sqrt
  (&0 +
   (proj i x (0 +| 0) - proj i y (0 +| 0)) *
   (proj i x (0 +| 0) - proj i y (0 +| 0))) =
  abs (x i - y i) [sufficient2] by NUM_REDUCE_TAC, sufficient3;
  sqrt
  (sum (0,1)
  (\i'. (proj i x i' - proj i y i') * (proj i x i' - proj i y i'))) =
  abs (x i - y i) [sufficient] by REWRITE_TAC [ARITH_RULE `1 = SUC 0`; sum], sufficient2;
qed by SIMP_TAC [SPEC `1` d_euclid_n; proj_euclid1], sufficient;
|miz}))]);;
  (* }}} *)

let d_euclid_pos = prove_by_refinement(
  `!x y n. (euclid n x) /\ (euclid n y) ==> (&.0 <=. d_euclid x y)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1748:4:d_euclid_pos:0", {miz|forall x y n. euclid n x /\ euclid n y ==> &0 <= d_euclid x y
proof
  let x y be num->real;
  let n be num;
  assume euclid n x /\ euclid n y [hyp];
  (forall n x y z.
       euclid n x /\ euclid n y /\ euclid n z
       ==> &0 <= d_euclid x y /\
           (&0 = d_euclid x y <=> x = y) /\
           d_euclid x y = d_euclid y x /\
           d_euclid x z <= d_euclid x y + d_euclid y z)
  ==> &0 <= d_euclid x y [sufficient2] by ASM_MESON_TAC [], hyp;
  (forall n. metric_space (euclid n,d_euclid)) ==> &0 <= d_euclid x y [sufficient] by REWRITE_TAC [metric_space; euclidean], sufficient2;
qed by MP_TAC metric_euclid, hyp, sufficient;
|miz}))]);;
  (* }}} *)

let proj_contraction = prove_by_refinement(
  `!n x y i. (euclid n x) /\ (euclid n y) ==>
     abs (x i - (y i)) <=. d_euclid x y`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1759:4:proj_contraction:0", {miz|forall n x y i.
    euclid n x /\ euclid n y ==> abs (x i - y i) <= d_euclid x y
proof
  let n be num;
  let x y be num->real;
  let i be num;
  assume euclid n x /\ euclid n y [hyp];
  &0 <= d_euclid x y /\ abs (x i - y i) pow 2 <= d_euclid x y pow 2 [sufficient2]
  proof
    thus &0 <= d_euclid x y by ASM_MESON_TAC [d_euclid_pos], hyp;
    thus abs (x i - y i) pow 2 <= d_euclid x y pow 2
    proof
      euclid n (euclid_minus x y) [first] by MATCH_MP_TAC euclid_sub_closure, hyp;
      euclid n (euclid_minus x y)
      ==> (x i - y i) pow 2 <=
          sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) pow 2 [second]
      proof
        assume euclid n (euclid_minus x y) [hyp2];
        &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [first2]
        proof
          now [sufficient6]
            let n' be num;
            assume 0 <=| n' [hyp3];
            thus &0 <= (\i. (x i - y i) * (x i - y i)) n'
            proof
              &0 <= (x n' - y n') * (x n' - y n') [sufficient7] by REWRITE_TAC [REAL_LE_SQUARE];
            qed by BETA_TAC, hyp, hyp2, hyp3, sufficient7;
          end;
          forall n. 0 <=| n ==> &0 <= (\i. (x i - y i) * (x i - y i)) n [sufficient5] by DISCH_ALL_TAC, hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC SUM_POS_GEN, sufficient5;
        &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i))
        ==> (x i - y i) pow 2 <=
            sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) pow 2 [second2]
        proof
          &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i))
          ==> (x i - y i) pow 2 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient8]
          proof
            assume &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [hyp4];
            cases;
            suppose n <=| i [case_hyp];
              x i - y i = &0 [sufficient12] by ASM_MESON_TAC [euclid; euclid_minus], hyp, hyp2, hyp4, case_hyp;
              x i - y i = &0 /\ ~(2 = 0) [sufficient11] by NUM_REDUCE_TAC, hyp, hyp2, hyp4, case_hyp, sufficient12;
              (x i - y i) pow 2 = &0 [sufficient10] by REWRITE_TAC [REAL_PROP_ZERO_POW], sufficient11;
              (x i - y i) pow 2 = &0 /\
              &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient9] by ASM_REWRITE_TAC [], hyp, hyp2, hyp4, case_hyp, sufficient10;
            qed by MATCH_MP_TAC
              (REAL_ARITH `(x = (&.0)) /\ (&.0 <=. y) ==> (x <=. y)`), sufficient9;
            suppose ~(n <=| i) [case_hyp2];
              i <| n /\ n = SUC i +| n -| i -| 1
              ==> (x i - y i) pow 2 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient14]
              proof
                assume i <| n /\ n = SUC i +| n -| i -| 1 [hyp5];
                (x i - y i) pow 2 <= sum (0,SUC i) (\i. (x i - y i) * (x i - y i)) /\
                &0 <= sum (SUC i,n -| i -| 1) (\i. (x i - y i) * (x i - y i)) [sufficient17]
                proof
                  thus (x i - y i) pow 2 <= sum (0,SUC i) (\i. (x i - y i) * (x i - y i))
                  proof
                    &0 <= sum (0,i) (\i. euclid_minus x y i * euclid_minus x y i)
                    ==> &0 <= sum (0,i) (\i. (x i - y i) * (x i - y i)) [sufficient23] by REWRITE_TAC [euclid_minus];
                    &0 <= sum (0,i) (\i. (x i - y i) * (x i - y i)) [sufficient22] by MP_TAC
                      (SPECL
                         [`0:num`; `i:num`; `(x:num->real)- y`]
                         REAL_SUM_SQUARE_POS), hyp, hyp2, hyp4, case_hyp2, hyp5, sufficient23;
                    (x i - y i) pow 2 = (x i - y i) * (x i - y i) /\
                    &0 <= sum (0,i) (\i. (x i - y i) * (x i - y i)) [sufficient21] by REWRITE_TAC [REAL_POW_2], sufficient22;
                    (x i - y i) pow 2 <=
                    sum (0,i) (\i. (x i - y i) * (x i - y i)) + (x i - y i) * (x i - y i) [sufficient20] by MATCH_MP_TAC
                      (REAL_ARITH `(a = c) /\ (&.0 <=. b) ==> (a <=. b+c)`), sufficient21;
                    (x i - y i) pow 2 <=
                    sum (0,i) (\i. (x i - y i) * (x i - y i)) +
                    (x (0 +| i) - y (0 +| i)) * (x (0 +| i) - y (0 +| i)) [sufficient19] by REWRITE_TAC [ARITH_RULE `0 +| i = i`], sufficient20;
                  qed by REWRITE_TAC [sum_DEF], sufficient19;
                  thus &0 <= sum (SUC i,n -| i -| 1) (\i. (x i - y i) * (x i - y i))
                  proof
                    &0 <=
                    sum (SUC i,n -| i -| 1) (\i. euclid_minus x y i * euclid_minus x y i)
                    ==> &0 <= sum (SUC i,n -| i -| 1) (\i. (x i - y i) * (x i - y i)) [sufficient18] by REWRITE_TAC [euclid_minus];
                  qed by MP_TAC
                    (SPECL
                       [`SUC i`;
                       `(n:num)-i-1`;
                       `(x:num->real)- y`] REAL_SUM_SQUARE_POS), hyp, hyp2, hyp4, case_hyp2, hyp5, sufficient18;
                end;
                (x i - y i) pow 2 <=
                sum (0,SUC i) (\i. (x i - y i) * (x i - y i)) +
                sum (SUC i,n -| i -| 1) (\i. (x i - y i) * (x i - y i)) [sufficient16] by MATCH_MP_TAC
                  (REAL_ARITH `(a <=. b) /\ (&.0 <=. c)   ==> (a <=. (b +c))`), sufficient17;
                (x i - y i) pow 2 <=
                sum (0,SUC i +| n -| i -| 1) (\i. (x i - y i) * (x i - y i)) [sufficient15] by REWRITE_TAC [GSYM SUM_TWO], sufficient16;
              qed by ASM ONCE_REWRITE_TAC [], hyp, hyp2, hyp4, case_hyp2, hyp5, sufficient15;
              (~(n <=| i) ==> i <| n /\ n = SUC i +| n -| i -| 1)
              ==> (x i - y i) pow 2 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient13] by ASM_REWRITE_TAC [], hyp, hyp2, hyp4, case_hyp2, sufficient14;
            qed by MP_TAC
              (ARITH_RULE
                 `~(n <=| i) ==> (i < n) /\ (n = (SUC i) + (n-i-1))`), hyp, hyp2, hyp4, case_hyp2, sufficient13;
          end;
        qed by SIMP_TAC [SQRT_POW_2], hyp, hyp2, sufficient8;
      qed by SUBGOAL_TAC `&.0 <=. sum (0,n) (\i. (x i - y i)*. (x i - y i))`, hyp, hyp2, first2, second2;
      (x i - y i) pow 2 <=
      sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) pow 2 [sufficient4] by SUBGOAL_TAC `euclid n (x - y)`, hyp, first, second;
      abs (x i - y i) pow 2 <=
      sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) pow 2 [sufficient3] by REWRITE_TAC [REAL_POW2_ABS], sufficient4;
    qed by ASM_SIMP_TAC [d_euclid_n], hyp, sufficient3;
  end;
  &0 <= abs (x i - y i) /\
  &0 <= d_euclid x y /\
  abs (x i - y i) pow 2 <= d_euclid x y pow 2 [sufficient] by REWRITE_TAC [REAL_ABS_POS], sufficient2;
qed by MATCH_MP_TAC REAL_POW_2_LE, sufficient;
|miz}))]);;
  (* }}} *)

let euclid_dirac = prove_by_refinement(
  `!x. (euclid 1 (x *# (dirac_delta 0)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1806:4:euclid_dirac:0", {miz|!(x:real).
    (euclid'euclid:num->(num->real)->bool) 1
    ((euclid'euclid_scale:real->(num->real)->num->real) (x:real)
    ((dirac_delta:num->num->real) 0)) [1]
proof
  !(x:real) (m:num).
      1 <= (m:num)
      ==> (real_mul:real->real->real) (x:real)
          (if 0 = (m:num)
           then (real_of_num:num->real)1
           else (real_of_num:num->real)0) =
          (real_of_num:num->real)0 [2]
  proof
    let x be real;
    let m be num;
    assume 1 <= (m:num) [3];
    ~(0 = (m:num))
    ==> (real_mul:real->real->real) (x:real)
        (if 0 = (m:num)
         then (real_of_num:num->real)1
         else (real_of_num:num->real)0) =
        (real_of_num:num->real)0 [4]
    proof
      assume ~(0 = (m:num)) [5];
      (real_mul:real->real->real) (x:real) ((real_of_num:num->real)0) =
      (real_of_num:num->real)0 [6]
        by MIZ3_HOL_CONTEXT ["Z-0"] (REDUCE_TAC),5;
      (real_mul:real->real->real) (x:real)
      (if 0 = (m:num)
       then (real_of_num:num->real)1
       else (real_of_num:num->real)0) =
      (real_of_num:num->real)0 [7]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC []),5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),5,7;
    (real_mul:real->real->real) (x:real)
    (if 0 = (m:num)
     then (real_of_num:num->real)1
     else (real_of_num:num->real)0) =
    (real_of_num:num->real)0 [8]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (MATCH_MP (ARITH_RULE (parse_term "1 <=| m ==> (~(0=m))")))),3,4;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),3,8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [euclid; dirac_delta; euclid_scale]),2;
|miz}))]);;
  (* }}} *)

let d_euclid_pow2 = prove_by_refinement(
  `!n x y. (euclid n x) /\ (euclid n y) ==>
     ((d_euclid x y) pow 2 = sum (0,n) (\i. (x i - y i) * (x i - y i)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1818:4:d_euclid_pow2:0", {miz|forall n x y.
    euclid n x /\ euclid n y
    ==> d_euclid x y pow 2 = sum (0,n) (\i. (x i - y i) * (x i - y i))
proof
  let n be num;
  let x y be num->real;
  assume euclid n x /\ euclid n y [hyp];
  forall n. 0 <=| n ==> &0 <= (x n - y n) * (x n - y n) [sufficient4] by REDUCE_TAC, hyp;
  forall n. 0 <=| n ==> &0 <= (\i. (x i - y i) * (x i - y i)) n [sufficient3] by BETA_TAC, hyp, sufficient4;
  &0 <= sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient2] by MATCH_MP_TAC SUM_POS_GEN, sufficient3;
  sqrt (sum (0,n) (\i. (x i - y i) * (x i - y i))) pow 2 =
  sum (0,n) (\i. (x i - y i) * (x i - y i)) [sufficient] by REWRITE_TAC [SQRT_POW2], sufficient2;
qed by ASM_SIMP_TAC [d_euclid_n], hyp, sufficient;
|miz}))]);;
  (* }}} *)

let D_EUCLID_BOUND = prove_by_refinement(
  `!n x y eps. ((euclid n x) /\ (euclid n y) /\
     (!i. (abs (x i -. y i) <=. eps))) ==>
    ( d_euclid x y <=. sqrt(&.n)*. eps )`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  SQUARE_TAC;
  SUBCONJ_TAC;
  JOIN 0 1;
  USE 0 (MATCH_MP d_euclid_pos);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  WITH 2 (SPEC `0`);
  USE 4 (MATCH_MP (REAL_ARITH `abs (x) <=. eps ==> &.0 <=. eps`));
  SUBCONJ_TAC;
  ALL_TAC;
  REWRITE_TAC[REAL_MUL_NN];
  DISJ1_TAC;
  CONJ_TAC;
  MATCH_MP_TAC SQRT_POS_LE ;
  REDUCE_TAC;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ASM_SIMP_TAC[d_euclid_pow2];
  SUBGOAL_TAC `!i. ((x:num->real) i -. y i) *. (x i -. y i) <=. eps* eps`;
  GEN_TAC;
  ALL_TAC;
  USE 2 (SPEC `i:num`);
  ABBREV_TAC `t = x i - (y:num->real) i`;
  UND 2;
  REWRITE_TAC[ABS_SQUARE_LE];
  REWRITE_TAC[REAL_POW_MUL];
  ASSUME_TAC (REWRITE_RULE[] ((REDUCE_CONV `&.0 <= &.n`)));
  USE 6 (REWRITE_RULE[GSYM SQRT_POW2]);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ALL_TAC;
  MATCH_MP_TAC SUM_BOUND;
  GEN_TAC;
  DISCH_TAC;
  BETA_TAC;
  REWRITE_TAC[POW_2];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)

let metric_translate = prove_by_refinement(
  `!n x y z . (euclid n x) /\ (euclid n y) /\ (euclid n z) ==>
   (d_euclid (x + z) (y + z) = d_euclid x y)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1881:4:metric_translate:0", {miz|forall n x y z.
    euclid n x /\ euclid n y /\ euclid n z
    ==> d_euclid (euclid_plus x z) (euclid_plus y z) = d_euclid x y
proof
  forall n x y z.
      euclid n x /\ euclid n y /\ euclid n z
      ==> sqrt
          (dot (euclid_minus (euclid_plus x z) (euclid_plus y z))
          (euclid_minus (euclid_plus x z) (euclid_plus y z))) =
          sqrt (dot (euclid_minus x y) (euclid_minus x y)) [sufficient]
  proof
    let n be num;
    let x y z be num->real;
    assume euclid n x /\ euclid n y /\ euclid n z [hyp];
    euclid n (euclid_minus x y) [first] by ASM_SIMP_TAC [euclid_sub_closure], hyp;
    euclid n (euclid_minus x y)
    ==> sqrt
        (dot (euclid_minus (euclid_plus x z) (euclid_plus y z))
        (euclid_minus (euclid_plus x z) (euclid_plus y z))) =
        sqrt (dot (euclid_minus x y) (euclid_minus x y)) [second]
    proof
      assume euclid n (euclid_minus x y) [hyp2];
      euclid n (euclid_minus (euclid_plus x z) (euclid_plus y z)) [first2] by ASM_SIMP_TAC [euclid_sub_closure; euclid_add_closure], hyp;
      euclid n (euclid_minus (euclid_plus x z) (euclid_plus y z))
      ==> sqrt
          (dot (euclid_minus (euclid_plus x z) (euclid_plus y z))
          (euclid_minus (euclid_plus x z) (euclid_plus y z))) =
          sqrt (dot (euclid_minus x y) (euclid_minus x y)) [second2]
      proof
        assume euclid n (euclid_minus (euclid_plus x z) (euclid_plus y z)) [hyp3];
        euclid_minus (euclid_plus x z) (euclid_plus y z) = euclid_minus x y [first3]
        proof
          now [sufficient4]
            let i be num;
            thus euclid_minus (euclid_plus x z) (euclid_plus y z) i = euclid_minus x y i
            proof
              (x i + z i) - (y i + z i) = x i - y i [sufficient5] by REAL_ARITH_TAC, hyp, hyp2, hyp3;
            qed by REWRITE_TAC [euclid_minus; euclid_plus], sufficient5;
          end;
          forall x'.
              euclid_minus (euclid_plus x z) (euclid_plus y z) x' =
              euclid_minus x y x' [sufficient3] by X_GEN_TAC `i:num`, hyp, hyp2, hyp3, sufficient4;
        qed by IMATCH_MP_TAC EQ_EXT, hyp, hyp2, hyp3, sufficient3;
        euclid_minus (euclid_plus x z) (euclid_plus y z) = euclid_minus x y
        ==> sqrt
            (sum (0,n)
            (\i.
                 euclid_minus (euclid_plus x z) (euclid_plus y z) i *
                 euclid_minus (euclid_plus x z) (euclid_plus y z) i)) =
            sqrt (sum (0,n) (\i. euclid_minus x y i * euclid_minus x y i)) [second3] by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp, hyp2, hyp3;
        sqrt
        (sum (0,n)
        (\i.
             euclid_minus (euclid_plus x z) (euclid_plus y z) i *
             euclid_minus (euclid_plus x z) (euclid_plus y z) i)) =
        sqrt (sum (0,n) (\i. euclid_minus x y i * euclid_minus x y i)) [sufficient2] by TYPE_THEN `(x + z) - (y + z) = ((x:num->real) - y)` SUBGOAL_TAC, hyp, hyp2, hyp3, first3, second3;
      qed by ASM_SIMP_TAC [SPEC `n:num` dot_euclid], hyp, hyp2, hyp3, sufficient2;
    qed by TYPE_THEN
      `euclid n (euclid_minus (euclid_plus x z) (euclid_plus y z))`
      SUBGOAL_TAC, hyp, hyp2, first2, second2;
  qed by TYPE_THEN `euclid n (euclid_minus x y)` SUBGOAL_TAC, hyp, first, second;
qed by REWRITE_TAC [d_euclid; norm], sufficient;
|miz}))]);;

  (* }}} *)

let metric_translate_LEFT = prove_by_refinement(
  `!n x y z . (euclid n x) /\ (euclid n y) /\ (euclid n z) ==>
   (d_euclid (z + x ) (z + y) = d_euclid x y)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1906:4:metric_translate_LEFT:0", {miz|forall n x y z.
    euclid n x /\ euclid n y /\ euclid n z
    ==> d_euclid (euclid_plus z x) (euclid_plus z y) = d_euclid x y
proof
  forall n x y z.
      euclid n x /\ euclid n y /\ euclid n z
      ==> sqrt
          (dot (euclid_minus (euclid_plus z x) (euclid_plus z y))
          (euclid_minus (euclid_plus z x) (euclid_plus z y))) =
          sqrt (dot (euclid_minus x y) (euclid_minus x y)) [sufficient]
  proof
    let n be num;
    let x y z be num->real;
    assume euclid n x /\ euclid n y /\ euclid n z [hyp];
    euclid n (euclid_minus x y) [first] by ASM_SIMP_TAC [euclid_sub_closure], hyp;
    euclid n (euclid_minus x y)
    ==> sqrt
        (dot (euclid_minus (euclid_plus z x) (euclid_plus z y))
        (euclid_minus (euclid_plus z x) (euclid_plus z y))) =
        sqrt (dot (euclid_minus x y) (euclid_minus x y)) [second]
    proof
      assume euclid n (euclid_minus x y) [hyp2];
      euclid n (euclid_minus (euclid_plus z x) (euclid_plus z y)) [first2] by ASM_SIMP_TAC [euclid_sub_closure; euclid_add_closure], hyp;
      euclid n (euclid_minus (euclid_plus z x) (euclid_plus z y))
      ==> sqrt
          (dot (euclid_minus (euclid_plus z x) (euclid_plus z y))
          (euclid_minus (euclid_plus z x) (euclid_plus z y))) =
          sqrt (dot (euclid_minus x y) (euclid_minus x y)) [second2]
      proof
        assume euclid n (euclid_minus (euclid_plus z x) (euclid_plus z y)) [hyp3];
        euclid_minus (euclid_plus z x) (euclid_plus z y) = euclid_minus x y [first3]
        proof
          now [sufficient4]
            let i be num;
            thus euclid_minus (euclid_plus z x) (euclid_plus z y) i = euclid_minus x y i
            proof
              (z i + x i) - (z i + y i) = x i - y i [sufficient5] by REAL_ARITH_TAC, hyp, hyp2, hyp3;
            qed by REWRITE_TAC [euclid_minus; euclid_plus], sufficient5;
          end;
          forall x'.
              euclid_minus (euclid_plus z x) (euclid_plus z y) x' =
              euclid_minus x y x' [sufficient3] by X_GEN_TAC `i:num`, hyp, hyp2, hyp3, sufficient4;
        qed by IMATCH_MP_TAC EQ_EXT, hyp, hyp2, hyp3, sufficient3;
        euclid_minus (euclid_plus z x) (euclid_plus z y) = euclid_minus x y
        ==> sqrt
            (sum (0,n)
            (\i.
                 euclid_minus (euclid_plus z x) (euclid_plus z y) i *
                 euclid_minus (euclid_plus z x) (euclid_plus z y) i)) =
            sqrt (sum (0,n) (\i. euclid_minus x y i * euclid_minus x y i)) [second3] by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp, hyp2, hyp3;
        sqrt
        (sum (0,n)
        (\i.
             euclid_minus (euclid_plus z x) (euclid_plus z y) i *
             euclid_minus (euclid_plus z x) (euclid_plus z y) i)) =
        sqrt (sum (0,n) (\i. euclid_minus x y i * euclid_minus x y i)) [sufficient2] by TYPE_THEN `(z + x) - (z + y) = ((x:num->real) - y)` SUBGOAL_TAC, hyp, hyp2, hyp3, first3, second3;
      qed by ASM_SIMP_TAC [SPEC `n:num` dot_euclid], hyp, hyp2, hyp3, sufficient2;
    qed by TYPE_THEN
      `euclid n (euclid_minus (euclid_plus z x) (euclid_plus z y))`
      SUBGOAL_TAC, hyp, hyp2, first2, second2;
  qed by TYPE_THEN `euclid n (euclid_minus x y)` SUBGOAL_TAC, hyp, first, second;
qed by REWRITE_TAC [d_euclid; norm], sufficient;
|miz}))]);;

  (* }}} *)

let norm_scale = prove_by_refinement(
  `!t t' x . (euclidean x) ==>
   (d_euclid (t *# x) (t' *# x) =
        ||. (t - t') * norm(x))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1931:4:norm_scale:0", {miz|forall t t' x.
    euclidean x ==> d_euclid (t *# x) (t' *# x) = abs (t - t') * norm x
proof
  forall t t' x n.
      euclid n x ==> d_euclid (t *# x) (t' *# x) = abs (t - t') * norm x [sufficient2]
  proof
    let t t' be real;
    let x be num->real;
    let n be num;
    assume euclid n x [hyp];
    abs (t - t') * sqrt (sum (0,n) (\i. x i * x i)) =
    abs (t - t') * sqrt (sum (0,n) (\i. x i pow 2)) [sufficient6] by REWRITE_TAC [REAL_POW_2];
    sqrt ((t - t') pow 2 * sum (0,n) (\i. x i * x i)) =
    abs (t - t') * sqrt (sum (0,n) (\i. x i pow 2)) [sufficient5] by ASM_SIMP_TAC
      [SQRT_MUL; REAL_SUM_SQUARE_POS; REAL_LE_SQUARE_POW; POW_2_SQRT_ABS], hyp, sufficient6;
    sqrt (sum (0,n) (\i. x i * x i * (t - t') pow 2)) =
    abs (t - t') * sqrt (sum (0,n) (\i. x i pow 2)) [sufficient4] by REWRITE_TAC [REAL_ARITH `a * a * b = b * (a * a)`; SUM_CMUL], sufficient5;
    sqrt (sum (0,n) (\i. x i * x i * (t - t') * (t - t'))) =
    abs (t - t') * sqrt (sum (0,n) (\i. x i * x i)) [sufficient3] by REWRITE_TAC [GSYM REAL_POW_2], sufficient4;
  qed by ASM_SIMP_TAC
    [d_euclid_n;
    norm_n;
    euclid_scale_closure;
    euclid_scale;
    GSYM REAL_SUB_RDISTRIB;
    REAL_MUL_AC], hyp, sufficient3;
  forall t t' x.
      (exists n. euclid n x)
      ==> d_euclid (t *# x) (t' *# x) = abs (t - t') * norm x [sufficient] by LEFT_TAC "n", sufficient2;
qed by REWRITE_TAC [euclidean], sufficient;
|miz}))]);;

  (* }}} *)

let norm_scale_vec = prove_by_refinement(
  `!n t x x' . (euclid n x) /\ (euclid n x') ==>
   (d_euclid (t *# x) (t *# x') = ||. t * d_euclid x x')`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:1950:4:norm_scale_vec:0", {miz|forall n t x x'.
    euclid n x /\ euclid n x'
    ==> d_euclid (t *# x) (t *# x') = abs t * d_euclid x x'
proof
  let n be num;
  let t be real;
  let x x' be num->real;
  assume euclid n x /\ euclid n x' [hyp];
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) * (x i - x' i))) =
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) pow 2)) [sufficient5] by REWRITE_TAC [REAL_POW_2];
  sqrt (t pow 2 * sum (0,n) (\i. (x i - x' i) * (x i - x' i))) =
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) pow 2)) [sufficient4] by ASM_SIMP_TAC
    [SQRT_MUL; REAL_SUM_SQUARE_POS; REAL_LE_SQUARE_POW; POW_2_SQRT_ABS], hyp, sufficient5;
  sqrt (t pow 2 * sum (0,n) (\i. (x i - x' i) pow 2)) =
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) pow 2)) [sufficient3] by GEN_REWRITE_TAC
    ((o) ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) ONCE_DEPTH_CONV)
    [REAL_POW_2], hyp, sufficient4;
  sqrt (sum (0,n) (\i. (t * t) * (x i - x' i) * (x i - x' i))) =
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) * (x i - x' i))) [sufficient2] by REWRITE_TAC [GSYM REAL_POW_2; SUM_CMUL], sufficient3;
  sqrt (sum (0,n) (\i. t * t * (x i - x' i) * (x i - x' i))) =
  abs t * sqrt (sum (0,n) (\i. (x i - x' i) * (x i - x' i))) [sufficient] by REWRITE_TAC [REAL_ARITH `t*t*b = (t*t)*b`], sufficient2;
qed by ASM_SIMP_TAC
  [d_euclid_n;
  norm_n;
  euclid_scale_closure;
  euclid_scale;
  GSYM REAL_SUB_LDISTRIB;
  REAL_MUL_AC], hyp, sufficient;
|miz}))]);;

  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Topological Spaces *)
(* ------------------------------------------------------------------ *)


(* Definitions *)
(* underscore is necessary to avoid Harrison's global "topology" *)
(* carrier of topology is UNIONS U *)

let topology = euclid_def `topology_ (U:(A->bool)->bool) <=>
  (!A B V.  (U EMPTY) /\
      ((U A) /\ (U B) ==> (U (A INTER B))) /\
      ((V SUBSET U) ==> (U (UNIONS V))))`;;

let open_DEF = euclid_def `open_ (U:(A->bool)->bool) A = (U A)`;;

let closed = euclid_def `closed_ (U:(A->bool)->bool) B <=>
    (B SUBSET (UNIONS U)) /\
    (open_ U ((UNIONS U) DIFF B))`;;

let closure = euclid_def `closure (U:(A->bool)->bool) A =
    INTERS { B | (closed_ U B) /\ (A SUBSET B) }`;;

let induced_top  = euclid_def `induced_top U (A:A->bool) =
  IMAGE ( \B. (B INTER A)) U`;;

let open_ball = euclid_def
  `open_ball(X,d) (x:A) r = { y | (X x) /\ (X y) /\ (d x y <. r) }`;;

let closed_ball =euclid_def
  `closed_ball (X,d) (x:A) r = { y | (X x) /\ (X y) /\ (d x y <=. r) }`;;

let open_balls = euclid_def
  `open_balls (X,d) = { B | ?(x:A) r. B = open_ball (X,d) x r}`;;

let top_of_metric = euclid_def
  `top_of_metric ((X:A->bool),d) =
      { A | ?F. (F SUBSET (open_balls (X,d)))/\
     (A = UNIONS F) }`;;

(* basic properties *)

let open_EMPTY = prove_by_refinement(
  `!(U:(A->bool)->bool). (topology_ U ==> open_ U EMPTY)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2010:4:open_EMPTY:0", {miz|!(U:(A->bool)->bool). (topology_ U ==> open_ U {})
proof
  forall (U :(A->bool)->bool).
      (forall A B V.
           (U :(A->bool)->bool) {} /\
           ((U :(A->bool)->bool) A /\ (U :(A->bool)->bool) B
            ==> (U :(A->bool)->bool) (A INTER B)) /\
           (V SUBSET (U :(A->bool)->bool)
            ==> (U :(A->bool)->bool) (UNIONS V)))
      ==> (U :(A->bool)->bool) {} [sufficient] by MESON_TAC [];
qed by REWRITE_TAC [topology; open_DEF], sufficient;
|miz}))]);;
  (* }}} *)

let open_closed = prove_by_refinement(
  `!U A. (topology_ (U:(A->bool)->bool)) /\ (open_ U A) ==>
     (closed_ U ((UNIONS U) DIFF A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2019:4:open_closed:0", {miz|!(U:(A->bool)->bool) A. (topology_ U /\ open_ U A ==> closed_ U (UNIONS U DIFF A))
proof
  forall (U :(A->bool)->bool) A.
      topology_ (U :(A->bool)->bool) /\ (U :(A->bool)->bool) A
      ==> UNIONS (U :(A->bool)->bool) DIFF A SUBSET
          UNIONS (U :(A->bool)->bool) /\
          (U :(A->bool)->bool)
          (UNIONS (U :(A->bool)->bool) DIFF
           (UNIONS (U :(A->bool)->bool) DIFF A)) [sufficient]
  proof
    let U be (A->bool)->bool;
    let A be A->bool;
    assume topology_ U /\ U A [hyp];
    A SUBSET UNIONS U [fact] by ASM_MESON_TAC [sub_union], hyp;
    UNIONS U DIFF A SUBSET UNIONS U [sufficient2] by REWRITE_TAC [SUBSET_DIFF];
  qed by ASM_SIMP_TAC [DIFF_DIFF2], hyp, fact, sufficient2;
qed by REWRITE_TAC [closed; open_DEF], sufficient;
|miz}))]);;
(* }}} *)

let closed_UNIV = prove_by_refinement(
  `!(U:(A->bool)->bool). (topology_ U ==> closed_ U (UNIONS U))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2033:4:closed_UNIV:0", {miz|!(U:(A->bool)->bool).
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
    ==> (euclid'closed_:((A->bool)->bool)->(A->bool)->bool)
        (U:(A->bool)->bool)
        ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)) [1]
proof
  let U be (A->bool)->bool;
  assume (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) [2];
  !(a:A->bool).
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
      (a:A->bool)
      ==> (a:A->bool) SUBSET (a:A->bool) /\
          (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [3]
  proof
    let a be A->bool;
    assume (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
           (a:A->bool) [4];
    (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
         (U:(A->bool)->bool) {} /\
         ((U:(A->bool)->bool) (A:A->bool) /\
          (U:(A->bool)->bool) (B:A->bool)
          ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
         ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
          ==> (U:(A->bool)->bool)
              ((UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool))))
    ==> (a:A->bool) SUBSET (a:A->bool) /\
        (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [5]
    proof
      assume !(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
               (U:(A->bool)->bool) {} /\
               ((U:(A->bool)->bool) (A:A->bool) /\
                (U:(A->bool)->bool) (B:A->bool)
                ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
               ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                ==> (U:(A->bool)->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (V:(A->bool)->bool))) [6];
      (a:A->bool) SUBSET (a:A->bool) [7]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (MESON_TAC [SUBSET]),4,6;
      (!(A:A->bool) (B:A->bool).
           (U:(A->bool)->bool) {} /\
           (!(V:(A->bool)->bool).
                ((U:(A->bool)->bool) (A:A->bool) /\
                 (U:(A->bool)->bool) (B:A->bool)
                 ==> (U:(A->bool)->bool)
                     ((A:A->bool) INTER (B:A->bool))) /\
                ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                 ==> (U:(A->bool)->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (V:(A->bool)->bool)))))
      ==> (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [8]
      proof
        assume !(A:A->bool) (B:A->bool).
                   (U:(A->bool)->bool) {} /\
                   (!(V:(A->bool)->bool).
                        ((U:(A->bool)->bool) (A:A->bool) /\
                         (U:(A->bool)->bool) (B:A->bool)
                         ==> (U:(A->bool)->bool)
                             ((A:A->bool) INTER (B:A->bool))) /\
                        ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                         ==> (U:(A->bool)->bool)
                             ((UNIONS:((A->bool)->bool)->A->bool)
                             (V:(A->bool)->bool)))) [9];
        (!(A:A->bool).
             (U:(A->bool)->bool) {} /\
             (!(B:A->bool) (V:(A->bool)->bool).
                  ((U:(A->bool)->bool) (A:A->bool) /\
                   (U:(A->bool)->bool) (B:A->bool)
                   ==> (U:(A->bool)->bool)
                       ((A:A->bool) INTER (B:A->bool))) /\
                  ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                   ==> (U:(A->bool)->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (V:(A->bool)->bool)))))
        ==> (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [10]
        proof
          assume !(A:A->bool).
                     (U:(A->bool)->bool) {} /\
                     (!(B:A->bool) (V:(A->bool)->bool).
                          ((U:(A->bool)->bool) (A:A->bool) /\
                           (U:(A->bool)->bool) (B:A->bool)
                           ==> (U:(A->bool)->bool)
                               ((A:A->bool) INTER (B:A->bool))) /\
                          ((V:(A->bool)->bool) SUBSET
                           (U:(A->bool)->bool)
                           ==> (U:(A->bool)->bool)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (V:(A->bool)->bool)))) [11];
          (U:(A->bool)->bool) {} /\
          (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
               ((U:(A->bool)->bool) (A:A->bool) /\
                (U:(A->bool)->bool) (B:A->bool)
                ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
               ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                ==> (U:(A->bool)->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (V:(A->bool)->bool))))
          ==> (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [12]
          proof
            assume (U:(A->bool)->bool) {} /\
                   (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
                        ((U:(A->bool)->bool) (A:A->bool) /\
                         (U:(A->bool)->bool) (B:A->bool)
                         ==> (U:(A->bool)->bool)
                             ((A:A->bool) INTER (B:A->bool))) /\
                        ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                         ==> (U:(A->bool)->bool)
                             ((UNIONS:((A->bool)->bool)->A->bool)
                             (V:(A->bool)->bool)))) [13];
            (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
                 ((U:(A->bool)->bool) (A:A->bool) /\
                  (U:(A->bool)->bool) (B:A->bool)
                  ==> (U:(A->bool)->bool)
                      ((A:A->bool) INTER (B:A->bool))) /\
                 ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                  ==> (U:(A->bool)->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      (V:(A->bool)->bool))))
            ==> (U:(A->bool)->bool) {}
            ==> (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [14]
            proof
              assume !(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
                         ((U:(A->bool)->bool) (A:A->bool) /\
                          (U:(A->bool)->bool) (B:A->bool)
                          ==> (U:(A->bool)->bool)
                              ((A:A->bool) INTER (B:A->bool))) /\
                         ((V:(A->bool)->bool) SUBSET
                          (U:(A->bool)->bool)
                          ==> (U:(A->bool)->bool)
                              ((UNIONS:((A->bool)->bool)->A->bool)
                              (V:(A->bool)->bool))) [15];
              assume (U:(A->bool)->bool) {} [16];
              (U:(A->bool)->bool) {}
              ==> (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [17]
                by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (MESON_TAC [DIFF_EQ_EMPTY]),4,15;
              (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [18]
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-2"; "Z-0"] 1 (UND 2),4,16,15,17;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; ""; ""] 1 (!EVERY_STEP_TAC),4,16,15,18;
            (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [19]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (AND 0),4,13,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,13,19;
          (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [20]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 0 (CONV_RULE (quant_right_CONV "A"))),4,11,12;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,11,20;
        (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [21]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 0 (CONV_RULE (quant_right_CONV "B"))),4,9,10;
      qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,9,21;
      (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [22]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE 0 (CONV_RULE (quant_right_CONV "V"))),4,6,8;
      (a:A->bool) SUBSET (a:A->bool) /\
      (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [23]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (CONJ_TAC),4,6,7,22;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,6,23;
    (a:A->bool) SUBSET (a:A->bool) /\
    (U:(A->bool)->bool) ((a:A->bool) DIFF (a:A->bool)) [24]
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 0 (REWRITE_RULE [topology])),2,4,5;
  qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,4,24;
  (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) SUBSET
  (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) /\
  (U:(A->bool)->bool)
  ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) DIFF
   (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)) [25]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (TYPE_THEN (parse_term "a = UNIONS U") ABBREV_TAC),2,3;
  (euclid'closed_:((A->bool)->bool)->(A->bool)->bool)
  (U:(A->bool)->bool)
  ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)) [26]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [closed; open_DEF]),2,25;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,26;
|miz}))]);;

  (* }}} *)

let top_univ = prove_by_refinement(
  `!(U:(A->bool)->bool). (topology_ U) ==> (U (UNIONS U))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2055:4:top_univ:0", {miz|!(U:(A->bool)->bool). (topology_ U ==> U (UNIONS U))
proof
  forall (U :(A->bool)->bool).
      (forall A B V.
           (U :(A->bool)->bool) {} /\
           ((U :(A->bool)->bool) A /\ (U :(A->bool)->bool) B
            ==> (U :(A->bool)->bool) (A INTER B)) /\
           (V SUBSET (U :(A->bool)->bool)
            ==> (U :(A->bool)->bool) (UNIONS V)))
      ==> (U :(A->bool)->bool) (UNIONS (U :(A->bool)->bool)) [sufficient]
  proof
    let U be (A->bool)->bool;
    assume forall A B V.
        U {} /\
        (U A /\ U B ==> U (A INTER B)) /\
        (V SUBSET U ==> U (UNIONS V)) [hyp];
  qed by ASM_MESON_TAC [SUBSET_REFL], hyp;
qed by REWRITE_TAC [topology], sufficient;
|miz}))]);;
  (* }}} *)

let empty_closed = prove_by_refinement(
  `!(U:(A->bool)->bool).
     (topology_ U) ==> closed_ U EMPTY`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2065:4:empty_closed:0", {miz|!(U:(A->bool)->bool). (topology_ U ==> closed_ U {})
proof
  let U be (A->bool)->bool;
  assume topology_ U [hyp];
  U (UNIONS U) [sufficient] by ASM_MESON_TAC [top_univ], hyp;
qed by REWRITE_TAC [closed; EMPTY_SUBSET; DIFF_EMPTY; open_DEF], sufficient;
|miz}))]);;
  (* }}} *)

let closed_open = prove_by_refinement(
  `!(U:(A->bool)->bool) A.  (closed_ U A) ==>
    (open_ U ((UNIONS U) DIFF A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2076:4:closed_open:0", {miz|!(U:(A->bool)->bool) A. (closed_ U A ==> open_ U (UNIONS U DIFF A)) by MESON_TAC [closed];
|miz}))]);;
(* }}} *)

let closed_inter = prove_by_refinement (
  `!U V. (topology_ (U:(A->bool)->bool)) /\ (!a. (V a) ==> (closed_ U a))
    /\ ~(V = EMPTY)
     ==> (closed_ U (INTERS V))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[closed];
  DISCH_ALL_TAC;
  CONJ_TAC;
  MATCH_MP_TAC  INTERS_SUBSET2;
  USE 2 (REWRITE_RULE[ EMPTY_EXISTS]);
  USE 2 (REWRITE_RULE[IN]);
  CHO 2;
  EXISTS_TAC `u:A->bool`;
  ASM_MESON_TAC[ ];
  ABBREV_TAC `VCOMP = IMAGE ((DIFF) (UNIONS (U:(A->bool)->bool))) V`;
  UNDISCH_FIND_THEN `VCOMP` (fun t -> ASSUME_TAC (GSYM t));
  SUBGOAL_THEN `(VCOMP:(A->bool)->bool) SUBSET U` ASSUME_TAC;
  ASM_REWRITE_TAC[SUBSET;IN_ELIM_THM;IMAGE];
  REWRITE_TAC[IN];
  GEN_TAC;
  ASM_MESON_TAC[open_DEF];
  SUBGOAL_THEN `open_ U (UNIONS (VCOMP:(A->bool)->bool))` ASSUME_TAC;
  ASM_MESON_TAC[topology;open_DEF];
  SUBGOAL_THEN ` (UNIONS U DIFF INTERS V)= (UNIONS (VCOMP:(A->bool)->bool))` (fun t-> (REWRITE_TAC[t]));
  ASM_REWRITE_TAC[UNIONS_INTERS];
  UNDISCH_FIND_TAC `(open_)`;
  REWRITE_TAC[];
  ]);;
(* }}} *)

let open_nbd = prove_by_refinement(
  `!U (A:A->bool). (topology_ U) ==>
    ((U A) = (!x. ?B. (A x ) ==> ((B SUBSET A) /\ (B x) /\ (U B))))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  EQ_TAC;
  DISCH_ALL_TAC;
  GEN_TAC;
  EXISTS_TAC `A:A->bool`;
  ASM_MESON_TAC[SUBSET];
  CONV_TAC (quant_left_CONV "B");
  DISCH_THEN CHOOSE_TAC;
  USE 1 (CONV_RULE NAME_CONFLICT_CONV);
  TYPE_THEN `UNIONS (IMAGE B A)  = A` SUBGOAL_TAC;
  MATCH_MP_TAC  SUBSET_ANTISYM;
  CONJ_TAC;
  MATCH_MP_TAC  UNIONS_SUBSET;
  REWRITE_TAC[IN_IMAGE];
  ASM_MESON_TAC[IN];
  REWRITE_TAC[SUBSET;IN_UNIONS;IN_IMAGE];
  DISCH_ALL_TAC;
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x'");
  EXISTS_TAC `x:A`;
  TYPE_THEN `B x` EXISTS_TAC ;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[IN];
  (* on 1*)
  TYPE_THEN `(IMAGE B A) SUBSET U` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;];
  REWRITE_TAC[IN];
  NAME_CONFLICT_TAC;
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[];
  TYPE_THEN `W = IMAGE B A` ABBREV_TAC;
  KILL 2;
  ASM_MESON_TAC[topology];
  ]);;
  (* }}} *)

let open_inters = prove_by_refinement(
  `!U (V:(A->bool)->bool). (topology_ U) /\ (V SUBSET U) /\
    (FINITE V) /\ ~(V = EMPTY)  ==>
                        (U (INTERS V))`,
  (* {{{ proof *)
  [
  REP_GEN_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `(?n. V HAS_SIZE n)` SUBGOAL_TAC;
  REWRITE_TAC[HAS_SIZE];
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  UND 0;
  UND 1;
  UND 2;
  UND 3;
  UND 4;
  CONV_TAC (quant_left_CONV "n");
  TYPE_THEN `V` SPEC2_TAC ;
  TYPE_THEN `U` SPEC2_TAC ;
  CONV_TAC (quant_left_CONV "n");
  CONV_TAC (quant_left_CONV "n");
  INDUCT_TAC;
  DISCH_ALL_TAC;
  ASM_MESON_TAC[HAS_SIZE_0];
  DISCH_ALL_TAC;
  TYPE_THEN `U` (USE 0 o SPEC);
  USE 5 (REWRITE_RULE[HAS_SIZE_SUC;EMPTY_EXISTS]);
  AND 5;
  CHO 6;
  TYPE_THEN `u` (USE 5 o SPEC);
  REWR 5;
  TYPE_THEN `V DELETE u` (USE  0 o SPEC);
  REWR 0;
  TYPE_THEN `V={u}` ASM_CASES_TAC;
  ASM_REWRITE_TAC[inters_singleton];
  UND 6;
  UND 2;
  REWRITE_TAC [SUBSET;IN];
  MESON_TAC[];
  ALL_TAC; (* oi1 *)
  USE 0 (REWRITE_RULE[delete_empty]);
  REWR 0;
  USE 0 (REWRITE_RULE[FINITE_DELETE]);
  REWR 0;
  TYPE_THEN `V DELETE u SUBSET U ` SUBGOAL_TAC;
  ASM_MESON_TAC[DELETE_SUBSET;SUBSET_TRANS];
  DISCH_ALL_TAC;
  REWR 0;
  ALL_TAC; (* oi2 *)
  COPY 6;
  USE 9 (REWRITE_RULE[IN]);
  USE 9 (MATCH_MP delete_inters);
  ASM_REWRITE_TAC[];
  USE 1 (REWRITE_RULE[topology]);
  TYPEL_THEN [`(INTERS (V DELETE u))`;`u`;`U`] (USE 1 o ISPECL);
  AND 1;
  AND 1;
  UND 11;
  DISCH_THEN MATCH_MP_TAC ;
  ASM_REWRITE_TAC[];
  UND 6;
  UND 2;
  REWRITE_TAC [SUBSET;IN];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

let top_unions = prove_by_refinement(
  `!(U:(A->bool)->bool) V. topology_ U /\ (V SUBSET U) ==> U (UNIONS V)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2228:4:top_unions:0", {miz|!(U:(A->bool)->bool) V. (topology_ U /\ V SUBSET U ==> U (UNIONS V)) by MESON_TAC [topology];
|miz}))]);;
  (* }}} *)

let top_inter = prove_by_refinement(
  `!(U:(A->bool)-> bool) A B. topology_ U /\ (U A) /\ (U B) ==> (U (A INTER B))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2236:4:top_inter:0", {miz|!(U:(A->bool)->bool) A B. (topology_ U /\ U A /\ U B ==> U (A INTER B)) by MESON_TAC [topology];
|miz}))]);;
  (* }}} *)


(* open and closed balls in  metric spaces *)

let open_ball_nonempty = prove_by_refinement(
 `!(X:A->bool) d a r. (metric_space (X,d)) /\ (&.0 <. r) /\ (X a) ==>
    (a IN (open_ball(X,d) a r))`,
 (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2247:4:open_ball_nonempty:0", {miz|!(X:A->bool) (d:A->A->real) (a:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
    (X:A->bool) (a:A)
    ==> (a:A) IN
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (a:A)
        (r:real) [1]
proof
  !(X:A->bool) (d:A->A->real) (a:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (r:real)
      ==> (X:A->bool) (a:A)
      ==> (X:A->bool) (a:A) /\
          (X:A->bool) (a:A) /\
          (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A))
          (r:real) [2]
  proof
    let X be A->bool;
    let d be A->A->real;
    let a be A;
    let r be real;
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (r:real) [4];
    assume (X:A->bool) (a:A) [5];
    ((X:A->bool) (a:A) /\ (X:A->bool) (a:A) /\ (X:A->bool) (a:A)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((d:A->A->real) (a:A) (a:A)) /\
         ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (a:A)) =
         (a:A) =
         (a:A) /\
         (d:A->A->real) (a:A) (a:A) = (d:A->A->real) (a:A) (a:A) /\
         (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
         ((real_add:real->real->real) ((d:A->A->real) (a:A) (a:A))
         ((d:A->A->real) (a:A) (a:A))))
    ==> (X:A->bool) (a:A) /\
        (X:A->bool) (a:A) /\
        (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A))
        (r:real) [6]
    proof
      assume (X:A->bool) (a:A) /\ (X:A->bool) (a:A) /\ (X:A->bool) (a:A)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (a:A) (a:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (a:A)) =
               (a:A) =
               (a:A) /\
               (d:A->A->real) (a:A) (a:A) = (d:A->A->real) (a:A) (a:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (a:A) (a:A))
               ((d:A->A->real) (a:A) (a:A))) [7];
      (X:A->bool) (a:A) /\
      (X:A->bool) (a:A) /\
      (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [8]
        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC []),5,4,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),5,4,7,8;
    (X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [9]
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "( /\\ )")
  ((o) ASSUME_TAC
     (SPECL [parse_term "a:A"; parse_term "a:A"; parse_term "a:A"]))),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,3,9;
  !(X:A->bool) (d:A->A->real) (a:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A)))) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) /\
      (X:A->bool) (a:A)
      ==> (X:A->bool) (a:A) /\
          (X:A->bool) (a:A) /\
          (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A))
          (r:real) [10] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [metric_space; IN_ELIM_THM; open_ball]),10;
|miz}))]);;
 (* }}} *)

let open_ball_subset = prove_by_refinement(
 `!(X:A->bool) d a r. (open_ball (X,d) a r SUBSET X)`,
(* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2259:4:open_ball_subset:0", {miz|!(X:A->bool) d a r. (open_ball (X,d) a r SUBSET X)
proof
  forall (X :A->bool) d a r x.
      (X :A->bool) a /\ (X :A->bool) x /\ d a x < r ==> x IN (X :A->bool) [sufficient] by MESON_TAC [IN];
qed by REWRITE_TAC [SUBSET; open_ball; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)

let open_ball_subspace = prove_by_refinement(
  `!(X:A->bool) Y d a r. (Y SUBSET X) ==>
    (open_ball(Y,d) a r SUBSET open_ball(X,d) a r)`,
(* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2268:4:open_ball_subspace:0", {miz|!(X:A->bool) Y d a r. (Y SUBSET X ==> open_ball (Y,d) a r SUBSET open_ball (X,d) a r)
proof
  forall X Y d a r.
      (forall (x :A). (x :A) IN Y ==> (x :A) IN X)
      ==> (forall (x :A).
               Y a /\ Y (x :A) /\ d a (x :A) < r
               ==> X a /\ X (x :A) /\ d a (x :A) < r) [sufficient] by MESON_TAC [IN];
qed by REWRITE_TAC [SUBSET; open_ball; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)

let open_ball_empty = prove_by_refinement(
  `!(X:A->bool) d a r. ~(a IN X) ==> (EMPTY = open_ball (X,d) a r)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2278:4:open_ball_empty:0", {miz|!(X:A->bool) d a r. (~(a IN X) ==> {} = open_ball (X,d) a r)
proof
  let X be A->bool;
  let d be A->A->real;
  let a be A;
  let r be real;
  assume ~(a IN X) [hyp];
  forall x. ~(X a /\ X x /\ d a x < r) [sufficient3] by ASM_MESON_TAC [IN], hyp;
  forall x. {} x <=> {y | X a /\ X y /\ d a y < r} x [sufficient2] by REWRITE_TAC [IN_ELIM_THM; EMPTY], sufficient3;
  {} = {y | X a /\ X y /\ d a y < r} [sufficient] by MATCH_MP_TAC EQ_EXT, sufficient2;
qed by REWRITE_TAC [open_ball], sufficient;
|miz}))]);;
  (* }}} *)

(*** Old proof modified by JRH to avoid GSPEC

let open_ball_intersect = prove_by_refinement(
  `!(X:A->bool) Y d a r. (Y SUBSET X) /\ (a IN Y) ==>
   (open_ball(Y,d) a r = (open_ball(X,d) a r INTER Y))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[SUBSET;IN;INTER;open_ball];
  REWRITE_TAC[GSPEC_THM];
  REWRITE_TAC[IN_ELIM_THM];
  REWRITE_TAC[GSPEC];
  DISCH_ALL_TAC;
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  BETA_TAC;
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

***)

let open_ball_intersect = prove_by_refinement(
  `!(X:A->bool) Y d a r. (Y SUBSET X) /\ (a IN Y) ==>
   (open_ball(Y,d) a r = (open_ball(X,d) a r INTER Y))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2311:4:open_ball_intersect:0", {miz|!(X:A->bool) Y d a r. (Y SUBSET X /\ a IN Y
==> open_ball (Y,d) a r = open_ball (X,d) a r INTER Y)
proof
  forall X (Y :A->bool) d a r.
      (forall x. (Y :A->bool) x ==> X x) /\ (Y :A->bool) a
      ==> (forall x.
               (Y :A->bool) a /\ (Y :A->bool) x /\ d a x < r <=>
               (X a /\ X x /\ d a x < r) /\ (Y :A->bool) x) [sufficient2] by MESON_TAC [];
  forall X (Y :A->bool) d a r.
      (forall x. (Y :A->bool) x ==> X x) /\ (Y :A->bool) a
      ==> {y | (Y :A->bool) a /\ (Y :A->bool) y /\ d a y < r} =
          {x | {y | X a /\ X y /\ d a y < r} x /\ (Y :A->bool) x} [sufficient] by REWRITE_TAC [EXTENSION; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [SUBSET; IN; INTER; open_ball], sufficient;
|miz}))]);;
  (* }}} *)

let open_ball_center = prove_by_refinement(
 `!(X:A->bool) d a b r. (metric_space (X,d)) /\
      (a IN (open_ball (X,d) b r)) ==>
     (?r'. (&.0 <. r') /\
         ((open_ball(X,d) a r') SUBSET (open_ball(X,d) b r)))`,
(* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2322:4:open_ball_center:0", {miz|!(X:A->bool) d a b r. (metric_space (X,d) /\ a IN open_ball (X,d) b r
==> (exists r'.
         &0 < r' /\ open_ball (X,d) a r' SUBSET open_ball (X,d) b r))
proof
  forall (X :A->bool) d a b r.
      (forall x y z.
           (X :A->bool) x /\ (X :A->bool) y /\ (X :A->bool) z
           ==> &0 <= d x y /\
               (&0 = d x y <=> x = y) /\
               d x y = d y x /\
               d x z <= d x y + d y z) /\
      a IN {y | (X :A->bool) b /\ (X :A->bool) y /\ d b y < r}
      ==> (exists r'.
               &0 < r' /\
               {y | (X :A->bool) a /\ (X :A->bool) y /\ d a y < r'} SUBSET
               {y | (X :A->bool) b /\ (X :A->bool) y /\ d b y < r}) [sufficient]
  proof
    let X be A->bool;
    let d be A->A->real;
    let a b be A;
    let r be real;
    assume (forall x y z.
         X x /\ X y /\ X z
         ==> &0 <= d x y /\
             (&0 = d x y <=> x = y) /\
             d x y = d y x /\
             d x z <= d x y + d y z) /\
    a IN {y | X b /\ X y /\ d b y < r} [hyp];
    take r - d a b;
    X b /\ X a /\ d b a < r
    ==> &0 < r - d a b /\
        (forall x.
             X a /\ X x /\ d a x < r - d a b ==> X b /\ X x /\ d b x < r) [sufficient4]
    proof
      assume X b /\ X a /\ d b a < r [hyp2];
      thus &0 < r - d a b
      proof
        d a b < r [sufficient11] by ASM_MESON_TAC [], hyp, hyp2;
      qed by REWRITE_TAC [REAL_ARITH `(&.0 < r -. s)= (s <. r)`], sufficient11;
      thus forall x. X a /\ X x /\ d a x < r - d a b ==> X b /\ X x /\ d b x < r
      proof
        let x be A;
        X x /\ d a b + d a x < r ==> X x /\ d b x < r [sufficient6]
        proof
          assume X x /\ d a b + d a x < r [hyp3];
          &0 <= d b a /\
          (&0 = d b a <=> b = a) /\
          d b a = d a b /\
          d b x <= d b a + d a x
          ==> d b x < r [sufficient10] by ASM_MESON_TAC [REAL_LET_TRANS; REAL_LTE_TRANS], hyp2, hyp3;
          (X b /\ X a /\ X x
           ==> &0 <= d b a /\
               (&0 = d b a <=> b = a) /\
               d b a = d a b /\
               d b x <= d b a + d a x)
          ==> d b x < r [sufficient9] by ASM_REWRITE_TAC [], hyp2, hyp3, sufficient10;
          (forall x y z.
               X x /\ X y /\ X z
               ==> &0 <= d x y /\
                   (&0 = d x y <=> x = y) /\
                   d x y = d y x /\
                   d x z <= d x y + d y z)
          ==> d b x < r [sufficient8] by DISCH_THEN
            (fun t ->
               MP_TAC (SPECL [`b:A`; `a:A`; `x:A`] t)), hyp2, hyp3, sufficient9;
          d b x < r [sufficient7] by MATCH_MP_TAC, sufficient8, hyp;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient7;
        X x /\ d a x < r - d a b ==> X x /\ d b x < r [sufficient5] by REWRITE_TAC [REAL_ARITH `(u <. v-.w) <=> (w +. u <. v)`], sufficient6;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, sufficient5;
    end;
    a IN {y | X b /\ X y /\ d b y < r}
    ==> &0 < r - d a b /\
        (forall x.
             X a /\ X x /\ d a x < r - d a b ==> X b /\ X x /\ d b x < r) [sufficient3] by REWRITE_TAC [IN_ELIM_THM], sufficient4;
    &0 < r - d a b /\
    (forall x. X a /\ X x /\ d a x < r - d a b ==> X b /\ X x /\ d b x < r) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [metric_space; open_ball], sufficient;
|miz}))]);;
(* }}} *)

let open_ball_nonempty_center = prove_by_refinement(
 `!(X:A->bool) d a r. (metric_space(X,d)) ==>
    ((a IN (open_ball(X,d) a r)) =
    ~(open_ball(X,d) a r = EMPTY))`,
(* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2351:4:open_ball_nonempty_center:0", {miz|!(X:A->bool) (d:A->A->real) (a:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real))
    ==> ((a:A) IN
         (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
         ((X:A->bool),(d:A->A->real))
         (a:A)
         (r:real)) =
        ~((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (a:A)
          (r:real) =
          {}) [1]
proof
  !(X:A->bool) (d:A->A->real) (a:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> ((a:A) IN
           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
           ((X:A->bool),(d:A->A->real))
           (a:A)
           (r:real)) =
          ~((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (a:A)
            (r:real) =
            {}) [2]
  proof
    let X be A->bool;
    let d be A->A->real;
    let a be A;
    let r be real;
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [3];
    (X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real)
    ==> (?(x:A).
    (X:A->bool) (a:A) /\
    (X:A->bool) (x:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A)) (r:real)) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (MESON_TAC []),3;
    !(x:A).
    (X:A->bool) (a:A) /\
    (X:A->bool) (x:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A)) (r:real)
    ==> (X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [5]
    proof
      let x be A;
      assume (X:A->bool) (a:A) /\
             (X:A->bool) (x:A) /\
             (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A))
             (r:real) [6];
      ((X:A->bool) (a:A) /\ (X:A->bool) (a:A) /\ (X:A->bool) (a:A)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((d:A->A->real) (a:A) (a:A)) /\
           ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (a:A)) =
           (a:A) =
           (a:A) /\
           (d:A->A->real) (a:A) (a:A) = (d:A->A->real) (a:A) (a:A) /\
           (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
           ((real_add:real->real->real) ((d:A->A->real) (a:A) (a:A))
           ((d:A->A->real) (a:A) (a:A))))
      ==> ((X:A->bool) (a:A) /\ (X:A->bool) (x:A) /\ (X:A->bool) (a:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (a:A) (x:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (x:A)) =
               (a:A) =
               (x:A) /\
               (d:A->A->real) (a:A) (x:A) = (d:A->A->real) (x:A) (a:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (a:A) (x:A))
               ((d:A->A->real) (x:A) (a:A))))
      ==> (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A))
          (r:real) [7]
        by MIZ3_HOL_CONTEXT ["Z-1"] (ASM_MESON_TAC [REAL_LET_TRANS; REAL_LTE_TRANS]),6;
      ((X:A->bool) (a:A) /\ (X:A->bool) (x:A) /\ (X:A->bool) (a:A)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((d:A->A->real) (a:A) (x:A)) /\
           ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (x:A)) =
           (a:A) =
           (x:A) /\
           (d:A->A->real) (a:A) (x:A) = (d:A->A->real) (x:A) (a:A) /\
           (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
           ((real_add:real->real->real) ((d:A->A->real) (a:A) (x:A))
           ((d:A->A->real) (x:A) (a:A))))
      ==> (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A))
          (r:real) [8]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (UNDISCH_FIND_THEN (parse_term "(+.)")
  (fun t ->
     MP_TAC (SPECL [parse_term "a:A"; parse_term "a:A"; parse_term "a:A"] t))),3,6,7;
      (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [9]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (FIRST_ASSUM
  (fun t ->
     MP_TAC (SPECL [parse_term "a:A"; parse_term "x:A"; parse_term "a:A"] t))),3,6,8;
      (X:A->bool) (a:A) /\
      (X:A->bool) (a:A) /\
      (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [10]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_REWRITE_TAC []),3,6,9;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (LABEL_ALL_TAC),3,6,10;
    (?(x:A).
    (X:A->bool) (a:A) /\
    (X:A->bool) (x:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A)) (r:real))
    ==> (X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real) [11]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN CHOOSE_TAC),3,5;
    ((X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real)) =
    (?(x:A).
    (X:A->bool) (a:A) /\
    (X:A->bool) (x:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A)) (r:real)) [12]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (EQ_TAC),3,4,11;
    ((X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real)) =
    ~(!(x:A).
    ((x:A) IN
    {(y:A) | (X:A->bool) (a:A) /\
          (X:A->bool) (y:A) /\
          (real_lt:real->real->bool) ((d:A->A->real) (a:A) (y:A))
          (r:real)}) =
    ((x:A) IN {})) [13]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY; NOT_FORALL_THM]),3,12;
    ((X:A->bool) (a:A) /\
    (X:A->bool) (a:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (a:A)) (r:real)) =
    ~({(y:A) | (X:A->bool) (a:A) /\
     (X:A->bool) (y:A) /\
     (real_lt:real->real->bool) ((d:A->A->real) (a:A) (y:A)) (r:real)} =
    {}) [14]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (PURE_REWRITE_TAC [EXTENSION]),3,13;
    ((a:A) IN
    {(y:A) | (X:A->bool) (a:A) /\
    (X:A->bool) (y:A) /\
    (real_lt:real->real->bool) ((d:A->A->real) (a:A) (y:A)) (r:real)}) =
    ~({(y:A) | (X:A->bool) (a:A) /\
     (X:A->bool) (y:A) /\
     (real_lt:real->real->bool) ((d:A->A->real) (a:A) (y:A)) (r:real)} =
    {}) [15] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC
  [REWRITE_CONV [IN_ELIM_THM]
     (parse_term "(a:A) IN { y | X a /\\ X y /\\ (d a y <. r)}")]),3,14;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (PURE_REWRITE_TAC [open_ball]),3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [metric_space]),2;
|miz}))]);;
(* }}} *)

(*** Old proof modified by JRH to remove apparent misnamed quantifier

let open_ball_neg_radius = prove_by_refinement(
  `!(X:A->bool) d a r. metric_space(X,d) /\ (r <. (&.0)) ==>
    (EMPTY = open_ball(X,d) a r)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[open_ball;metric_space];
  DISCH_ALL_TAC;
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[EMPTY;IN_ELIM_THM];
  FIRST_ASSUM  (fun t -> MP_TAC (SPECL [`a:A`;`x:A`;`a:A`] t));
  ASSUME_TAC (REAL_ARITH `!u r. ~((dd <. r) /\ (r <. (&.0)) /\ (&.0 <=. dd))`);
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

***)

let open_ball_neg_radius = prove_by_refinement(
  `!(X:A->bool) d a r. metric_space(X,d) /\ (r <. (&.0)) ==>
    (EMPTY = open_ball(X,d) a r)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2393:4:open_ball_neg_radius:0", {miz|!(X:A->bool) (d:A->A->real) (a:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (real_lt:real->real->bool) (r:real) ((real_of_num:num->real)0)
    ==> {} =
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (a:A)
        (r:real) [1]
proof
  !(X:A->bool) (d:A->A->real) (a:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> (real_lt:real->real->bool) (r:real)
          ((real_of_num:num->real)0)
      ==> {} =
          {(y:A) | (X:A->bool) (a:A) /\
                   (X:A->bool) (y:A) /\
                   (real_lt:real->real->bool)
                   ((d:A->A->real) (a:A) (y:A))
                   (r:real)} [2]
  proof
    let X be A->bool;
    let d be A->A->real;
    let a be A;
    let r be real;
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [3];
    assume (real_lt:real->real->bool) (r:real)
           ((real_of_num:num->real)0) [4];
    !(x:A).
    {} (x:A) =
    {(y:A) | (X:A->bool) (a:A) /\
       (X:A->bool) (y:A) /\
       (real_lt:real->real->bool) ((d:A->A->real) (a:A) (y:A)) (r:real)}
    (x:A) [5]
    proof
      let x be A;
      (!(d:real) (r:real).
           ~((real_lt:real->real->bool) (d:real) (r:real) /\
             (real_lt:real->real->bool) (r:real)
             ((real_of_num:num->real)0) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (d:real)))
      ==> ((X:A->bool) (a:A) /\ (X:A->bool) (x:A) /\ (X:A->bool) (a:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (a:A) (x:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (x:A)) =
               (a:A) =
               (x:A) /\
               (d:A->A->real) (a:A) (x:A) = (d:A->A->real) (x:A) (a:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (a:A) (x:A))
               ((d:A->A->real) (x:A) (a:A))))
      ==> ~((X:A->bool) (a:A) /\
            (X:A->bool) (x:A) /\
            (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A))
            (r:real)) [6]
      proof
        assume !(d:real) (r:real).
                   ~((real_lt:real->real->bool) (d:real) (r:real) /\
                     (real_lt:real->real->bool) (r:real)
                     ((real_of_num:num->real)0) /\
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (d:real)) [7];
        ((X:A->bool) (a:A) /\ (X:A->bool) (x:A) /\ (X:A->bool) (a:A)
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((d:A->A->real) (a:A) (x:A)) /\
             ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (x:A)) =
             (a:A) =
             (x:A) /\
             (d:A->A->real) (a:A) (x:A) = (d:A->A->real) (x:A) (a:A) /\
             (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
             ((real_add:real->real->real) ((d:A->A->real) (a:A) (x:A))
             ((d:A->A->real) (x:A) (a:A))))
        ==> ~((X:A->bool) (a:A) /\
              (X:A->bool) (x:A) /\
              (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A))
              (r:real)) [8]
          by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),4,3,7;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (LABEL_ALL_TAC),4,3,7,8;
      ((X:A->bool) (a:A) /\ (X:A->bool) (x:A) /\ (X:A->bool) (a:A)
       ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
           ((d:A->A->real) (a:A) (x:A)) /\
           ((real_of_num:num->real)0 = (d:A->A->real) (a:A) (x:A)) =
           (a:A) =
           (x:A) /\
           (d:A->A->real) (a:A) (x:A) = (d:A->A->real) (x:A) (a:A) /\
           (real_le:real->real->bool) ((d:A->A->real) (a:A) (a:A))
           ((real_add:real->real->real) ((d:A->A->real) (a:A) (x:A))
           ((d:A->A->real) (x:A) (a:A))))
      ==> ~((X:A->bool) (a:A) /\
            (X:A->bool) (x:A) /\
            (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A))
            (r:real)) [9]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASSUME_TAC
  (REAL_ARITH
     (parse_term "!d r. ~((d <. r) /\\ (r <. (&.0)) /\\ (&.0 <=. d))"))),4,3,6;
      ~((X:A->bool) (a:A) /\
        (X:A->bool) (x:A) /\
        (real_lt:real->real->bool) ((d:A->A->real) (a:A) (x:A))
        (r:real)) [10]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (FIRST_ASSUM
  (fun t ->
     MP_TAC (SPECL [parse_term "a:A"; parse_term "x:A"; parse_term "a:A"] t))),4,3,9;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [EMPTY; IN_ELIM_THM]),4,3,10;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (MATCH_MP_TAC EQ_EXT),4,3,5;
  !(X:A->bool) (d:A->A->real) (a:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A)))) /\
      (real_lt:real->real->bool) (r:real) ((real_of_num:num->real)0)
      ==> {} =
          {(y:A) | (X:A->bool) (a:A) /\
                   (X:A->bool) (y:A) /\
                   (real_lt:real->real->bool)
                   ((d:A->A->real) (a:A) (y:A))
                   (r:real)} [11]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [open_ball; metric_space]),11;
|miz}))]);;
  (* }}} *)


let open_ball_nest = prove_by_refinement(
 `!(X:A->bool) d a r r'. (r <. r') ==>
   ((open_ball (X,d) a r) SUBSET (open_ball(X,d) a r'))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2410:4:open_ball_nest:0", {miz|!(X:A->bool) d a r r'. (r < r' ==> open_ball (X,d) a r SUBSET open_ball (X,d) a r')
proof
  forall (X :A->bool) d a r r'.
      r < r'
      ==> (forall x.
               (X :A->bool) a /\ (X :A->bool) x /\ d a x < r
               ==> (X :A->bool) a /\ (X :A->bool) x /\ d a x < r') [sufficient] by MESON_TAC [REAL_ARITH `(r<. r') /\ (a <. r) ==> (a <. r')`];
qed by REWRITE_TAC [SUBSET; open_ball; IN_ELIM_THM], sufficient;
|miz}))]);;
(* }}} *)

(* intersection of open balls contains an open ball *)
let open_ball_inter = prove_by_refinement(
 `!(X:A->bool) d a b c r r'. (metric_space (X,d)) /\ (X a) /\ (X b) /\
  (c IN (open_ball(X,d) a r INTER (open_ball(X,d) b r'))) ==>
  (?r''. (&.0 <. r'') /\ (open_ball(X,d) c r'') SUBSET
    (open_ball(X,d) a r INTER (open_ball(X,d) b r')))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2421:4:open_ball_inter:0", {miz|!(X:A->bool) (d:A->A->real) (a:A) (b:A) (c:A) (r:real) 
    (r':real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (X:A->bool) (a:A) /\
    (X:A->bool) (b:A) /\
    (c:A) IN
    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (a:A)
    (r:real) INTER
    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (b:A)
    (r':real)
    ==> (?(r'':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r'':real) /\
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (c:A)
             (r'':real) SUBSET
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (a:A)
             (r:real) INTER
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (b:A)
             (r':real)) [1]
proof
  !(c:A) (a:A) (b:A) (r:real) (r':real) (X:A->bool) 
      (d:A->A->real).
      (euclid'metric_space:(A->bool)#(A->A->real)->bool)
      ((X:A->bool),(d:A->A->real))
      ==> (X:A->bool) (a:A)
      ==> (X:A->bool) (b:A)
      ==> (c:A) IN
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (a:A)
          (r:real) INTER
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (b:A)
          (r':real)
      ==> (?(r'':real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r'':real) /\
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (c:A)
               (r'':real) SUBSET
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (a:A)
               (r:real) INTER
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (b:A)
               (r':real)) [2]
  proof
    let c a b be A;
    let r r' be real;
    let X be A->bool;
    let d be A->A->real;
    assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) [3];
    assume (X:A->bool) (a:A) [4];
    assume (X:A->bool) (b:A) [5];
    assume (c:A) IN
           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
           ((X:A->bool),(d:A->A->real))
           (a:A)
           (r:real) INTER
           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
           ((X:A->bool),(d:A->A->real))
           (b:A)
           (r':real) [6];
    (c:A) IN
    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (a:A)
    (r:real)
    ==> (c:A) IN
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (b:A)
        (r':real)
    ==> (?(r'':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r'':real) /\
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (c:A)
             (r'':real) SUBSET
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (a:A)
             (r:real) INTER
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (b:A)
             (r':real)) [7]
    proof
      assume (c:A) IN
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (a:A)
             (r:real) [8];
      assume (c:A) IN
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (b:A)
             (r':real) [9];
      (X:A->bool) (c:A) [10]
        by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"] (ASM_MESON_TAC [SUBSET; open_ball_subset; IN]),5,4,3,9,8;
      (X:A->bool) (c:A)
      ==> (?(r'':real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r'':real) /\
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (c:A)
               (r'':real) SUBSET
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (a:A)
               (r:real) INTER
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (b:A)
               (r':real)) [11]
      proof
        assume (X:A->bool) (c:A) [12];
        !(r'':real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r'':real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (c:A)
            (r'':real) SUBSET
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (b:A)
            (r':real)
            ==> (?(r'':real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (r'':real) /\
                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                     ((X:A->bool),(d:A->A->real))
                     (c:A)
                     (r'':real) SUBSET
                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                     ((X:A->bool),(d:A->A->real))
                     (a:A)
                     (r:real) INTER
                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                     ((X:A->bool),(d:A->A->real))
                     (b:A)
                     (r':real)) [13]
        proof
          let r'' be real;
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (r'':real) /\
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (c:A)
                 (r'':real) SUBSET
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (b:A)
                 (r':real) [14];
          !(r''':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (r''':real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r''':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (a:A)
              (r:real)
              ==> (?(r'':real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (r'':real) /\
                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                       ((X:A->bool),(d:A->A->real))
                       (c:A)
                       (r'':real) SUBSET
                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                       ((X:A->bool),(d:A->A->real))
                       (a:A)
                       (r:real) INTER
                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                       ((X:A->bool),(d:A->A->real))
                       (b:A)
                       (r':real)) [15]
          proof
            let r''' be real;
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r''':real) /\
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (c:A)
                   (r''':real) SUBSET
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (a:A)
                   (r:real) [16];
            (real_lt:real->real->bool) (r'':real) (r''':real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r'':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r'':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r'':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [17]
            proof
              assume (real_lt:real->real->bool) (r'':real) (r''':real) [18];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (r'':real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r'':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (a:A)
              (r:real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r'':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (b:A)
              (r':real) [19]
                by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"] (ASM_MESON_TAC [open_ball_nest; SUBSET_TRANS]),5,4,3,9,8,12,14,16,18;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,16,18,19;
            ~(real_lt:real->real->bool) (r'':real) (r''':real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r''':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [20]
            proof
              assume ~(real_lt:real->real->bool) (r'':real) (r''':real) [21];
              (real_lt:real->real->bool) (r''':real) (r'':real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r''':real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (c:A)
                  (r''':real) SUBSET
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (a:A)
                  (r:real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (c:A)
                  (r''':real) SUBSET
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (b:A)
                  (r':real) [22]
              proof
                assume (real_lt:real->real->bool) (r''':real)
                       (r'':real) [23];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r''':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [24]
                  by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"; "Z-9"] (ASM_MESON_TAC [open_ball_nest; SUBSET_TRANS]),5,4,3,9,8,12,14,16,21,23;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,16,21,23,24;
              (r''':real) = (r'':real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r''':real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (c:A)
                  (r''':real) SUBSET
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (a:A)
                  (r:real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (c:A)
                  (r''':real) SUBSET
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (b:A)
                  (r':real) [25]
              proof
                assume (r''':real) = (r'':real) [26];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r''':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r''':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [27]
                  by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"; "Z-9"] (ASM_MESON_TAC []),5,4,3,9,8,12,14,16,21,26;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,16,21,26,27;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (r''':real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r''':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (a:A)
              (r:real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r''':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (b:A)
              (r':real) [28]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; "Z-8"] 2 (IMP_RES_THEN DISJ_CASES_TAC
  (REAL_ARITH
     (parse_term "(~(r'' <. r''')) ==> ((r''' <. r'') \\/ (r'''=r''))"))),5,4,3,9,8,12,14,16,21,22,25;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,16,21,28;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (if (real_lt:real->real->bool) (r'':real) (r''':real)
             then (r'':real)
             else (r''':real)) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (c:A)
            (if (real_lt:real->real->bool) (r'':real) (r''':real)
             then (r'':real)
             else (r''':real)) SUBSET
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (a:A)
            (r:real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (c:A)
            (if (real_lt:real->real->bool) (r'':real) (r''':real)
             then (r'':real)
             else (r''':real)) SUBSET
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (b:A)
            (r':real) [29]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"] 2 (COND_CASES_TAC),5,4,3,9,8,12,14,16,17,20;
            ?(r'':real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r'':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r'':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r'':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [30]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"] 1 (EXISTS_TAC (parse_term "(if (r'' <. r''') then (r'') else (r'''))")),5,4,3,9,8,12,14,16,29;
            ?(r'':real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (r'':real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (c:A)
                (r'':real) SUBSET
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (a:A)
                (r:real) INTER
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (b:A)
                (r':real) [31]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; "Z-7"] 1 (REWRITE_TAC [SUBSET_INTER]),5,4,3,9,8,12,14,16,30;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,16,31;
          (?(r':real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (r':real) /\
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (c:A)
               (r':real) SUBSET
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (a:A)
               (r:real))
          ==> (?(r'':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r'':real) /\
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (c:A)
                   (r'':real) SUBSET
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (a:A)
                   (r:real) INTER
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (b:A)
                   (r':real)) [32]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"] 1 (DISCH_THEN CHOOSE_TAC),5,4,3,9,8,12,14,15;
          ((euclid'metric_space:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) /\
           (c:A) IN
           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
           ((X:A->bool),(d:A->A->real))
           (a:A)
           (r:real)
           ==> (?(r':real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (r':real) /\
                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                    ((X:A->bool),(d:A->A->real))
                    (c:A)
                    (r':real) SUBSET
                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                    ((X:A->bool),(d:A->A->real))
                    (a:A)
                    (r:real)))
          ==> (?(r'':real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (r'':real) /\
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (c:A)
                   (r'':real) SUBSET
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (a:A)
                   (r:real) INTER
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (b:A)
                   (r':real)) [33]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,12,14,32;
          ?(r'':real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (r'':real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (c:A)
              (r'':real) SUBSET
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (a:A)
              (r:real) INTER
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (b:A)
              (r':real) [34] by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; "Z-6"] 1 (MP_TAC
  (SPECL
     [parse_term "X:A->bool";
     parse_term "d:A->A->real";
     parse_term "c:A";
     parse_term "a:A";
     parse_term "r:real"] open_ball_center)),5,4,3,9,8,12,14,33;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,14,34;
        (?(r'':real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r'':real) /\
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (c:A)
             (r'':real) SUBSET
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (b:A)
             (r':real))
        ==> (?(r'':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (r'':real) /\
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (c:A)
                 (r'':real) SUBSET
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (a:A)
                 (r:real) INTER
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (b:A)
                 (r':real)) [35]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"] 1 (DISCH_THEN CHOOSE_TAC),5,4,3,9,8,12,13;
        ((euclid'metric_space:(A->bool)#(A->A->real)->bool)
         ((X:A->bool),(d:A->A->real)) /\
         (c:A) IN
         (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
         ((X:A->bool),(d:A->A->real))
         (b:A)
         (r':real)
         ==> (?(r'':real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (r'':real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (c:A)
                  (r'':real) SUBSET
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (b:A)
                  (r':real)))
        ==> (?(r'':real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (r'':real) /\
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (c:A)
                 (r'':real) SUBSET
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (a:A)
                 (r:real) INTER
                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                 ((X:A->bool),(d:A->A->real))
                 (b:A)
                 (r':real)) [36]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"] 1 (ASM_REWRITE_TAC []),5,4,3,9,8,12,35;
        ?(r'':real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (r'':real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (c:A)
            (r'':real) SUBSET
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (a:A)
            (r:real) INTER
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (b:A)
            (r':real) [37] by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; "Z-5"] 1 (MP_TAC
  (SPECL
     [parse_term "X:A->bool";
     parse_term "d:A->A->real";
     parse_term "c:A";
     parse_term "b:A";
     parse_term "r':real"] open_ball_center)),5,4,3,9,8,12,36;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,8,12,37;
      ?(r'':real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (r'':real) /\
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (c:A)
          (r'':real) SUBSET
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (a:A)
          (r:real) INTER
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (b:A)
          (r':real) [38]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"] 2 (SUBGOAL_TAC (parse_term "(X:A->bool) (c:A)")),5,4,3,9,8,10,11;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-3"] 1 (!EVERY_STEP_TAC),5,4,3,9,8,38;
    ?(r'':real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        (r'':real) /\
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (c:A)
        (r'':real) SUBSET
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (a:A)
        (r:real) INTER
        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
        ((X:A->bool),(d:A->A->real))
        (b:A)
        (r':real) [39]
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (UNDISCH_FIND_THEN (parse_term "(INTER)")
  (fun t -> then_ (MP_TAC (REWRITE_RULE [IN_INTER] t)) DISCH_ALL_TAC)),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,3,39;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
(* }}} *)

let BALL_DIST = prove_by_refinement(
  `!X d x y (z:A) r. metric_space(X,d) /\ open_ball(X,d) z r x /\
  open_ball(X,d) z r y ==> d x y <. (&.2 * r)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2445:4:BALL_DIST:0", {miz|!(X:A->bool) (d:A->A->real) (x:A) (y:A) (z:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (z:A)
    (r:real)
    (x:A) /\
    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (z:A)
    (r:real)
    (y:A)
    ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [1]
proof
  !(X:A->bool) (z:A) (x:A) (y:A) (d:A->A->real) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> (X:A->bool) (z:A)
      ==> (X:A->bool) (x:A)
      ==> (real_lt:real->real->bool) ((d:A->A->real) (z:A) (x:A))
          (r:real)
      ==> (X:A->bool) (z:A)
      ==> (X:A->bool) (y:A)
      ==> (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
      ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [2]
  proof
    let X be A->bool;
    let z x y be A;
    let d be A->A->real;
    let r be real;
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [3];
    assume (X:A->bool) (z:A) [4];
    assume (X:A->bool) (x:A) [5];
    assume (real_lt:real->real->bool) ((d:A->A->real) (z:A) (x:A))
           (r:real) [6];
    assume (X:A->bool) (z:A) [7];
    assume (X:A->bool) (y:A) [8];
    assume (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A))
           (r:real) [9];
    ((X:A->bool) (x:A) /\ (X:A->bool) (z:A) /\ (X:A->bool) (y:A)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((d:A->A->real) (x:A) (z:A)) /\
         ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
         (x:A) =
         (z:A) /\
         (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
         (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
         ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
         ((d:A->A->real) (z:A) (y:A))))
    ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [10]
    proof
      assume (X:A->bool) (x:A) /\
             (X:A->bool) (z:A) /\
             (X:A->bool) (y:A)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((d:A->A->real) (x:A) (z:A)) /\
                 ((real_of_num:num->real)0 =
                  (d:A->A->real) (x:A) (z:A)) =
                 (x:A) =
                 (z:A) /\
                 (d:A->A->real) (x:A) (z:A) =
                 (d:A->A->real) (z:A) (x:A) /\
                 (real_le:real->real->bool)
                 ((d:A->A->real) (x:A) (y:A))
                 ((real_add:real->real->real)
                  ((d:A->A->real) (x:A) (z:A))
                 ((d:A->A->real) (z:A) (y:A))) [11];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((d:A->A->real) (x:A) (z:A)) /\
      ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
      (x:A) =
      (z:A) /\
      (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
      (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
      ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
      ((d:A->A->real) (z:A) (y:A)))
      ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [12]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (z:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
               (x:A) =
               (z:A) /\
               (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (z:A))
               ((d:A->A->real) (z:A) (y:A))) [13];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((d:A->A->real) (x:A) (z:A))
        ==> ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
            (x:A) =
            (z:A)
        ==> (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A)
        ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
            ((d:A->A->real) (z:A) (y:A)))
        ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (r:real)) [14]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((d:A->A->real) (x:A) (z:A)) [15];
          assume ((real_of_num:num->real)0 =
                  (d:A->A->real) (x:A) (z:A)) =
                 (x:A) =
                 (z:A) [16];
          assume (d:A->A->real) (x:A) (z:A) =
                 (d:A->A->real) (z:A) (x:A) [17];
          assume (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
                 ((real_add:real->real->real)
                 ((d:A->A->real) (x:A) (z:A))
                 ((d:A->A->real) (z:A) (y:A))) [18];
          (real_lt:real->real->bool) ((d:A->A->real) (z:A) (x:A))
          (r:real)
          ==> (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A))
              (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (z:A) (x:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [19]
            by MIZ3_HOL_CONTEXT ["Z-5"; "Z-4"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] (REAL_ARITH_TAC),8,7,5,7,17,16,15;
          (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (z:A) (x:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [20]
            by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 3),8,7,6,5,7,17,16,15,19;
          (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [21]
            by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (ASM_REWRITE_TAC []),8,7,6,5,7,17,16,15,20;
          (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
          ((d:A->A->real) (z:A) (y:A)))
          ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [22]
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 6),9,8,7,6,5,7,17,16,15,21;
          (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [23]
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-9"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 9),9,8,7,6,5,7,18,17,16,15,22;
        qed
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-9"; "Z-8"; "Z-7"; "Z-0"] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,18,17,16,15,23;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((d:A->A->real) (x:A) (z:A)) /\
        ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
        (x:A) =
        (z:A) /\
        (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
        (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
        ((d:A->A->real) (z:A) (y:A)))
        ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (r:real)) [24]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (DISCH_ALL_TAC),9,8,7,6,5,7,14;
        (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [25]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (UND 0),9,8,7,6,5,7,13,24;
      qed
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,13,25;
      (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (r:real)) [26]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWR 0),9,8,7,6,5,7,11,12;
    qed
      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,11,26;
    (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (r:real)) [27]
      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE 0 (SPECL [parse_term "x:A"; parse_term "z:A"; parse_term "y:A"])),9,8,7,6,5,7,3,10;
  qed
    by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,3,27;
  !(X:A->bool) (d:A->A->real) (x:A) (y:A) (z:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A)))) /\
      ((X:A->bool) (z:A) /\
       (X:A->bool) (x:A) /\
       (real_lt:real->real->bool) ((d:A->A->real) (z:A) (x:A)) (r:real)) /\
      (X:A->bool) (z:A) /\
      (X:A->bool) (y:A) /\
      (real_lt:real->real->bool) ((d:A->A->real) (z:A) (y:A)) (r:real)
      ==> (real_lt:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [28] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [metric_space; open_ball; IN_ELIM_THM']),28;
|miz}))]);;
  (* }}} *)

let BALL_DIST_CLOSED = prove_by_refinement(
  `!X d x y (z:A) r. metric_space(X,d) /\ closed_ball(X,d) z r x /\
  closed_ball(X,d) z r y ==> d x y <=. (&.2 * r)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2463:4:BALL_DIST_CLOSED:0", {miz|!(X:A->bool) (d:A->A->real) (x:A) (y:A) (z:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (euclid'closed_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (z:A)
    (r:real)
    (x:A) /\
    (euclid'closed_ball:(A->bool)#(A->A->real)->A->real->A->bool)
    ((X:A->bool),(d:A->A->real))
    (z:A)
    (r:real)
    (y:A)
    ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [1]
proof
  !(X:A->bool) (z:A) (x:A) (y:A) (d:A->A->real) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A))))
      ==> (X:A->bool) (z:A)
      ==> (X:A->bool) (x:A)
      ==> (real_le:real->real->bool) ((d:A->A->real) (z:A) (x:A))
          (r:real)
      ==> (X:A->bool) (z:A)
      ==> (X:A->bool) (y:A)
      ==> (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
      ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [2]
  proof
    let X be A->bool;
    let z x y be A;
    let d be A->A->real;
    let r be real;
    assume !(x:A) (y:A) (z:A).
               (X:A->bool) (x:A) /\
               (X:A->bool) (y:A) /\
               (X:A->bool) (z:A)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((d:A->A->real) (x:A) (y:A)) /\
                   ((real_of_num:num->real)0 =
                    (d:A->A->real) (x:A) (y:A)) =
                   (x:A) =
                   (y:A) /\
                   (d:A->A->real) (x:A) (y:A) =
                   (d:A->A->real) (y:A) (x:A) /\
                   (real_le:real->real->bool)
                   ((d:A->A->real) (x:A) (z:A))
                   ((real_add:real->real->real)
                    ((d:A->A->real) (x:A) (y:A))
                   ((d:A->A->real) (y:A) (z:A))) [3];
    assume (X:A->bool) (z:A) [4];
    assume (X:A->bool) (x:A) [5];
    assume (real_le:real->real->bool) ((d:A->A->real) (z:A) (x:A))
           (r:real) [6];
    assume (X:A->bool) (z:A) [7];
    assume (X:A->bool) (y:A) [8];
    assume (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A))
           (r:real) [9];
    ((X:A->bool) (x:A) /\ (X:A->bool) (z:A) /\ (X:A->bool) (y:A)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
         ((d:A->A->real) (x:A) (z:A)) /\
         ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
         (x:A) =
         (z:A) /\
         (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
         (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
         ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
         ((d:A->A->real) (z:A) (y:A))))
    ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [10]
    proof
      assume (X:A->bool) (x:A) /\
             (X:A->bool) (z:A) /\
             (X:A->bool) (y:A)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((d:A->A->real) (x:A) (z:A)) /\
                 ((real_of_num:num->real)0 =
                  (d:A->A->real) (x:A) (z:A)) =
                 (x:A) =
                 (z:A) /\
                 (d:A->A->real) (x:A) (z:A) =
                 (d:A->A->real) (z:A) (x:A) /\
                 (real_le:real->real->bool)
                 ((d:A->A->real) (x:A) (y:A))
                 ((real_add:real->real->real)
                  ((d:A->A->real) (x:A) (z:A))
                 ((d:A->A->real) (z:A) (y:A))) [11];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((d:A->A->real) (x:A) (z:A)) /\
      ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
      (x:A) =
      (z:A) /\
      (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
      (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
      ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
      ((d:A->A->real) (z:A) (y:A)))
      ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [12]
      proof
        assume (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (z:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
               (x:A) =
               (z:A) /\
               (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (z:A))
               ((d:A->A->real) (z:A) (y:A))) [13];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((d:A->A->real) (x:A) (z:A))
        ==> ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
            (x:A) =
            (z:A)
        ==> (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A)
        ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
            ((d:A->A->real) (z:A) (y:A)))
        ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (r:real)) [14]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((d:A->A->real) (x:A) (z:A)) [15];
          assume ((real_of_num:num->real)0 =
                  (d:A->A->real) (x:A) (z:A)) =
                 (x:A) =
                 (z:A) [16];
          assume (d:A->A->real) (x:A) (z:A) =
                 (d:A->A->real) (z:A) (x:A) [17];
          assume (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
                 ((real_add:real->real->real)
                 ((d:A->A->real) (x:A) (z:A))
                 ((d:A->A->real) (z:A) (y:A))) [18];
          (real_le:real->real->bool) ((d:A->A->real) (z:A) (x:A))
          (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A))
              (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (z:A) (x:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [19]
            by MIZ3_HOL_CONTEXT ["Z-5"; "Z-4"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] (REAL_ARITH_TAC),8,7,5,7,17,16,15;
          (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (z:A) (x:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [20]
            by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 3),8,7,6,5,7,17,16,15,19;
          (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A))
          (r:real)
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
              ((d:A->A->real) (z:A) (y:A)))
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [21]
            by MIZ3_HOL_BRANCHES ["Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (ASM_REWRITE_TAC []),8,7,6,5,7,17,16,15,20;
          (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
          ((d:A->A->real) (z:A) (y:A)))
          ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              (r:real)) [22]
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 6),9,8,7,6,5,7,17,16,15,21;
          (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [23]
            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-9"; "Z-8"; "Z-7"; "Z-0"] 1 (UND 9),9,8,7,6,5,7,18,17,16,15,22;
        qed
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-9"; "Z-8"; "Z-7"; "Z-0"] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,18,17,16,15,23;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((d:A->A->real) (x:A) (z:A)) /\
        ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (z:A)) =
        (x:A) =
        (z:A) /\
        (d:A->A->real) (x:A) (z:A) = (d:A->A->real) (z:A) (x:A) /\
        (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_add:real->real->real) ((d:A->A->real) (x:A) (z:A))
        ((d:A->A->real) (z:A) (y:A)))
        ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
            ((real_mul:real->real->real) ((real_of_num:num->real)2)
            (r:real)) [24]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"] 1 (DISCH_ALL_TAC),9,8,7,6,5,7,14;
        (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        (r:real)) [25]
          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (UND 0),9,8,7,6,5,7,13,24;
      qed
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,13,25;
      (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
      ((real_mul:real->real->real) ((real_of_num:num->real)2) (r:real)) [26]
        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWR 0),9,8,7,6,5,7,11,12;
    qed
      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,11,26;
    (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
    ((real_mul:real->real->real) ((real_of_num:num->real)2) (r:real)) [27]
      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE 0 (SPECL [parse_term "x:A"; parse_term "z:A"; parse_term "y:A"])),9,8,7,6,5,7,3,10;
  qed
    by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),9,8,7,6,5,7,3,27;
  !(X:A->bool) (d:A->A->real) (x:A) (y:A) (z:A) (r:real).
      (!(x:A) (y:A) (z:A).
           (X:A->bool) (x:A) /\ (X:A->bool) (y:A) /\ (X:A->bool) (z:A)
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((d:A->A->real) (x:A) (y:A)) /\
               ((real_of_num:num->real)0 = (d:A->A->real) (x:A) (y:A)) =
               (x:A) =
               (y:A) /\
               (d:A->A->real) (x:A) (y:A) = (d:A->A->real) (y:A) (x:A) /\
               (real_le:real->real->bool) ((d:A->A->real) (x:A) (z:A))
               ((real_add:real->real->real)
                ((d:A->A->real) (x:A) (y:A))
               ((d:A->A->real) (y:A) (z:A)))) /\
      ((X:A->bool) (z:A) /\
       (X:A->bool) (x:A) /\
       (real_le:real->real->bool) ((d:A->A->real) (z:A) (x:A)) (r:real)) /\
      (X:A->bool) (z:A) /\
      (X:A->bool) (y:A) /\
      (real_le:real->real->bool) ((d:A->A->real) (z:A) (y:A)) (r:real)
      ==> (real_le:real->real->bool) ((d:A->A->real) (x:A) (y:A))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          (r:real)) [28] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [metric_space; closed_ball; IN_ELIM_THM']),28;
|miz}))]);;

  (* }}} *)


let open_ball_sub_closed = prove_by_refinement(
  `!X d (x:A) r.
     (open_ball(X,d) x r SUBSET (closed_ball(X,d) x r))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2484:4:open_ball_sub_closed:0", {miz|!(X:A->bool) d x r. (open_ball (X,d) x r SUBSET closed_ball (X,d) x r)
proof
  let X be A->bool;
  let d be A->A->real;
  let x be A;
  let r be real;
  forall x'. X x /\ X x' /\ d x x' < r ==> X x /\ X x' /\ d x x' <= r [sufficient]
  proof
    let x' be A;
    assume X x /\ X x' /\ d x x' < r [hyp];
    d x x' < r ==> d x x' <= r [sufficient3] by REAL_ARITH_TAC, hyp;
    d x x' <= r [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [SUBSET; IN; open_ball; closed_ball; IN_ELIM_THM'], sufficient;
|miz}))]);;

  (* }}} *)

let ball_symm = prove_by_refinement(
  `!X d (x:A) y r. metric_space(X,d) /\ (X x) /\ (X y) ==>
       (open_ball(X,d) x r y = open_ball(X,d) y r x)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2500:4:ball_symm:0", {miz|!(X:A->bool) d x y r. (metric_space (X,d) /\ X x /\ X y
==> (open_ball (X,d) x r y <=> open_ball (X,d) y r x))
proof
  let X be A->bool;
  let d be A->A->real;
  let x y be A;
  let r be real;
  assume metric_space (X,d) /\ X x /\ X y [hyp];
  d x y < r <=> d y x < r [sufficient2] by ASM_MESON_TAC [metric_space_symm], hyp;
  X x /\ X y /\ d x y < r <=> X y /\ X x /\ d y x < r [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by REWRITE_TAC [open_ball; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let ball_subset_ball = prove_by_refinement(
  `!X d (x:A) z r. metric_space(X,d) /\
       (open_ball(X,d) x r z ) ==>
    (open_ball(X,d) z r SUBSET (open_ball(X,d) x (&.2 * r)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2512:4:ball_subset_ball:0", {miz|!(X:A->bool) d x z r. (metric_space (X,d) /\ open_ball (X,d) x r z
==> open_ball (X,d) z r SUBSET open_ball (X,d) x (&2 * r))
proof
  let X be A->bool;
  let d be A->A->real;
  let x z be A;
  let r be real;
  assume metric_space (X,d) /\ open_ball (X,d) x r z [hyp];
  forall x'. open_ball (X,d) z r x' ==> open_ball (X,d) x (&2 * r) x' [sufficient]
  proof
    let x' be A;
    assume open_ball (X,d) z r x' [hyp2];
    X z /\ X x' /\ X x [first]
    proof
      X x /\ X z /\ d x z < r
      ==> X z /\ X x' /\ d z x' < r
      ==> X z /\ X x' /\ X x [sufficient5] by MESON_TAC [], hyp;
      open_ball (X,d) x r z ==> open_ball (X,d) z r x' ==> X z /\ X x' /\ X x [sufficient4] by REWRITE_TAC [open_ball; IN_ELIM_THM'], sufficient5;
      open_ball (X,d) z r x' ==> X z /\ X x' /\ X x [sufficient3] by MATCH_MP_TAC, sufficient4, hyp;
    qed by MATCH_MP_TAC, sufficient3, hyp2;
    X z /\ X x' /\ X x ==> X x /\ X x' /\ d x x' < &2 * r [second]
    proof
      assume X z /\ X x' /\ X x [hyp3];
      open_ball (X,d) z r x [first2] by ASM_MESON_TAC [ball_symm], hyp, hyp2, hyp3;
      open_ball (X,d) z r x ==> X x /\ X x' /\ d x x' < &2 * r [second2] by ASM_MESON_TAC [BALL_DIST], hyp, hyp2, hyp3;
    qed by TYPE_THEN `open_ball(X,d) z r x` SUBGOAL_TAC, hyp, hyp2, hyp3, first2, second2;
    X x /\ X x' /\ d x x' < &2 * r [sufficient2] by TYPE_THEN `X z /\ X x' /\ X x` SUBGOAL_TAC, hyp, hyp2, first, second;
  qed by REWRITE_TAC [open_ball; IN_ELIM_THM'], sufficient2;
qed by REWRITE_TAC [SUBSET; IN], sufficient;
|miz}))]);;
  (* }}} *)


(* top_of_metric *)

let top_of_metric_unions = prove_by_refinement(
 `!(X:A->bool) d. (metric_space (X,d)) ==>
    (X = UNIONS (top_of_metric (X,d)))`,
  (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2537:4:top_of_metric_unions:0", {miz|!(X:A->bool) d. (metric_space (X,d) ==> X = UNIONS (top_of_metric (X,d)))
proof
  let X be A->bool;
  let d be A->A->real;
  assume metric_space (X,d) [hyp];
  X SUBSET UNIONS (top_of_metric (X,d)) /\
  UNIONS (top_of_metric (X,d)) SUBSET X [sufficient]
  proof
    thus X SUBSET UNIONS (top_of_metric (X,d))
    proof
      forall x.
          x IN X
          ==> (exists t.
                   t IN
                   {A | exists F. F SUBSET open_balls (X,d) /\ A = UNIONS F} /\
                   x IN t) [sufficient12]
      proof
        let x be A;
        assume x IN X [hyp3];
        take open_ball (X,d) x (&1);
        x IN X
        ==> (exists F.
                 F SUBSET open_balls (X,d) /\ open_ball (X,d) x (&1) = UNIONS F) /\
            x IN open_ball (X,d) x (&1) [sufficient14]
        proof
          assume x IN X [hyp4];
          thus exists F.
              F SUBSET open_balls (X,d) /\ open_ball (X,d) x (&1) = UNIONS F
          proof
            take {open_ball (X,d) x (&1)};
            exists x' r. open_ball (X,d) x (&1) = open_ball (X,d) x' r [sufficient23] by MESON_TAC [], hyp, hyp4;
            open_ball (X,d) x (&1) IN open_balls (X,d) [sufficient22] by REWRITE_TAC [open_balls; IN_ELIM_THM], sufficient23;
          qed by REWRITE_TAC [GSYM UNIONS_1; INSERT_SUBSET; EMPTY_SUBSET], sufficient22;
          thus x IN open_ball (X,d) x (&1)
          proof
            X x ==> X x /\ X x /\ d x x < &1 [sufficient17]
            proof
              assume X x [hyp5];
              (X x /\ X x /\ X x
               ==> &0 <= d x x /\
                   (&0 = d x x <=> x = x) /\
                   d x x = d x x /\
                   d x x <= d x x + d x x)
              ==> d x x < &1 [sufficient21] by ASM_MESON_TAC [REAL_ARITH `(&.0) <. (&.1)`], hyp5;
              (forall x y z.
                   X x /\ X y /\ X z
                   ==> &0 <= d x y /\
                       (&0 = d x y <=> x = y) /\
                       d x y = d y x /\
                       d x z <= d x y + d y z)
              ==> d x x < &1 [sufficient20] by DISCH_THEN
                (fun t ->
                   MP_TAC (ISPECL [`x:A`; `x:A`; `x:A`] t)), hyp5, sufficient21;
              metric_space (X,d) ==> d x x < &1 [sufficient19] by REWRITE_TAC [metric_space], sufficient20;
              d x x < &1 [sufficient18] by MATCH_MP_TAC, sufficient19, hyp;
            qed by ASM_REWRITE_TAC [], hyp, hyp5, sufficient18;
            x IN X ==> X x /\ X x /\ d x x < &1 [sufficient16] by ASM_REWRITE_TAC [IN], hyp, sufficient17;
            X x /\ X x /\ d x x < &1 [sufficient15] by MATCH_MP_TAC, sufficient16, hyp4;
          qed by REWRITE_TAC [IN_ELIM_THM; open_ball], sufficient15;
        end;
        x IN X
        ==> open_ball (X,d) x (&1) IN
            {A | exists F. F SUBSET open_balls (X,d) /\ A = UNIONS F} /\
            x IN open_ball (X,d) x (&1) [sufficient13] by REWRITE_TAC [IN_ELIM_THM], sufficient14;
      qed by MATCH_MP_TAC, sufficient13, hyp3;
      forall x. x IN X ==> x IN UNIONS (top_of_metric (X,d)) [sufficient11] by REWRITE_TAC [IN_UNIONS; top_of_metric], sufficient12;
    qed by REWRITE_TAC [SUBSET], sufficient11;
    thus UNIONS (top_of_metric (X,d)) SUBSET X
    proof
      forall A. A IN top_of_metric (X,d) ==> A SUBSET X [sufficient2]
      proof
        let A be A->bool;
        (exists F. F SUBSET open_balls (X,d) /\ A = UNIONS F) ==> A SUBSET X [sufficient3]
        proof
          assume exists F. F SUBSET open_balls (X,d) /\ A = UNIONS F [given];
          consider F' such that F' SUBSET open_balls (X,d) /\ A = UNIONS F' [given_fact] by MESON_TAC, given;
          now [sufficient6]
            let B be A->bool;
            thus B IN F' ==> B SUBSET X
            proof
              assume B IN F' [hyp2];
              B IN open_balls (X,d) [first] by ASM SET_TAC [], hyp, given_fact, hyp2;
              B IN open_balls (X,d) ==> B SUBSET X [second]
              proof
                now [sufficient8]
                  let x be A;
                  thus (exists r. B = open_ball (X,d) x r) ==> B SUBSET X
                  proof
                    assume exists r. B = open_ball (X,d) x r [given2];
                    consider r such that B = open_ball (X,d) x r [given_fact2] by MESON_TAC, given2;
                    forall x'. X x /\ X x' /\ d x x' < r ==> x' IN X [sufficient10] by MESON_TAC [IN], hyp, given_fact, hyp2, given_fact2;
                    open_ball (X,d) x r SUBSET X [sufficient9] by REWRITE_TAC [open_ball; SUBSET; IN_ELIM_THM], sufficient10;
                  qed by ASM_REWRITE_TAC [], hyp, given_fact, hyp2, given_fact2, sufficient9;
                end;
                (exists x r. B = open_ball (X,d) x r) ==> B SUBSET X [sufficient7] by DISCH_THEN (CHOOSE_THEN MP_TAC), hyp, given_fact, hyp2, sufficient8;
              qed by REWRITE_TAC [open_balls; IN_ELIM_THM], sufficient7;
            qed by SUBGOAL_TAC `(B:A->bool) IN open_balls (X,d)`, hyp, given_fact, hyp2, first, second;
          end;
          forall A. A IN F' ==> A SUBSET X [sufficient5] by X_GEN_TAC `B:A->bool`, hyp, given_fact, sufficient6;
          UNIONS F' SUBSET X [sufficient4] by MATCH_MP_TAC UNIONS_SUBSET, sufficient5;
        qed by ASM_REWRITE_TAC [], hyp, given_fact, sufficient4;
      qed by REWRITE_TAC [top_of_metric; IN_ELIM_THM], sufficient3;
    qed by MATCH_MP_TAC UNIONS_SUBSET, sufficient2;
  end;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}))]);;
(* }}} *)

let top_of_metric_empty = prove_by_refinement(
 `!(X:A->bool) d.
   ( (top_of_metric (X,d)) EMPTY)`,
  (* {{{ proof  *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2584:4:top_of_metric_empty:0", {miz|!(X:A->bool) d. (top_of_metric (X,d) {})
proof
  forall X d.
      {A | exists (F' :(A->bool)->bool).
               (F' :(A->bool)->bool) SUBSET open_balls (X,d) /\
               A = UNIONS (F' :(A->bool)->bool)}
      {} [sufficient]
  proof
    let X be A->bool;
    let d be A->A->real;
    exists F. F SUBSET open_balls (X,d) /\ {} = UNIONS F [sufficient2]
    proof
      take ({} :(A->bool)->bool);
    qed by REWRITE_TAC [UNIONS_0; EMPTY_SUBSET];
  qed by REWRITE_TAC [IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [top_of_metric], sufficient;
|miz}))]);;
(* }}} *)

let top_of_metric_open = prove_by_refinement(
 `!(X:A->bool) d F.
    (F SUBSET (open_balls (X,d))) ==>
    ((UNIONS F) IN (top_of_metric(X,d)))`,
 (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2597:4:top_of_metric_open:0", {miz|!(X:A->bool) d F. (F SUBSET open_balls (X,d) ==> UNIONS F IN top_of_metric (X,d))
proof
  forall X d (F' :(A->bool)->bool).
      (F' :(A->bool)->bool) SUBSET open_balls (X,d)
      ==> (exists F''.
               F'' SUBSET open_balls (X,d) /\
               UNIONS (F' :(A->bool)->bool) = UNIONS F'') [sufficient] by MESON_TAC [];
qed by REWRITE_TAC [top_of_metric; IN_ELIM_THM], sufficient;
|miz}))]);;
 (* }}} *)

let top_of_metric_open_balls = prove_by_refinement(
 `!(X:A->bool) d.
    (open_balls (X,d)) SUBSET (top_of_metric(X,d))`,
 (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2608:4:top_of_metric_open_balls:0", {miz|!(X:A->bool) d. (open_balls (X,d) SUBSET top_of_metric (X,d))
proof
  forall X d (x :A->bool).
      (x :A->bool) IN open_balls (X,d)
      ==> (exists F'.
               F' SUBSET open_balls (X,d) /\ (x :A->bool) = UNIONS F') [sufficient2]
  proof
    let X be A->bool;
    let d be A->A->real;
    let x be A->bool;
    assume x IN open_balls (X,d) [hyp];
    take {x};
  qed by ASM SET_TAC [], hyp;
  forall X d (x :A->bool).
      (x :A->bool) IN open_balls (X,d)
      ==> (x :A->bool) IN top_of_metric (X,d) [sufficient] by REWRITE_TAC [top_of_metric; IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [SUBSET], sufficient;
|miz}))]);;
  (* }}} *)

let open_ball_open = prove_by_refinement(
  `! (X:A->bool) d x r. (metric_space(X,d)) ==>
   (top_of_metric (X,d) (open_ball (X,d) x r)) `,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2621:4:open_ball_open:0", {miz|!(X:A->bool) (d:A->A->real) (x:A) (r:real).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real))
    ==> (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real))
        ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
         ((X:A->bool),(d:A->A->real))
         (x:A)
        (r:real)) [1]
proof
  let X be A->bool;
  let d be A->A->real;
  let x be A;
  let r be real;
  assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
         ((X:A->bool),(d:A->A->real)) [2];
  (euclid'open_balls:(A->bool)#(A->A->real)->(A->bool)->bool)
  ((X:A->bool),(d:A->A->real)) SUBSET
  (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
  ((X:A->bool),(d:A->A->real))
  ==> (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
      ((X:A->bool),(d:A->A->real))
      ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
       ((X:A->bool),(d:A->A->real))
       (x:A)
      (r:real)) [3]
  proof
    assume (euclid'open_balls:(A->bool)#(A->A->real)->(A->bool)->bool)
           ((X:A->bool),(d:A->A->real)) SUBSET
           (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
           ((X:A->bool),(d:A->A->real)) [4];
    (!(x:A->bool).
         (?(x':A) (r:real).
              (x:A->bool) =
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (x':A)
              (r:real))
         ==> (x:A->bool) IN
             (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
             ((X:A->bool),(d:A->A->real)))
    ==> (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real))
        ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
         ((X:A->bool),(d:A->A->real))
         (x:A)
        (r:real)) [5]
    proof
      assume !(x:A->bool).
               (?(x':A) (r:real).
                    (x:A->bool) =
                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                    ((X:A->bool),(d:A->A->real))
                    (x':A)
                    (r:real))
               ==> (x:A->bool) IN
                   (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                   ((X:A->bool),(d:A->A->real)) [6];
      (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
      ((X:A->bool),(d:A->A->real))
      ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
       ((X:A->bool),(d:A->A->real))
       (x:A)
      (r:real)) [7]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC [IN]),2,6;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,6,7;
    (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
    ((X:A->bool),(d:A->A->real))
    ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
     ((X:A->bool),(d:A->A->real))
     (x:A)
    (r:real)) [8]
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 1 (REWRITE_RULE [open_balls; SUBSET; IN_ELIM_THM'])),2,4,5;
  qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,4,8;
  (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
  ((X:A->bool),(d:A->A->real))
  ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
   ((X:A->bool),(d:A->A->real))
   (x:A)
  (r:real)) [9] by MIZ3_HOL_BRANCHES ["Z-0"] 1 (TYPEL_THEN [parse_term "X"; parse_term "d"]
  (fun t -> ASSUME_TAC (ISPECL t top_of_metric_open_balls))),2,3;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,9;
|miz}))]);;
  (* }}} *)

(* a set is open then every point contains a ball *)
let top_of_metric_nbd = prove_by_refinement(
 `!(X:A->bool) d A. (metric_space (X,d)) ==>
     ((top_of_metric (X,d) A) <=> ((A SUBSET X) /\
    (!a. (a IN A) ==>
    (?r. (&.0 <. r) /\ (open_ball(X,d) a r SUBSET A)))))`,
(* {{{ proof *)

 [
 (DISCH_ALL_TAC);
 EQ_TAC;
 REWRITE_TAC[top_of_metric;IN_ELIM_THM];
 DISCH_THEN (CHOOSE_THEN MP_TAC);
 DISCH_ALL_TAC;
 CONJ_TAC;
 IMP_RES_THEN ASSUME_TAC top_of_metric_unions;
 ASM_REWRITE_TAC[];
 IMP_RES_THEN ASSUME_TAC top_of_metric_open;
 ASM ONCE_REWRITE_TAC[];
 MATCH_MP_TAC UNIONS_UNIONS;
 ASM_MESON_TAC[SUBSET_TRANS;top_of_metric_open_balls];
 DISCH_ALL_TAC THEN (ASM_REWRITE_TAC[]);
 REWRITE_TAC[IN_UNIONS;UNIONS_SUBSET];
 UNDISCH_FIND_TAC `(IN)`;
 ASM_REWRITE_TAC[];
 REWRITE_TAC[IN_UNIONS];
 DISCH_THEN (CHOOSE_THEN ASSUME_TAC);
 SUBGOAL_TAC `(t IN open_balls (X:A->bool,d))`;
 ASM_MESON_TAC[SUBSET];
 REWRITE_TAC[open_balls;IN_ELIM_THM];
 REPEAT (DISCH_THEN (CHOOSE_THEN MP_TAC));
 DISCH_TAC;
 MP_TAC (SPECL[`(X:A->bool)`; `d:A->A->real`;`a:A`;`x:A`;`r:real`] open_ball_center);
 ASM_REWRITE_TAC[];
 SUBGOAL_TAC `(a:A) IN open_ball(X,d) x r`;
 ASM_MESON_TAC[];
 DISCH_TAC THEN (ASM_REWRITE_TAC[]);
 DISCH_THEN CHOOSE_TAC;
 EXISTS_TAC `r':real`;
 ASM_REWRITE_TAC[];
 (* to here *)
 SUBGOAL_TAC `!s. ((s:A->bool) IN F') ==> (s SUBSET (UNIONS F'))`;
 SET_TAC[];
 ASM_MESON_TAC[SUBSET_TRANS] ; (*second direction: *)
 DISCH_THEN (fun t -> ASSUME_TAC (CONJUNCT1 t) THEN MP_TAC (CONJUNCT2 t));
 DISCH_THEN (fun t -> MP_TAC (REWRITE_RULE[RIGHT_IMP_EXISTS_THM] t));
 REWRITE_TAC[SKOLEM_THM];
 DISCH_THEN CHOOSE_TAC;
 REWRITE_TAC[top_of_metric;IN_ELIM_THM];
 EXISTS_TAC `IMAGE (\b. (open_ball(X,d) b (r b))) (A:A->bool)`;
 CONJ_TAC;
 REWRITE_TAC[IMAGE;SUBSET];
 REWRITE_TAC[IN_ELIM_THM;open_balls];
 MESON_TAC[IN];
 REWRITE_TAC[IMAGE];
 GEN_REWRITE_TAC I [EXTENSION];
 X_GEN_TAC `a:A`;
 REWRITE_TAC[IN_UNIONS];
 REWRITE_TAC[IN_ELIM_THM];
 EQ_TAC;
 DISCH_TAC;
 EXISTS_TAC `open_ball (X,d) (a:A) (r a)`;
 CONJ_TAC;
 EXISTS_TAC `a:A`;
 ASM_REWRITE_TAC[];
 REWRITE_TAC[IN;open_ball];
 REWRITE_TAC[IN_ELIM_THM];
 ASM_MESON_TAC[metric_space_zero;IN;SUBSET];  (* last: *)
 DISCH_THEN (CHOOSE_THEN MP_TAC);
 DISCH_ALL_TAC;
 UNDISCH_FIND_TAC `(?)` ;
 DISCH_THEN (CHOOSE_THEN MP_TAC);
 DISCH_ALL_TAC;
 UNDISCH_FIND_TAC `(!)`;
 DISCH_THEN (fun t -> MP_TAC(SPEC `x:A` t));
 ASM_REWRITE_TAC[];
 DISCH_ALL_TAC;
 ASM_MESON_TAC[SUBSET;IN];
 ]);;

(* }}} *)

let top_of_metric_inter = prove_by_refinement(
 `!(X:A->bool) d. (metric_space (X,d)) ==>
   (!A B. (top_of_metric (X,d) A) /\ (top_of_metric (X,d) B) ==>
      (top_of_metric (X,d) (A INTER B)))`,
(* {{{ proof *)
 [
 DISCH_ALL_TAC;
 DISCH_ALL_TAC;
 IMP_RES_THEN ASSUME_TAC (SPECL [`X:A->bool`;`d:A->A->real`] top_of_metric_nbd);
 UNDISCH_TAC `(top_of_metric (X,d) (B:A->bool))`;
 UNDISCH_TAC `(top_of_metric (X,d) (A:A->bool))`;
 ASM_REWRITE_TAC[];
 DISCH_ALL_TAC;
 DISCH_ALL_TAC;
 CONJ_TAC;
 ASM SET_TAC[];
 DISCH_ALL_TAC;
 UNDISCH_FIND_THEN `(INTER)` (fun t-> (MP_TAC (REWRITE_RULE[IN_INTER]t)) THEN DISCH_ALL_TAC );
 UNDISCH_FIND_THEN `(IN)` (fun t-> ANTE_RES_THEN MP_TAC t);
 UNDISCH_FIND_THEN `(IN)` (fun t-> ANTE_RES_THEN MP_TAC t);
 DISCH_THEN CHOOSE_TAC;
 DISCH_THEN CHOOSE_TAC;
 EXISTS_TAC `if (r<. r') then r else r'`;
 COND_CASES_TAC;
 ASM_REWRITE_TAC[SUBSET_INTER];
 ASM_MESON_TAC[open_ball_nest;SUBSET_TRANS];
 MP_TAC (ARITH_RULE `~(r<.r') ==> ((r'<. r) \/ (r'=r))`) THEN (ASM_REWRITE_TAC[]);
 DISCH_THEN DISJ_CASES_TAC;
 ASM_REWRITE_TAC[SUBSET_INTER];
 ASM_MESON_TAC[open_ball_nest;SUBSET_TRANS];
 ASM_MESON_TAC[SUBSET_INTER];
 ]);;
(* }}} *)

let top_of_metric_union = prove_by_refinement(
  `!(X:A->bool) d. (metric_space(X,d)) ==>
   (!V. (V SUBSET top_of_metric(X,d)) ==>
      (top_of_metric(X,d) (UNIONS V)))`,
(* {{{ proof *)
  [
  DISCH_ALL_TAC;
  MP_TAC (SPECL[`X:A->bool`;`d:A->A->real`] top_of_metric_nbd);
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  DISCH_ALL_TAC;
  CONJ_TAC;
  ASM_MESON_TAC[UNIONS_UNIONS;top_of_metric_unions];
  GEN_TAC;
  REWRITE_TAC[IN_UNIONS];
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  DISCH_ALL_TAC;
  SUBGOAL_TAC `(top_of_metric (X,d)) (t:A->bool)`;
  ASM_MESON_TAC[IN;SUBSET];
  MP_TAC (SPECL[`X:A->bool`;`d:A->A->real`] top_of_metric_nbd);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  UNDISCH_FIND_THEN `(!)` (fun t -> MP_TAC (SPEC `a:A` t));
  ASM_REWRITE_TAC[];
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `r:real`;
  ASM_REWRITE_TAC[];
  ASM SET_TAC[UNIONS];
  ]);;
(* }}} *)

let top_of_metric_top = prove_by_refinement(
 `!(X:A->bool) d. ( (metric_space (X,d))) ==>
    (topology_ (top_of_metric (X,d)))`,
(* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2782:4:top_of_metric_top:0", {miz|!(X:A->bool) d. (metric_space (X,d) ==> topology_ (top_of_metric (X,d)))
proof
  let X be A->bool;
  let d be A->A->real;
  assume metric_space (X,d) [hyp];
  forall A B V.
      top_of_metric (X,d) {} /\
      (top_of_metric (X,d) A /\ top_of_metric (X,d) B
       ==> top_of_metric (X,d) (A INTER B)) /\
      (V SUBSET top_of_metric (X,d) ==> top_of_metric (X,d) (UNIONS V)) [sufficient]
  proof
    let A B be A->bool;
    let V be (A->bool)->bool;
  qed by ASM_SIMP_TAC [top_of_metric_empty; top_of_metric_inter; top_of_metric_union], hyp;
qed by REWRITE_TAC [topology], sufficient;
|miz}))]);;
(* }}} *)

let closed_ball_closed = prove_by_refinement(
  `!X d (x:A) r. (metric_space (X,d)) ==>
     (closed_ (top_of_metric(X,d)) (closed_ball(X,d) x r))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  TYPE_THEN `X x`  ASM_CASES_TAC ;
  REWRITE_TAC[closed];
  ASM_SIMP_TAC [GSYM top_of_metric_unions];
  SUBCONJ_TAC;
  REWRITE_TAC[closed_ball;SUBSET;IN;IN_ELIM_THM'];
  MESON_TAC[];
  DISCH_ALL_TAC;
  REWRITE_TAC[open_DEF];
  COPY 0;
  USE 0 (MATCH_MP top_of_metric_top);
  ONCE_ASM_SIMP_TAC[open_nbd];
  GEN_TAC;
  TYPE_THEN `open_ball(X,d) x' (d x x' -. r)` EXISTS_TAC;
  TYPE_THEN `R = (d x x' -. r)` ABBREV_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `X x'` SUBGOAL_TAC;
  USE 5 (REWRITE_RULE[INR IN_DIFF]);
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  REWRITE_TAC[DIFF_SUBSET;open_ball_subset;INTER;EQ_EMPTY;IN_ELIM_THM'];
  X_GEN_TAC `y:A`;
  REWRITE_TAC[IN];
  ASM_REWRITE_TAC[open_ball;closed_ball];
  REWRITE_TAC[IN_ELIM_THM';GSYM CONJ_ASSOC];
  PROOF_BY_CONTR_TAC;
  USE 7 (REWRITE_RULE[]);
  AND 7;
  REWR 7;
  COPY 3;
  USE 3 (REWRITE_RULE[metric_space]);
  TYPEL_THEN [`x`;`y`;`x'`] (USE 3 o SPECL);
  REWR 3;
  ALL_TAC; (* "bb"; *)
  TYPE_THEN `d x' y = d y x'` SUBGOAL_TAC;
  TYPEL_THEN [`X`;`d`] (fun t-> MATCH_MP_TAC  (SPECL t metric_space_symm));
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  UND 7;
  UND 10;
  AND 3;
  AND 3;
  AND 3;
  UND 3;
  EXPAND_TAC "R";
  ALL_TAC; (* "cb" *)
  REAL_ARITH_TAC;
  ALL_TAC; (* "cbc" *)
  DISCH_TAC;
  ASM_SIMP_TAC [open_ball_open];
  MATCH_MP_TAC  (INR open_ball_nonempty);
  ASM_REWRITE_TAC[];
  EXPAND_TAC "R";
  PROOF_BY_CONTR_TAC;
  USE 8 (MATCH_MP (REAL_ARITH `~(&.0 < d x x' - r) ==> (d x x' <=. r)`));
  USE 5 (REWRITE_RULE[INR IN_DIFF;closed_ball;IN_ELIM_THM']);
  ASM_MESON_TAC[];
  TYPE_THEN `(closed_ball (X,d) x r) = EMPTY` SUBGOAL_TAC;
(**** Old step changed by JRH for modified set comprehensions
  ASM_REWRITE_TAC[closed_ball;EMPTY;GSPEC];
 ***)
  ASM_REWRITE_TAC[closed_ball;IN_ELIM_THM; EXTENSION; NOT_IN_EMPTY];
  DISCH_THEN (REWRT_TAC);
  ALL_TAC; (* "cbc1" *)
  ASM_MESON_TAC[empty_closed;top_of_metric_top];
  ]);;
  (* }}} *)

let open_ball_nbd = prove_by_refinement(
  `!X d C x. ?e. (metric_space((X:A->bool),d)) /\ (C x) /\
    (top_of_metric (X,d) C) ==>
   ((&.0 < e) /\ (open_ball (X,d) x e SUBSET C))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2868:4:open_ball_nbd:0", {miz|!(X:A->bool) (d:A->A->real) 
    (C:A->bool) (x:A).
    ?(e:real).
        (euclid'metric_space:(A->bool)#(A->A->real)->bool)
        ((X:A->bool),(d:A->A->real)) /\
        (C:A->bool) (x:A) /\
        (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real))
        (C:A->bool)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (x:A)
            (e:real) SUBSET
            (C:A->bool) [1]
proof
  !(X:A->bool) (C:A->bool) 
      (d:A->A->real) (x:A).
      ?(e:real).
          (euclid'metric_space:(A->bool)#(A->A->real)->bool)
          ((X:A->bool),(d:A->A->real)) /\
          (C:A->bool) (x:A) /\
          (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
          ((X:A->bool),(d:A->A->real))
          (C:A->bool)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (x:A)
              (e:real) SUBSET
              (C:A->bool) [2]
  proof
    let X C be A->bool;
    let d be A->A->real;
    let x be A;
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real))
    ==> (C:A->bool) (x:A)
    ==> (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real))
        (C:A->bool)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (x:A)
             (e:real) SUBSET
             (C:A->bool)) [3]
    proof
      assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
             ((X:A->bool),(d:A->A->real)) [4];
      assume (C:A->bool) (x:A) [5];
      assume (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
             ((X:A->bool),(d:A->A->real))
             (C:A->bool) [6];
      (?(F':(A->bool)->bool).
           (!(x:A->bool).
                (F':(A->bool)->bool) (x:A->bool)
                ==> (?(x':A) 
                         (r:real).
                         (x:A->bool) =
                         (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                         ((X:A->bool),(d:A->A->real))
                         (x':A)
                         (r:real))) /\
           (C:A->bool) =
           (UNIONS:((A->bool)->bool)->A->bool) (F':(A->bool)->bool))
      ==> (?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
               ((X:A->bool),(d:A->A->real))
               (x:A)
               (e:real) SUBSET
               (C:A->bool)) [7]
      proof
        assume ?F.
                   (!x.
                        F x
                        ==> (?x' r. x = euclid'open_ball (X,d) x' r)) /\
                   C = UNIONS F [8];
        !(F':(A->bool)->bool).
            (!(x:A->bool).
                 (F':(A->bool)->bool) (x:A->bool)
                 ==> (?(x':A) 
                          (r:real).
                          (x:A->bool) =
                          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                          ((X:A->bool),(d:A->A->real))
                          (x':A)
                          (r:real))) /\
            (C:A->bool) =
            (UNIONS:((A->bool)->bool)->A->bool) (F':(A->bool)->bool)
            ==> (?(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real) /\
                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                     ((X:A->bool),(d:A->A->real))
                     (x:A)
                     (e:real) SUBSET
                     (C:A->bool)) [9]
        proof
          let F' be (A->bool)->bool;
          assume (!(x:A->bool).
                      (F':(A->bool)->bool) (x:A->bool)
                      ==> (?(x':A) (r:real).
                               (x:A->bool) =
                               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                               ((X:A->bool),(d:A->A->real))
                               (x':A)
                               (r:real))) /\
                 (C:A->bool) =
                 (UNIONS:((A->bool)->bool)->A->bool)
                 (F':(A->bool)->bool) [10];
          (C:A->bool) =
          (UNIONS:((A->bool)->bool)->A->bool) (F':(A->bool)->bool)
          ==> (!(x:A->bool).
                   (F':(A->bool)->bool) (x:A->bool)
                   ==> (?(x':A) 
                            (r:real).
                            (x:A->bool) =
                            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                            ((X:A->bool),(d:A->A->real))
                            (x':A)
                            (r:real)))
          ==> (?(e:real).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (e:real) /\
                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                   ((X:A->bool),(d:A->A->real))
                   (x:A)
                   (e:real) SUBSET
                   (C:A->bool)) [11]
          proof
            assume (C:A->bool) =
                   (UNIONS:((A->bool)->bool)->A->bool)
                   (F':(A->bool)->bool) [12];
            assume !(x:A->bool).
                       (F':(A->bool)->bool) (x:A->bool)
                       ==> (?(x':A) (r:real).
                                (x:A->bool) =
                                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                ((X:A->bool),(d:A->A->real))
                                (x':A)
                                (r:real)) [13];
            (UNIONS:((A->bool)->bool)->A->bool) (F':(A->bool)->bool)
            (x:A)
            ==> (?(e:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (e:real) /\
                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                     ((X:A->bool),(d:A->A->real))
                     (x:A)
                     (e:real) SUBSET
                     (UNIONS:((A->bool)->bool)->A->bool)
                     (F':(A->bool)->bool)) [14]
            proof
              assume (UNIONS:((A->bool)->bool)->A->bool)
                     (F':(A->bool)->bool)
                     (x:A) [15];
              (?(u:A->bool).
                   (F':(A->bool)->bool) (u:A->bool) /\
                   (u:A->bool) (x:A))
              ==> (?(e:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (e:real) /\
                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                       ((X:A->bool),(d:A->A->real))
                       (x:A)
                       (e:real) SUBSET
                       (UNIONS:((A->bool)->bool)->A->bool)
                       (F':(A->bool)->bool)) [16]
              proof
                assume ?(u:A->bool).
                           (F':(A->bool)->bool) (u:A->bool) /\
                           (u:A->bool) (x:A) [17];
                !(u:A->bool).
                    (F':(A->bool)->bool) (u:A->bool) /\
                    (u:A->bool) (x:A)
                    ==> (?(e:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (e:real) /\
                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                             ((X:A->bool),(d:A->A->real))
                             (x:A)
                             (e:real) SUBSET
                             (UNIONS:((A->bool)->bool)->A->bool)
                             (F':(A->bool)->bool)) [18]
                proof
                  let u be A->bool;
                  assume (F':(A->bool)->bool) (u:A->bool) /\
                         (u:A->bool) (x:A) [19];
                  ((F':(A->bool)->bool) (u:A->bool)
                   ==> (?(x:A) (r:real).
                            (u:A->bool) =
                            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                            ((X:A->bool),(d:A->A->real))
                            (x:A)
                            (r:real)))
                  ==> (?(e:real).
                           (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (e:real) /\
                           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                           ((X:A->bool),(d:A->A->real))
                           (x:A)
                           (e:real) SUBSET
                           (UNIONS:((A->bool)->bool)->A->bool)
                           (F':(A->bool)->bool)) [20]
                  proof
                    assume (F':(A->bool)->bool) (u:A->bool)
                           ==> (?(x:A) (r:real).
                                    (u:A->bool) =
                                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                    ((X:A->bool),(d:A->A->real))
                                    (x:A)
                                    (r:real)) [21];
                    (?(x:A) (r:real).
                         (u:A->bool) =
                         (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                         ((X:A->bool),(d:A->A->real))
                         (x:A)
                         (r:real))
                    ==> (?(e:real).
                             (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             (e:real) /\
                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                             ((X:A->bool),(d:A->A->real))
                             (x:A)
                             (e:real) SUBSET
                             (UNIONS:((A->bool)->bool)->A->bool)
                             (F':(A->bool)->bool)) [22]
                    proof
                      assume ?(x:A) (r:real).
                                 (u:A->bool) =
                                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                 ((X:A->bool),(d:A->A->real))
                                 (x:A)
                                 (r:real) [23];
                      !(x':A).
                          (?(r:real).
                               (u:A->bool) =
                               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                               ((X:A->bool),(d:A->A->real))
                               (x':A)
                               (r:real))
                          ==> (?(e:real).
                                   (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (e:real) /\
                                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                   ((X:A->bool),(d:A->A->real))
                                   (x:A)
                                   (e:real) SUBSET
                                   (UNIONS:((A->bool)->bool)->A->bool)
                                   (F':(A->bool)->bool)) [24]
                      proof
                        let x' be A;
                        assume ?(r:real).
                                   (u:A->bool) =
                                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                   ((X:A->bool),(d:A->A->real))
                                   (x':A)
                                   (r:real) [25];
                        !(r:real).
                            (u:A->bool) =
                            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                            ((X:A->bool),(d:A->A->real))
                            (x':A)
                            (r:real)
                            ==> (?(e:real).
                                     (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (e:real) /\
                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                     ((X:A->bool),(d:A->A->real))
                                     (x:A)
                                     (e:real) SUBSET
                                     (UNIONS:((A->bool)->bool)->A->bool)
                                     (F':(A->bool)->bool)) [26]
                        proof
                          let r be real;
                          assume (u:A->bool) =
                                 (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                 ((X:A->bool),(d:A->A->real))
                                 (x':A)
                                 (r:real) [27];
                          (F':(A->bool)->bool)
                          ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                           ((X:A->bool),(d:A->A->real))
                           (x':A)
                          (r:real)) /\
                          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                          ((X:A->bool),(d:A->A->real))
                          (x':A)
                          (r:real)
                          (x:A)
                          ==> (?(e:real).
                                   (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   (e:real) /\
                                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                   ((X:A->bool),(d:A->A->real))
                                   (x:A)
                                   (e:real) SUBSET
                                   (UNIONS:((A->bool)->bool)->A->bool)
                                   (F':(A->bool)->bool)) [28]
                          proof
                            assume (F':(A->bool)->bool)
                                   ((euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                    ((X:A->bool),(d:A->A->real))
                                    (x':A)
                                   (r:real)) /\
                                   (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                   ((X:A->bool),(d:A->A->real))
                                   (x':A)
                                   (r:real)
                                   (x:A) [29];
                            ((euclid'metric_space:(A->bool)#(A->A->real)->bool)
                             ((X:A->bool),(d:A->A->real)) /\
                             (x:A) IN
                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                             ((X:A->bool),(d:A->A->real))
                             (x':A)
                             (r:real)
                             ==> (?(r':real).
                                      (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r':real) /\
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x:A)
                                      (r':real) SUBSET
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x':A)
                                      (r:real)))
                            ==> (?(e:real).
                                     (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (e:real) /\
                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                     ((X:A->bool),(d:A->A->real))
                                     (x:A)
                                     (e:real) SUBSET
                                     (UNIONS:((A->bool)->bool)->A->bool)
                                     (F':(A->bool)->bool)) [30]
                            proof
                              assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
                                     ((X:A->bool),(d:A->A->real)) /\
                                     (x:A) IN
                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                     ((X:A->bool),(d:A->A->real))
                                     (x':A)
                                     (r:real)
                                     ==> (?(r':real).
                                              (real_lt:real->real->bool)
                                              ((real_of_num:num->real)0)
                                              (r':real) /\
                                              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                              ((X:A->bool),
                                               (d:A->A->real))
                                              (x:A)
                                              (r':real) SUBSET
                                              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                              ((X:A->bool),
                                               (d:A->A->real))
                                              (x':A)
                                              (r:real)) [31];
                              ((euclid'metric_space:(A->bool)#(A->A->real)->bool)
                               ((X:A->bool),(d:A->A->real)) /\
                               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                               ((X:A->bool),(d:A->A->real))
                               (x':A)
                               (r:real)
                               (x:A)
                               ==> (?(r':real).
                                        (real_lt:real->real->bool)
                                        ((real_of_num:num->real)0)
                                        (r':real) /\
                                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                        ((X:A->bool),(d:A->A->real))
                                        (x:A)
                                        (r':real) SUBSET
                                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                        ((X:A->bool),(d:A->A->real))
                                        (x':A)
                                        (r:real)))
                              ==> (?(e:real).
                                       (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       (e:real) /\
                                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                       ((X:A->bool),(d:A->A->real))
                                       (x:A)
                                       (e:real) SUBSET
                                       (UNIONS:((A->bool)->bool)->A->bool)
                                       (F':(A->bool)->bool)) [32]
                              proof
                                assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
                                       ((X:A->bool),(d:A->A->real)) /\
                                       (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                       ((X:A->bool),(d:A->A->real))
                                       (x':A)
                                       (r:real)
                                       (x:A)
                                       ==> (?(r':real).
                                                (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (r':real) /\
                                                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                                ((X:A->bool),
                                                 (d:A->A->real))
                                                (x:A)
                                                (r':real) SUBSET
                                                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                                ((X:A->bool),
                                                 (d:A->A->real))
                                                (x':A)
                                                (r:real)) [33];
                                (?(r':real).
                                     (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (r':real) /\
                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                     ((X:A->bool),(d:A->A->real))
                                     (x:A)
                                     (r':real) SUBSET
                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                     ((X:A->bool),(d:A->A->real))
                                     (x':A)
                                     (r:real))
                                ==> (?(e:real).
                                         (real_lt:real->real->bool)
                                         ((real_of_num:num->real)0)
                                         (e:real) /\
                                         (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                         ((X:A->bool),(d:A->A->real))
                                         (x:A)
                                         (e:real) SUBSET
                                         (UNIONS:((A->bool)->bool)->A->bool)
                                         (F':(A->bool)->bool)) [34]
                                proof
                                  assume ?(r':real).
                                             (real_lt:real->real->bool)
                                             ((real_of_num:num->real)0)
                                             (r':real) /\
                                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                             ((X:A->bool),
                                              (d:A->A->real))
                                             (x:A)
                                             (r':real) SUBSET
                                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                             ((X:A->bool),
                                              (d:A->A->real))
                                             (x':A)
                                             (r:real) [35];
                                  !(r':real).
                                      (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (r':real) /\
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x:A)
                                      (r':real) SUBSET
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x':A)
                                      (r:real)
                                      ==> (?(e:real).
                                               (real_lt:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               (e:real) /\
                                               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                               ((X:A->bool),
                                                (d:A->A->real))
                                               (x:A)
                                               (e:real) SUBSET
                                               (UNIONS:((A->bool)->bool)->A->bool)
                                               (F':(A->bool)->bool)) [36]
                                  proof
                                    let r' be real;
                                    assume (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           (r':real) /\
                                           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                           ((X:A->bool),(d:A->A->real))
                                           (x:A)
                                           (r':real) SUBSET
                                           (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                           ((X:A->bool),(d:A->A->real))
                                           (x':A)
                                           (r:real) [37];
                                    !(x'':A).
                                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                        ((X:A->bool),(d:A->A->real))
                                        (x:A)
                                        (r':real)
                                        (x'':A)
                                        ==> (?(u:A->bool).
                                                 (F':(A->bool)->bool)
                                                 (u:A->bool) /\
                                                 (u:A->bool) (x'':A)) [38]
                                    proof
                                      let x'' be A;
                                      assume (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                             ((X:A->bool),
                                              (d:A->A->real))
                                             (x:A)
                                             (r':real)
                                             (x'':A) [39];
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x:A)
                                      (r':real) SUBSET
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x':A)
                                      (r:real)
                                      ==> (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          (r':real)
                                      ==> (?(u:A->bool).
                                               (F':(A->bool)->bool)
                                               (u:A->bool) /\
                                               (u:A->bool) (x'':A)) [40]
                                      proof
                                        assume (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                               ((X:A->bool),
                                                (d:A->A->real))
                                               (x:A)
                                               (r':real) SUBSET
                                               (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                               ((X:A->bool),
                                                (d:A->A->real))
                                               (x':A)
                                               (r:real) [41];
                                        assume (real_lt:real->real->bool)
                                               ((real_of_num:num->real)0)
                                               (r':real) [42];
                                        (!(x'':A).
                                             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                             ((X:A->bool),
                                              (d:A->A->real))
                                             (x:A)
                                             (r':real)
                                             (x'':A)
                                             ==> (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                                 ((X:A->bool),
                                                  (d:A->A->real))
                                                 (x':A)
                                                 (r:real)
                                                 (x'':A))
                                        ==> (?(u:A->bool).
                                                 (F':(A->bool)->bool)
                                                 (u:A->bool) /\
                                                 (u:A->bool) (x'':A)) [43]
                                        proof
                                          assume !(x'':A).
                                                     (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                                     ((X:A->bool),
                                                      (d:A->A->real))
                                                     (x:A)
                                                     (r':real)
                                                     (x'':A)
                                                     ==> (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                                         ((X:A->bool),
                                                          (d:A->A->real))
                                                         (x':A)
                                                         (r:real)
                                                         (x'':A) [44];
                                          ?(u:A->bool).
                                              (F':(A->bool)->bool)
                                              (u:A->bool) /\
                                              (u:A->bool) (x'':A) [45]
                                            by MIZ3_HOL_CONTEXT ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-5"; "Z-6"; "Z-4"] (ASM_MESON_TAC []),4,12,27,29,39,42,44;
                                        qed
                                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-5"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,39,42,44,45;
                                        ?(u:A->bool).
                                            (F':(A->bool)->bool)
                                            (u:A->bool) /\
                                            (u:A->bool) (x'':A) [46]
                                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-5"; "Z-6"; "Z-4"] 1 (USE 4 (REWRITE_RULE [SUBSET; IN; IN_ELIM_THM'])),4,12,27,29,39,42,41,43;
                                      qed
                                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-5"; ""; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,39,42,41,46;
                                      ?(u:A->bool).
                                          (F':(A->bool)->bool)
                                          (u:A->bool) /\
                                          (u:A->bool) (x'':A) [47]
                                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"; "Z-5"] 1 (AND 4),4,12,27,29,37,39,40;
                                    qed
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"; "Z-5"] 1 (!EVERY_STEP_TAC),4,12,27,29,37,39,47;
                                    !(x':A).
                                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                        ((X:A->bool),(d:A->A->real))
                                        (x:A)
                                        (r':real)
                                        (x':A)
                                        ==> (?(u:A->bool).
                                                 (F':(A->bool)->bool)
                                                 (u:A->bool) /\
                                                 (u:A->bool) (x':A)) [48]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (DISCH_ALL_TAC),4,12,27,29,37,38;
                                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                    ((X:A->bool),(d:A->A->real))
                                    (x:A)
                                    (r':real) SUBSET
                                    (UNIONS:((A->bool)->bool)->A->bool)
                                    (F':(A->bool)->bool) [49]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (REWRITE_TAC [SUBSET; UNIONS; IN; IN_ELIM_THM']),4,12,27,29,37,48;
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (r':real) /\
                                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                    ((X:A->bool),(d:A->A->real))
                                    (x:A)
                                    (r':real) SUBSET
                                    (UNIONS:((A->bool)->bool)->A->bool)
                                    (F':(A->bool)->bool) [50]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (ASM_REWRITE_TAC []),4,12,27,29,37,49;
                                    ?(e:real).
                                        (real_lt:real->real->bool)
                                        ((real_of_num:num->real)0)
                                        (e:real) /\
                                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                        ((X:A->bool),(d:A->A->real))
                                        (x:A)
                                        (e:real) SUBSET
                                        (UNIONS:((A->bool)->bool)->A->bool)
                                        (F':(A->bool)->bool) [51]
                                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (TYPE_THEN (parse_term "r'") EXISTS_TAC),4,12,27,29,37,50;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,37,51;
                                  ?(e:real).
                                      (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (e:real) /\
                                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                      ((X:A->bool),(d:A->A->real))
                                      (x:A)
                                      (e:real) SUBSET
                                      (UNIONS:((A->bool)->bool)->A->bool)
                                      (F':(A->bool)->bool) [52]
                                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (CHO 4),4,12,27,29,35,36;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,35,52;
                                ?(e:real).
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    (e:real) /\
                                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                    ((X:A->bool),(d:A->A->real))
                                    (x:A)
                                    (e:real) SUBSET
                                    (UNIONS:((A->bool)->bool)->A->bool)
                                    (F':(A->bool)->bool) [53]
                                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (REWR 4),4,12,27,29,33,34;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,33,53;
                              ?(e:real).
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (e:real) /\
                                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                  ((X:A->bool),(d:A->A->real))
                                  (x:A)
                                  (e:real) SUBSET
                                  (UNIONS:((A->bool)->bool)->A->bool)
                                  (F':(A->bool)->bool) [54]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; "Z-4"] 1 (USE 4 (REWRITE_RULE [IN])),4,12,27,29,31,32;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,31,54;
                            ?(e:real).
                                (real_lt:real->real->bool)
                                ((real_of_num:num->real)0)
                                (e:real) /\
                                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                                ((X:A->bool),(d:A->A->real))
                                (x:A)
                                (e:real) SUBSET
                                (UNIONS:((A->bool)->bool)->A->bool)
                                (F':(A->bool)->bool) [55]
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; "Z-1"] 1 (TYPEL_THEN
  [parse_term "X";
  parse_term "d";
  parse_term "x";
  parse_term "x'";
  parse_term "r"] (fun t -> ASSUME_TAC (ISPECL t open_ball_center))),4,12,27,29,30;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),4,12,27,29,55;
                          ?(e:real).
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (e:real) /\
                              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                              ((X:A->bool),(d:A->A->real))
                              (x:A)
                              (e:real) SUBSET
                              (UNIONS:((A->bool)->bool)->A->bool)
                              (F':(A->bool)->bool) [56]
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (REWR 1),4,12,19,27,28;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,19,27,56;
                        ?(e:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (e:real) /\
                            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                            ((X:A->bool),(d:A->A->real))
                            (x:A)
                            (e:real) SUBSET
                            (UNIONS:((A->bool)->bool)->A->bool)
                            (F':(A->bool)->bool) [57]
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (CHO 3),4,12,19,25,26;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,19,25,57;
                      ?(e:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (e:real) /\
                          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                          ((X:A->bool),(d:A->A->real))
                          (x:A)
                          (e:real) SUBSET
                          (UNIONS:((A->bool)->bool)->A->bool)
                          (F':(A->bool)->bool) [58]
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (CHO 3),4,12,19,23,24;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,19,23,58;
                    ?(e:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (e:real) /\
                        (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                        ((X:A->bool),(d:A->A->real))
                        (x:A)
                        (e:real) SUBSET
                        (UNIONS:((A->bool)->bool)->A->bool)
                        (F':(A->bool)->bool) [59]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; "Z-3"] 1 (REWR 3),4,12,19,21,22;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),4,12,19,21,59;
                  ?(e:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (e:real) /\
                      (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                      ((X:A->bool),(d:A->A->real))
                      (x:A)
                      (e:real) SUBSET
                      (UNIONS:((A->bool)->bool)->A->bool)
                      (F':(A->bool)->bool) [60]
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (TYPE_THEN (parse_term "u") ((o) (USE 3) SPEC)),4,13,12,19,20;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,13,12,19,60;
                ?(e:real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (e:real) /\
                    (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                    ((X:A->bool),(d:A->A->real))
                    (x:A)
                    (e:real) SUBSET
                    (UNIONS:((A->bool)->bool)->A->bool)
                    (F':(A->bool)->bool) [61]
                  by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (CHO 1),4,13,12,17,18;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,13,12,17,61;
              ?(e:real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (e:real) /\
                  (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                  ((X:A->bool),(d:A->A->real))
                  (x:A)
                  (e:real) SUBSET
                  (UNIONS:((A->bool)->bool)->A->bool)
                  (F':(A->bool)->bool) [62]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (USE 1 (REWRITE_RULE [UNIONS; IN; IN_ELIM_THM'])),4,13,12,15,16;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,13,12,15,62;
            ?(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (x:A)
                (e:real) SUBSET
                (UNIONS:((A->bool)->bool)->A->bool)
                (F':(A->bool)->bool) [63]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-3"; "Z-2"] 1 (REWR 1),5,4,13,12,14;
            ?(e:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (e:real) /\
                (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
                ((X:A->bool),(d:A->A->real))
                (x:A)
                (e:real) SUBSET
                (C:A->bool) [64]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-3"; "Z-2"] 1 (ASM_REWRITE_TAC []),5,4,13,12,63;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""] 1 (!EVERY_STEP_TAC),5,4,13,12,64;
          ?(e:real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (e:real) /\
              (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
              ((X:A->bool),(d:A->A->real))
              (x:A)
              (e:real) SUBSET
              (C:A->bool) [65]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (AND 2),5,4,10,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,10,65;
        ?(e:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (x:A)
            (e:real) SUBSET
            (C:A->bool) [66]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (CHO 2),5,4,8,9;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,8,66;
      ?(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real) /\
          (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
          ((X:A->bool),(d:A->A->real))
          (x:A)
          (e:real) SUBSET
          (C:A->bool) [67]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (USE 2 (REWRITE_RULE [top_of_metric; open_balls; IN_ELIM_THM'; SUBSET; IN])),6,5,4,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,67;
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (C:A->bool) (x:A) /\
    (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
    ((X:A->bool),(d:A->A->real))
    (C:A->bool)
    ==> (?(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) /\
             (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
             ((X:A->bool),(d:A->A->real))
             (x:A)
             (e:real) SUBSET
             (C:A->bool)) [68]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
    ?(e:real).
        (euclid'metric_space:(A->bool)#(A->A->real)->bool)
        ((X:A->bool),(d:A->A->real)) /\
        (C:A->bool) (x:A) /\
        (euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real))
        (C:A->bool)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real) /\
            (euclid'open_ball:(A->bool)#(A->A->real)->A->real->A->bool)
            ((X:A->bool),(d:A->A->real))
            (x:A)
            (e:real) SUBSET
            (C:A->bool) [69]
      by MIZ3_HOL_BRANCHES [] 1 (RIGHT_TAC "e"),68;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),69;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;

  (* }}} *)


(* closure *)

let closure_closed = prove_by_refinement(
  `!U (A:A->bool). (topology_ U) /\ (A SUBSET (UNIONS U))  ==>
    (closed_ U (closure U A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2908:4:closure_closed:0", {miz|!(U:(A->bool)->bool) A. (topology_ U /\ A SUBSET UNIONS U ==> closed_ U (closure U A))
proof
  let U be (A->bool)->bool;
  let A be A->bool;
  assume topology_ U /\ A SUBSET UNIONS U [hyp];
  (forall a. closed_ U a /\ A SUBSET a ==> closed_ U a) /\
  ~({B | closed_ U B /\ A SUBSET B} = {}) [sufficient4]
  proof
    thus forall a. closed_ U a /\ A SUBSET a ==> closed_ U a by MESON_TAC [], hyp;
    thus ~({B | closed_ U B /\ A SUBSET B} = {})
    proof
      exists u. u IN {B | closed_ U B /\ A SUBSET B} [sufficient5]
      proof
        take UNIONS U;
        closed_ U (UNIONS U) [sufficient6] by ASM_SIMP_TAC [closed_UNIV], hyp;
      qed by ASM_REWRITE_TAC [IN_ELIM_THM'], hyp, sufficient6;
    qed by REWRITE_TAC [EMPTY_EXISTS], sufficient5;
  end;
  topology_ U /\
  (forall a. closed_ U a /\ A SUBSET a ==> closed_ U a) /\
  ~({B | closed_ U B /\ A SUBSET B} = {}) [sufficient3] by ASM_REWRITE_TAC [], hyp, sufficient4;
  topology_ U /\
  (forall a. {B | closed_ U B /\ A SUBSET B} a ==> closed_ U a) /\
  ~({B | closed_ U B /\ A SUBSET B} = {}) [sufficient2] by REWRITE_TAC [IN_ELIM_THM], sufficient3;
  closed_ U (INTERS {B | closed_ U B /\ A SUBSET B}) [sufficient] by MATCH_MP_TAC closed_inter, sufficient2;
qed by REWRITE_TAC [closure], sufficient;
|miz}))]);;
(* }}} *)

let subset_closure = prove_by_refinement(
  `!U (A:A->bool). (topology_ U) ==> (A SUBSET (closure U A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2927:4:subset_closure:0", {miz|!(U:(A->bool)->bool) A. (topology_ U ==> A SUBSET closure U A)
proof
  let U be (A->bool)->bool;
  let A be A->bool;
  assume topology_ U [hyp];
  now [sufficient2]
    let a be A;
    thus a IN A
    ==> (forall t. closed_ U t /\ (forall x. x IN A ==> x IN t) ==> a IN t) by MESON_TAC [IN], hyp;
  end;
  forall x.
      x IN A
      ==> (forall t.
               closed_ U t /\ (forall x. x IN A ==> x IN t) ==> x IN t) [sufficient] by X_GEN_TAC `a:A`, hyp, sufficient2;
qed by PURE_REWRITE_TAC [closure; SUBSET; IN_INTERS; IN_ELIM_THM], sufficient;
|miz}))]);;
  (* }}} *)

let closure_subset = prove_by_refinement(
  `!U (A:A->bool) B. (topology_ U) /\ (closed_ U B) /\ (A SUBSET B)
    ==> (closure U A SUBSET B)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2938:4:closure_subset:0", {miz|!(U:(A->bool)->bool) A B. (topology_ U /\ closed_ U B /\ A SUBSET B ==> closure U A SUBSET B)
proof
  forall (U :(A->bool)->bool) A B.
      topology_ (U :(A->bool)->bool) /\
      closed_ (U :(A->bool)->bool) B /\
      A SUBSET B
      ==> INTERS {B | closed_ (U :(A->bool)->bool) B /\ A SUBSET B} SUBSET
          B [sufficient]
  proof
    let U be (A->bool)->bool;
    let A B be A->bool;
    assume topology_ U /\ closed_ U B /\ A SUBSET B [hyp];
    B IN {B | closed_ U B /\ A SUBSET B} [sufficient2] by ASM_REWRITE_TAC [IN_ELIM_THM], hyp;
  qed by MATCH_MP_TAC INTERS_SUBSET, sufficient2;
qed by REWRITE_TAC [closure], sufficient;
|miz}))]);;
  (* }}} *)

let closure_self = prove_by_refinement(
  `!U (A:A->bool). (topology_ U) /\ (closed_ U A) ==>
     (closure U A = A)`,
  (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2950:4:closure_self:0", {miz|!(U:(A->bool)->bool) A. (topology_ U /\ closed_ U A ==> closure U A = A)
proof
  let U be (A->bool)->bool;
  let A be A->bool;
  assume topology_ U /\ closed_ U A [hyp];
  closure U A SUBSET A [sufficient2] by ASM_SIMP_TAC [closure_subset; SUBSET_REFL], hyp;
  closure U A SUBSET A /\ A SUBSET closure U A [sufficient] by ASM_SIMP_TAC [subset_closure], hyp, sufficient2;
qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient;
|miz}))]);;
 (* }}} *)

let closure_close = prove_by_refinement(
  `!U Z (A:A->bool). (topology_ U) /\ (Z SUBSET (UNIONS U)) ==>
     ((A = closure U Z) = ((Z SUBSET A) /\ (closed_ U A) /\
         (!B. (closed_ U B) /\ ((Z SUBSET B)) ==>
             (A SUBSET B))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:2962:4:closure_close:0", {miz|!(U:(A->bool)->bool) Z A. (topology_ U /\ Z SUBSET UNIONS U
==> (A = closure U Z <=>
     Z SUBSET A /\
     closed_ U A /\
     (forall B. closed_ U B /\ Z SUBSET B ==> A SUBSET B)))
proof
  let U be (A->bool)->bool;
  let Z A be A->bool;
  assume topology_ U /\ Z SUBSET UNIONS U [hyp];
  A = closure U Z
  ==> Z SUBSET A /\
      closed_ U A /\
      (forall B. closed_ U B /\ Z SUBSET B ==> A SUBSET B) [forward]
  proof
    Z SUBSET closure U Z /\
    closed_ U (closure U Z) /\
    (forall B. closed_ U B /\ Z SUBSET B ==> closure U Z SUBSET B) [sufficient] by ASM_SIMP_TAC [subset_closure; closure_closed; closure_subset], hyp;
  qed by DISCH_THEN REWRT_TAC, hyp, sufficient;
  Z SUBSET A /\
  closed_ U A /\
  (forall B. closed_ U B /\ Z SUBSET B ==> A SUBSET B)
  ==> A = closure U Z [backward]
  proof
    assume Z SUBSET A /\
    closed_ U A /\
    (forall B. closed_ U B /\ Z SUBSET B ==> A SUBSET B) [hyp2];
    A SUBSET INTERS {B | closed_ U B /\ Z SUBSET B} /\
    INTERS {B | closed_ U B /\ Z SUBSET B} SUBSET A [sufficient3]
    proof
      thus A SUBSET INTERS {B | closed_ U B /\ Z SUBSET B}
      proof
        forall x. {B | closed_ U B /\ Z SUBSET B} x ==> A SUBSET x [sufficient6] by REWRITE_TAC [IN_ELIM_THM'], hyp2;
      qed by REWRITE_TAC [SUBSET_INTERS], sufficient6;
      thus INTERS {B | closed_ U B /\ Z SUBSET B} SUBSET A
      proof
        closed_ U A /\ Z SUBSET A [sufficient5] by ASM_REWRITE_TAC [], hyp2;
        A IN {B | closed_ U B /\ Z SUBSET B} [sufficient4] by REWRITE_TAC [IN_ELIM_THM'], sufficient5;
      qed by MATCH_MP_TAC INTERS_SUBSET, sufficient4;
    end;
    A = INTERS {B | closed_ U B /\ Z SUBSET B} [sufficient2] by MATCH_MP_TAC SUBSET_ANTISYM, sufficient3;
  qed by REWRITE_TAC [closure], sufficient2;
qed by EQ_TAC, forward, backward;
|miz}))]);;
  (* }}} *)

let closure_open = prove_by_refinement(
  `!U Z (A:A->bool). (topology_ U) /\ (Z SUBSET (UNIONS U)) ==>
     ((A = closure U Z) = ((Z SUBSET A) /\ (closed_ U A) /\
            (!B. (open_ U B) /\ ((B INTER Z) = EMPTY) ==>
             ((B INTER A) = EMPTY))))`,
  (* {{{ proof *)

  [
  REP_GEN_TAC;
  DISCH_TAC;
  ASM_SIMP_TAC[closure_close];
  MATCH_MP_TAC (TAUT `( A ==> (B <=> C)) ==>   (A /\ B <=> A /\ C)`);
  DISCH_TAC;
  MATCH_MP_TAC (TAUT `( A ==> (B <=> C)) ==>   (A /\ B <=> A /\ C)`);
  DISCH_TAC;
  EQ_TAC;
  DISCH_TAC;
  USE 2 (REWRITE_RULE[closed]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  USE 3 (SPEC `(UNIONS U) DIFF (B:A->bool)`);
  DISCH_ALL_TAC;
  UND 3;
  ASM_SIMP_TAC[open_closed];
  ASM_REWRITE_TAC[DIFF_SUBSET];
  DISCH_TAC;
  UND 5;
  UND 3;
  REWRITE_TAC[INTER_COMM];
  ALL_TAC; (* co1 *)
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  USE 3 (SPEC `(UNIONS U) DIFF (B:A->bool)`);
  UND 3;
  ASM_SIMP_TAC[closed_open];
  REWRITE_TAC[DIFF_INTER];
  ASM_SIMP_TAC[SUB_IMP_INTER];
  TYPE_THEN `A SUBSET (UNIONS U INTER A)` SUBGOAL_TAC;
  USE 2 (REWRITE_RULE[closed]);
  AND 2;
  UND 3;
  ALL_TAC; (* co2 *)
  SET_TAC[SUBSET;INTER];
  MESON_TAC [SUBSET_TRANS];
  ]);;

  (* }}} *)


(* induced topology *)

let image_top = prove_by_refinement(
 `!(U:(A->bool)->bool) (f:(A->bool)->(B->bool)).
    ((topology_ U) /\ (EMPTY = f EMPTY) /\
    (!a b. (a IN U) /\ (b IN U) ==>
      (((f a) INTER (f b)) = f (a INTER b))) /\
    (!V. (V SUBSET U) ==> (UNIONS (IMAGE f V) =f (UNIONS V) )))
    ==> (topology_ (IMAGE f U))`,
  (* {{{ proof *)

 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3037:4:image_top:0", {miz|!(U:(A->bool)->bool) (f:(A->bool)->B->bool).
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) /\
    {} = (f:(A->bool)->B->bool) {} /\
    (!(a:A->bool) (b:A->bool).
         (a:A->bool) IN (U:(A->bool)->bool) /\
         (b:A->bool) IN (U:(A->bool)->bool)
         ==> (f:(A->bool)->B->bool) (a:A->bool) INTER
             (f:(A->bool)->B->bool) (b:A->bool) =
             (f:(A->bool)->B->bool) ((a:A->bool) INTER (b:A->bool))) /\
    (!(V:(A->bool)->bool).
         (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
         ==> (UNIONS:((B->bool)->bool)->B->bool)
             ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
              (f:(A->bool)->B->bool)
             (V:(A->bool)->bool)) =
             (f:(A->bool)->B->bool)
             ((UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool)))
    ==> (euclid'topology_:((B->bool)->bool)->bool)
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         (f:(A->bool)->B->bool)
        (U:(A->bool)->bool)) [1]
proof
  !(f:(A->bool)->B->bool) (U:(A->bool)->bool).
      (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
           (U:(A->bool)->bool) {} /\
           ((U:(A->bool)->bool) (A:A->bool) /\
            (U:(A->bool)->bool) (B:A->bool)
            ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
           ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
            ==> (U:(A->bool)->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (V:(A->bool)->bool))))
      ==> {} = (f:(A->bool)->B->bool) {}
      ==> (!(a:A->bool) (b:A->bool).
               (a:A->bool) IN (U:(A->bool)->bool) /\
               (b:A->bool) IN (U:(A->bool)->bool)
               ==> (f:(A->bool)->B->bool) (a:A->bool) INTER
                   (f:(A->bool)->B->bool) (b:A->bool) =
                   (f:(A->bool)->B->bool)
                   ((a:A->bool) INTER (b:A->bool)))
      ==> (!(V:(A->bool)->bool).
               (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
               ==> (UNIONS:((B->bool)->bool)->B->bool)
                   ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                   (V:(A->bool)->bool)) =
                   (f:(A->bool)->B->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (V:(A->bool)->bool)))
      ==> (!(A:B->bool) (B:B->bool) (V:(B->bool)->bool).
               (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
               (f:(A->bool)->B->bool)
               (U:(A->bool)->bool)
               {} /\
               ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                (A:B->bool) /\
                (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                (B:B->bool)
                ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                    (U:(A->bool)->bool)
                    ((A:B->bool) INTER (B:B->bool))) /\
               ((V:(B->bool)->bool) SUBSET
                (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                    (U:(A->bool)->bool)
                    ((UNIONS:((B->bool)->bool)->B->bool)
                    (V:(B->bool)->bool)))) [2]
  proof
    let f be (A->bool)->B->bool;
    let U be (A->bool)->bool;
    assume !(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
               (U:(A->bool)->bool) {} /\
               ((U:(A->bool)->bool) (A:A->bool) /\
                (U:(A->bool)->bool) (B:A->bool)
                ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
               ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                ==> (U:(A->bool)->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (V:(A->bool)->bool))) [3];
    assume {} = (f:(A->bool)->B->bool) {} [4];
    assume !(a:A->bool) (b:A->bool).
               (a:A->bool) IN (U:(A->bool)->bool) /\
               (b:A->bool) IN (U:(A->bool)->bool)
               ==> (f:(A->bool)->B->bool) (a:A->bool) INTER
                   (f:(A->bool)->B->bool) (b:A->bool) =
                   (f:(A->bool)->B->bool)
                   ((a:A->bool) INTER (b:A->bool)) [5];
    assume !(V:(A->bool)->bool).
               (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
               ==> (UNIONS:((B->bool)->bool)->B->bool)
                   ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                   (V:(A->bool)->bool)) =
                   (f:(A->bool)->B->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (V:(A->bool)->bool)) [6];
    !(A:B->bool) (B:B->bool) (V:(B->bool)->bool).
        (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
        (f:(A->bool)->B->bool)
        (U:(A->bool)->bool)
        {} /\
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         (f:(A->bool)->B->bool)
         (U:(A->bool)->bool)
         (A:B->bool) /\
         (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         (f:(A->bool)->B->bool)
         (U:(A->bool)->bool)
         (B:B->bool)
         ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             (f:(A->bool)->B->bool)
             (U:(A->bool)->bool)
             ((A:B->bool) INTER (B:B->bool))) /\
        ((V:(B->bool)->bool) SUBSET
         (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         (f:(A->bool)->B->bool)
         (U:(A->bool)->bool)
         ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
             (f:(A->bool)->B->bool)
             (U:(A->bool)->bool)
             ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool))) [7]
    proof
      let A B be B->bool;
      let V be (B->bool)->bool;
      ?(x:A->bool).
          (U:(A->bool)->bool) (x:A->bool) /\
          {} = (f:(A->bool)->B->bool) (x:A->bool) [8]
        by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC []),6,5,4,3;
      {(y:B->bool) | ?(x:A->bool).
                         (U:(A->bool)->bool) (x:A->bool) /\
                         (y:B->bool) =
                         (f:(A->bool)->B->bool) (x:A->bool)}
      {} [9]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,8;
      (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
      (f:(A->bool)->B->bool)
      (U:(A->bool)->bool)
      {} [10]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [IMAGE; IN]),6,5,4,3,9;
      (?(x:A->bool).
           (U:(A->bool)->bool) (x:A->bool) /\
           (A:B->bool) = (f:(A->bool)->B->bool) (x:A->bool))
      ==> (?(x:A->bool).
               (U:(A->bool)->bool) (x:A->bool) /\
               (B:B->bool) = (f:(A->bool)->B->bool) (x:A->bool))
      ==> (?(x:A->bool).
               (U:(A->bool)->bool) (x:A->bool) /\
               (A:B->bool) INTER (B:B->bool) =
               (f:(A->bool)->B->bool) (x:A->bool)) [11]
      proof
        assume ?(x:A->bool).
                   (U:(A->bool)->bool) (x:A->bool) /\
                   (A:B->bool) = (f:(A->bool)->B->bool) (x:A->bool) [12];
        assume ?(x:A->bool).
                   (U:(A->bool)->bool) (x:A->bool) /\
                   (B:B->bool) = (f:(A->bool)->B->bool) (x:A->bool) [13];
        !(x':A->bool) (x:A->bool).
            (U:(A->bool)->bool) (x':A->bool) /\
            (B:B->bool) = (f:(A->bool)->B->bool) (x':A->bool)
            ==> (U:(A->bool)->bool) (x:A->bool) /\
                (A:B->bool) = (f:(A->bool)->B->bool) (x:A->bool)
            ==> (?(x:A->bool).
                     (U:(A->bool)->bool) (x:A->bool) /\
                     (A:B->bool) INTER (B:B->bool) =
                     (f:(A->bool)->B->bool) (x:A->bool)) [14]
        proof
          let x' x be A->bool;
          assume (U:(A->bool)->bool) (x':A->bool) /\
                 (B:B->bool) = (f:(A->bool)->B->bool) (x':A->bool) [15];
          assume (U:(A->bool)->bool) (x:A->bool) /\
                 (A:B->bool) = (f:(A->bool)->B->bool) (x:A->bool) [16];
          (U:(A->bool)->bool) ((x:A->bool) INTER (x':A->bool)) /\
          (f:(A->bool)->B->bool) (x:A->bool) INTER
          (f:(A->bool)->B->bool) (x':A->bool) =
          (f:(A->bool)->B->bool) ((x:A->bool) INTER (x':A->bool)) [17]
            by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"; "Z-4"] (ASM_SIMP_TAC [IN]),6,5,4,3,16,15;
          ?(x'':A->bool).
              (U:(A->bool)->bool) (x'':A->bool) /\
              (f:(A->bool)->B->bool) (x:A->bool) INTER
              (f:(A->bool)->B->bool) (x':A->bool) =
              (f:(A->bool)->B->bool) (x'':A->bool) [18]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"; "Z-4"] 1 (EXISTS_TAC (parse_term "(x:A->bool) INTER x'")),6,5,4,3,16,15,17;
          ?(x:A->bool).
              (U:(A->bool)->bool) (x:A->bool) /\
              (A:B->bool) INTER (B:B->bool) =
              (f:(A->bool)->B->bool) (x:A->bool) [19]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"; "Z-4"] 1 (ASM_REWRITE_TAC []),6,5,4,3,16,15,18;
        qed
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (!EVERY_STEP_TAC),6,5,4,3,16,15,19;
        ?(x:A->bool).
            (U:(A->bool)->bool) (x:A->bool) /\
            (A:B->bool) INTER (B:B->bool) =
            (f:(A->bool)->B->bool) (x:A->bool) [20]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"; "Z-4"] 1 (REPEAT (UNDISCH_FIND_THEN (parse_term "(?)") CHOOSE_TAC)),6,5,4,3,13,12,14;
      qed
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"; "Z-4"] 1 (!EVERY_STEP_TAC),6,5,4,3,13,12,20;
      (?(x:A->bool).
           (U:(A->bool)->bool) (x:A->bool) /\
           (A:B->bool) = (f:(A->bool)->B->bool) (x:A->bool)) /\
      (?(x:A->bool).
           (U:(A->bool)->bool) (x:A->bool) /\
           (B:B->bool) = (f:(A->bool)->B->bool) (x:A->bool))
      ==> (?(x:A->bool).
               (U:(A->bool)->bool) (x:A->bool) /\
               (A:B->bool) INTER (B:B->bool) =
               (f:(A->bool)->B->bool) (x:A->bool)) [21]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_ALL_TAC),6,5,4,3,11;
      {(y:B->bool) | ?(x:A->bool).
                         (U:(A->bool)->bool) (x:A->bool) /\
                         (y:B->bool) =
                         (f:(A->bool)->B->bool) (x:A->bool)}
      (A:B->bool) /\
      {(y:B->bool) | ?(x:A->bool).
                         (U:(A->bool)->bool) (x:A->bool) /\
                         (y:B->bool) =
                         (f:(A->bool)->B->bool) (x:A->bool)}
      (B:B->bool)
      ==> {(y:B->bool) | ?(x:A->bool).
                             (U:(A->bool)->bool) (x:A->bool) /\
                             (y:B->bool) =
                             (f:(A->bool)->B->bool) (x:A->bool)}
          ((A:B->bool) INTER (B:B->bool)) [22]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [IN_ELIM_THM]),6,5,4,3,21;
      (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
      (f:(A->bool)->B->bool)
      (U:(A->bool)->bool)
      (A:B->bool) /\
      (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
      (f:(A->bool)->B->bool)
      (U:(A->bool)->bool)
      (B:B->bool)
      ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
          (f:(A->bool)->B->bool)
          (U:(A->bool)->bool)
          ((A:B->bool) INTER (B:B->bool)) [23]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [IMAGE; IN]),6,5,4,3,22;
      !(Z:(A->bool)->bool).
          (Z:(A->bool)->bool) SUBSET (U:(A->bool)->bool) /\
          (V:(B->bool)->bool) =
          (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
          (f:(A->bool)->B->bool)
          (Z:(A->bool)->bool)
          ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
              (f:(A->bool)->B->bool)
              (U:(A->bool)->bool)
              ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool)) [24]
      proof
        let Z be (A->bool)->bool;
        assume (Z:(A->bool)->bool) SUBSET (U:(A->bool)->bool) /\
               (V:(B->bool)->bool) =
               (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
               (f:(A->bool)->B->bool)
               (Z:(A->bool)->bool) [25];
        (UNIONS:((A->bool)->bool)->A->bool) (Z:(A->bool)->bool) IN
        (U:(A->bool)->bool) /\
        (f:(A->bool)->B->bool)
        ((UNIONS:((A->bool)->bool)->A->bool) (Z:(A->bool)->bool)) =
        (f:(A->bool)->B->bool)
        ((UNIONS:((A->bool)->bool)->A->bool) (Z:(A->bool)->bool)) [26]
          by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] (ASM_SIMP_TAC [IN]),6,5,4,3,25;
        ?(x:A->bool).
            (x:A->bool) IN (U:(A->bool)->bool) /\
            (f:(A->bool)->B->bool)
            ((UNIONS:((A->bool)->bool)->A->bool) (Z:(A->bool)->bool)) =
            (f:(A->bool)->B->bool) (x:A->bool) [27]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (EXISTS_TAC (parse_term "UNIONS (Z:(A->bool)->bool)")),6,5,4,3,25,26;
        (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
        (f:(A->bool)->B->bool)
        (U:(A->bool)->bool)
        ((f:(A->bool)->B->bool)
        ((UNIONS:((A->bool)->bool)->A->bool) (Z:(A->bool)->bool))) [28]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (REWRITE_TAC [IMAGE; IN_ELIM_THM]),6,5,4,3,25,27;
        (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
        (f:(A->bool)->B->bool)
        (U:(A->bool)->bool)
        ((UNIONS:((B->bool)->bool)->B->bool)
        ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
         (f:(A->bool)->B->bool)
        (Z:(A->bool)->bool))) [29]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (ASM_SIMP_TAC []),6,5,4,3,25,28;
        (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
        (f:(A->bool)->B->bool)
        (U:(A->bool)->bool)
        ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool)) [30]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (ASM_REWRITE_TAC []),6,5,4,3,25,29;
      qed
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),6,5,4,3,25,30;
      (?(Z:(A->bool)->bool).
           (Z:(A->bool)->bool) SUBSET (U:(A->bool)->bool) /\
           (V:(B->bool)->bool) =
           (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           (f:(A->bool)->B->bool)
           (Z:(A->bool)->bool))
      ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
          (f:(A->bool)->B->bool)
          (U:(A->bool)->bool)
          ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool)) [31]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN CHOOSE_TAC),6,5,4,3,24;
      (V:(B->bool)->bool) SUBSET
      (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
      (f:(A->bool)->B->bool)
      (U:(A->bool)->bool)
      ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
          (f:(A->bool)->B->bool)
          (U:(A->bool)->bool)
          ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool)) [32]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN (fun t -> MP_TAC (MATCH_MP SUBSET_PREIMAGE t))),6,5,4,3,31;
      ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       (A:B->bool) /\
       (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       (B:B->bool)
       ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           (f:(A->bool)->B->bool)
           (U:(A->bool)->bool)
           ((A:B->bool) INTER (B:B->bool))) /\
      ((V:(B->bool)->bool) SUBSET
       (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           (f:(A->bool)->B->bool)
           (U:(A->bool)->bool)
           ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool))) [33]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CONJ_TAC),6,5,4,3,23,32;
      (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
      (f:(A->bool)->B->bool)
      (U:(A->bool)->bool)
      {} /\
      ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       (A:B->bool) /\
       (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       (B:B->bool)
       ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           (f:(A->bool)->B->bool)
           (U:(A->bool)->bool)
           ((A:B->bool) INTER (B:B->bool))) /\
      ((V:(B->bool)->bool) SUBSET
       (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
       (f:(A->bool)->B->bool)
       (U:(A->bool)->bool)
       ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
           (f:(A->bool)->B->bool)
           (U:(A->bool)->bool)
           ((UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool))) [34]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CONJ_TAC),6,5,4,3,10,33;
    qed
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,3,34;
  qed
    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,3,7;
  !(U:(A->bool)->bool) (f:(A->bool)->B->bool).
      (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
           (U:(A->bool)->bool) {} /\
           ((U:(A->bool)->bool) (A:A->bool) /\
            (U:(A->bool)->bool) (B:A->bool)
            ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
           ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
            ==> (U:(A->bool)->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (V:(A->bool)->bool)))) /\
      {} = (f:(A->bool)->B->bool) {} /\
      (!(a:A->bool) (b:A->bool).
           (a:A->bool) IN (U:(A->bool)->bool) /\
           (b:A->bool) IN (U:(A->bool)->bool)
           ==> (f:(A->bool)->B->bool) (a:A->bool) INTER
               (f:(A->bool)->B->bool) (b:A->bool) =
               (f:(A->bool)->B->bool) ((a:A->bool) INTER (b:A->bool))) /\
      (!(V:(A->bool)->bool).
           (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
           ==> (UNIONS:((B->bool)->bool)->B->bool)
               ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
               (V:(A->bool)->bool)) =
               (f:(A->bool)->B->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (V:(A->bool)->bool)))
      ==> (!(A:B->bool) (B:B->bool) (V:(B->bool)->bool).
               (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
               (f:(A->bool)->B->bool)
               (U:(A->bool)->bool)
               {} /\
               ((IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                (A:B->bool) /\
                (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                (B:B->bool)
                ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                    (U:(A->bool)->bool)
                    ((A:B->bool) INTER (B:B->bool))) /\
               ((V:(B->bool)->bool) SUBSET
                (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                (f:(A->bool)->B->bool)
                (U:(A->bool)->bool)
                ==> (IMAGE:((A->bool)->B->bool)->((A->bool)->bool)->(B->bool)->bool)
                    (f:(A->bool)->B->bool)
                    (U:(A->bool)->bool)
                    ((UNIONS:((B->bool)->bool)->B->bool)
                    (V:(B->bool)->bool)))) [35]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [topology]),35;
|miz}))]);;

(* }}} *)

let induced_top_support = prove_by_refinement(
 `!U (C:A->bool). (UNIONS (induced_top U C) = ((UNIONS U) INTER C))`,
  (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3073:4:induced_top_support:0", {miz|!(U:(A->bool)->bool) C. (UNIONS (induced_top U C) = UNIONS U INTER C)
proof
  forall (U :(A->bool)->bool) C.
      UNIONS (induced_top (U :(A->bool)->bool) C) =
      UNIONS (IMAGE ((INTER) C) (U :(A->bool)->bool)) [sufficient]
  proof
    let U be (A->bool)->bool;
    let C be A->bool;
    forall x. x INTER C = C INTER x [sufficient7] by SET_TAC [];
    forall x. (\B. B INTER C) x = C INTER x [sufficient6] by BETA_TAC, sufficient7;
    (\B. B INTER C) = (INTER) C [sufficient5] by MATCH_MP_TAC EQ_EXT, sufficient6;
    IMAGE (\B. B INTER C) = IMAGE ((INTER) C) [sufficient4] by AP_TERM_TAC, sufficient5;
    IMAGE (\B. B INTER C) U = IMAGE ((INTER) C) U [sufficient3] by AP_THM_TAC, sufficient4;
    induced_top U C = IMAGE ((INTER) C) U [sufficient2] by REWRITE_TAC [induced_top], sufficient3;
  qed by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [UNIONS_INTER], sufficient;
|miz}))]);;
(* }}} *)

let induced_top_top = prove_by_refinement(
  `!U (C:A->bool). (topology_ U) ==> (topology_ (induced_top U C))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3088:4:induced_top_top:0", {miz|!(U:(A->bool)->bool) (C:A->bool).
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
    ==> (euclid'topology_:((A->bool)->bool)->bool)
        ((euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
         (U:(A->bool)->bool)
        (C:A->bool)) [1]
proof
  let U be (A->bool)->bool;
  let C be A->bool;
  (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
  ==> (euclid'topology_:((A->bool)->bool)->bool)
      ((euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
       (U:(A->bool)->bool)
      (C:A->bool)) [2]
  proof
    assume (euclid'topology_:((A->bool)->bool)->bool)
           (U:(A->bool)->bool) [3];
    {} = {} INTER (C:A->bool) [4]
      by MIZ3_HOL_CONTEXT ["Z-0"] (SET_TAC []),3;
    !(a:A->bool) (b:A->bool).
        (a:A->bool) IN (U:(A->bool)->bool) /\
        (b:A->bool) IN (U:(A->bool)->bool)
        ==> ((a:A->bool) INTER (C:A->bool)) INTER
            (b:A->bool) INTER
            (C:A->bool) =
            ((a:A->bool) INTER (b:A->bool)) INTER (C:A->bool) [5]
      by MIZ3_HOL_CONTEXT ["Z-0"] (SET_TAC []),3;
    !(V:(A->bool)->bool).
        (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
        ==> (UNIONS:((A->bool)->bool)->A->bool)
            ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
            (V:(A->bool)->bool)) =
            (UNIONS:((A->bool)->bool)->A->bool)
            ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (((INTER):(A->bool)->(A->bool)->A->bool) (C:A->bool))
            (V:(A->bool)->bool)) [6]
    proof
      let V be (A->bool)->bool;
      assume (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool) [7];
      !(x:A->bool).
          (x:A->bool) INTER (C:A->bool) = (C:A->bool) INTER (x:A->bool) [8]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (SET_TAC []),3,7;
      !(x:A->bool).
          (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) (x:A->bool) =
          (C:A->bool) INTER (x:A->bool) [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (BETA_TAC)),3,7,8;
      (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) =
      ((INTER):(A->bool)->(A->bool)->A->bool) (C:A->bool) [10]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (MATCH_MP_TAC EQ_EXT),3,7,9;
      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
      (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) =
      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
      (((INTER):(A->bool)->(A->bool)->A->bool) (C:A->bool)) [11]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (AP_TERM_TAC),3,7,10;
      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
      (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
      (V:(A->bool)->bool) =
      (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
      (((INTER):(A->bool)->(A->bool)->A->bool) (C:A->bool))
      (V:(A->bool)->bool) [12]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (AP_THM_TAC),3,7,11;
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
       (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
      (V:(A->bool)->bool)) =
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
       (((INTER):(A->bool)->(A->bool)->A->bool) (C:A->bool))
      (V:(A->bool)->bool)) [13]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (AP_TERM_TAC),3,7,12;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),3,7,13;
    !(V:(A->bool)->bool).
        (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
        ==> (UNIONS:((A->bool)->bool)->A->bool)
            ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
            (V:(A->bool)->bool)) =
            (UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) INTER
            (C:A->bool) [14]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [UNIONS_INTER]),3,6;
    (!(a:A->bool) (b:A->bool).
         (a:A->bool) IN (U:(A->bool)->bool) /\
         (b:A->bool) IN (U:(A->bool)->bool)
         ==> ((a:A->bool) INTER (C:A->bool)) INTER
             (b:A->bool) INTER
             (C:A->bool) =
             ((a:A->bool) INTER (b:A->bool)) INTER (C:A->bool)) /\
    (!(V:(A->bool)->bool).
         (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
         ==> (UNIONS:((A->bool)->bool)->A->bool)
             ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
             (V:(A->bool)->bool)) =
             (UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) INTER
             (C:A->bool)) [15]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (CONJ_TAC),3,5,14;
    {} = {} INTER (C:A->bool) /\
    (!(a:A->bool) (b:A->bool).
         (a:A->bool) IN (U:(A->bool)->bool) /\
         (b:A->bool) IN (U:(A->bool)->bool)
         ==> ((a:A->bool) INTER (C:A->bool)) INTER
             (b:A->bool) INTER
             (C:A->bool) =
             ((a:A->bool) INTER (b:A->bool)) INTER (C:A->bool)) /\
    (!(V:(A->bool)->bool).
         (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
         ==> (UNIONS:((A->bool)->bool)->A->bool)
             ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
             (V:(A->bool)->bool)) =
             (UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool) INTER
             (C:A->bool)) [16]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (CONJ_TAC),3,4,15;
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) /\
    {} = (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) {} /\
    (!(a:A->bool) (b:A->bool).
         (a:A->bool) IN (U:(A->bool)->bool) /\
         (b:A->bool) IN (U:(A->bool)->bool)
         ==> (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) (a:A->bool) INTER
             (\(B:A->bool). (B:A->bool) INTER (C:A->bool)) (b:A->bool) =
             (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
             ((a:A->bool) INTER (b:A->bool))) /\
    (!(V:(A->bool)->bool).
         (V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
         ==> (UNIONS:((A->bool)->bool)->A->bool)
             ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
             (V:(A->bool)->bool)) =
             (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
             ((UNIONS:((A->bool)->bool)->A->bool) (V:(A->bool)->bool))) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_REWRITE_TAC [])),3,16;
    (euclid'topology_:((A->bool)->bool)->bool)
    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
     (\(B:A->bool). (B:A->bool) INTER (C:A->bool))
    (U:(A->bool)->bool)) [18]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (MATCH_MP_TAC image_top),3,17;
    (euclid'topology_:((A->bool)->bool)->bool)
    ((euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
     (U:(A->bool)->bool)
    (C:A->bool)) [19]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [induced_top]),3,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),2;
|miz}))]);;
(* }}} *)

let induced_top_open = prove_by_refinement(
 `!U (C:A->bool) A. (topology_ U) ==> (induced_top U C A =
     (?B. (U B) /\ ((B INTER C) = A)))`,
  (* {{{ proof *)
 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3111:4:induced_top_open:0", {miz|!(U:(A->bool)->bool) C A. (topology_ U
==> (induced_top U C A <=> (exists B. U B /\ B INTER C = A)))
proof
  let U be (A->bool)->bool;
  let C A be A->bool;
  assume topology_ U [hyp];
  (exists x. x IN U /\ A = x INTER C) <=>
  (exists B. U B /\ B INTER C = A) [sufficient2] by MESON_TAC [IN], hyp;
  {y | exists x. x IN U /\ y = x INTER C} A <=>
  (exists B. U B /\ B INTER C = A) [sufficient] by REWRITE_TAC [IN_ELIM_THM], sufficient2;
qed by REWRITE_TAC [induced_top; IMAGE], sufficient;
|miz}))]);;
(* }}} *)

let induced_trans = prove_by_refinement(
  `! U (A:A->bool) B. (topology_ U) /\ U A /\ (induced_top U A B) ==>
    (U B)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3123:4:induced_trans:0", {miz|!(U:(A->bool)->bool) (A:A->bool) (B:A->bool).
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) /\
    (U:(A->bool)->bool) (A:A->bool) /\
    (euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
    (U:(A->bool)->bool)
    (A:A->bool)
    (B:A->bool)
    ==> (U:(A->bool)->bool) (B:A->bool) [1]
proof
  !(A:A->bool) (B:A->bool) (U:(A->bool)->bool).
      (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
      ==> (U:(A->bool)->bool) (A:A->bool)
      ==> (?(x:A->bool).
               (U:(A->bool)->bool) (x:A->bool) /\
               (B:A->bool) = (x:A->bool) INTER (A:A->bool))
      ==> (U:(A->bool)->bool) (B:A->bool) [2]
  proof
    let A B be A->bool;
    let U be (A->bool)->bool;
    assume (euclid'topology_:((A->bool)->bool)->bool)
           (U:(A->bool)->bool) [3];
    assume (U:(A->bool)->bool) (A:A->bool) [4];
    assume ?(x:A->bool).
               (U:(A->bool)->bool) (x:A->bool) /\
               (B:A->bool) = (x:A->bool) INTER (A:A->bool) [5];
    !(x:A->bool).
        (U:(A->bool)->bool) (x:A->bool) /\
        (B:A->bool) = (x:A->bool) INTER (A:A->bool)
        ==> (U:(A->bool)->bool) (B:A->bool) [6]
    proof
      let x be A->bool;
      assume (U:(A->bool)->bool) (x:A->bool) /\
             (B:A->bool) = (x:A->bool) INTER (A:A->bool) [7];
      (U:(A->bool)->bool) (B:A->bool) [8]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC [top_inter]),4,3,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,7,8;
    (U:(A->bool)->bool) (B:A->bool) [9]
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (CHO 2),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,3,9;
  !(U:(A->bool)->bool) (A:A->bool) (B:A->bool).
      (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) /\
      (U:(A->bool)->bool) (A:A->bool) /\
      (?(x:A->bool).
           (U:(A->bool)->bool) (x:A->bool) /\
           (B:A->bool) = (x:A->bool) INTER (A:A->bool))
      ==> (U:(A->bool)->bool) (B:A->bool) [10]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [induced_top; IMAGE; IN; IN_ELIM_THM']),10;
|miz}))]);;
  (* }}} *)

let induced_top_unions = prove_by_refinement(
  `!(U:(A->bool)->bool). (topology_ U) ==>
        ((induced_top U (UNIONS U)) = U)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3135:4:induced_top_unions:0", {miz|!(U:(A->bool)->bool).
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
    ==> (euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
        (U:(A->bool)->bool)
        ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)) =
        (U:(A->bool)->bool) [1]
proof
  let U be (A->bool)->bool;
  assume (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool) [2];
  !(x:A->bool).
      (euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
      (U:(A->bool)->bool)
      ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
      (x:A->bool) =
      (U:(A->bool)->bool) (x:A->bool) [3]
  proof
    let x be A->bool;
    (?(B:A->bool).
         (U:(A->bool)->bool) (B:A->bool) /\
         (B:A->bool) INTER
         (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
         (x:A->bool))
    ==> (U:(A->bool)->bool) (x:A->bool) [4]
    proof
      assume ?(B:A->bool).
             (U:(A->bool)->bool) (B:A->bool) /\
             (B:A->bool) INTER
             (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
             (x:A->bool) [5];
      !(B:A->bool).
          (U:(A->bool)->bool) (B:A->bool) /\
          (B:A->bool) INTER
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
          (x:A->bool)
          ==> (U:(A->bool)->bool) (x:A->bool) [6]
      proof
        let B be A->bool;
        assume (U:(A->bool)->bool) (B:A->bool) /\
               (B:A->bool) INTER
               (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
               (x:A->bool) [7];
        (!(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
             (U:(A->bool)->bool) {} /\
             ((U:(A->bool)->bool) (A:A->bool) /\
              (U:(A->bool)->bool) (B:A->bool)
              ==> (U:(A->bool)->bool) ((A:A->bool) INTER (B:A->bool))) /\
             ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
              ==> (U:(A->bool)->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (V:(A->bool)->bool))))
        ==> (U:(A->bool)->bool) (x:A->bool) [8]
        proof
          assume !(A:A->bool) (B:A->bool) (V:(A->bool)->bool).
                     (U:(A->bool)->bool) {} /\
                     ((U:(A->bool)->bool) (A:A->bool) /\
                      (U:(A->bool)->bool) (B:A->bool)
                      ==> (U:(A->bool)->bool)
                          ((A:A->bool) INTER (B:A->bool))) /\
                     ((V:(A->bool)->bool) SUBSET (U:(A->bool)->bool)
                      ==> (U:(A->bool)->bool)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          (V:(A->bool)->bool))) [9];
          (B:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) [10]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [sub_union]),7,9;
          (B:A->bool) INTER
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
          (B:A->bool)
          ==> (U:(A->bool)->bool) (x:A->bool) [11]
          proof
            assume (B:A->bool) INTER
                   (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
                   (B:A->bool) [12];
            (U:(A->bool)->bool) (x:A->bool) [13]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"] (ASM_MESON_TAC []),7,9,12;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),7,9,12,13;
          (B:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)
          ==> (U:(A->bool)->bool) (x:A->bool) [14]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [SUBSET_INTER_ABSORPTION]),7,9,11;
          (U:(A->bool)->bool) (x:A->bool) [15]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (TYPE_THEN (parse_term "B SUBSET (UNIONS U)") SUBGOAL_TAC),7,9,10,14;
        qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),7,9,15;
        (U:(A->bool)->bool) (x:A->bool) [16]
          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 0 (REWRITE_RULE [topology])),2,7,8;
      qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,7,16;
      (U:(A->bool)->bool) (x:A->bool) [17]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (CHO 1),2,5,6;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),2,5,17;
    (U:(A->bool)->bool) (x:A->bool)
    ==> (?(B:A->bool).
             (U:(A->bool)->bool) (B:A->bool) /\
             (B:A->bool) INTER
             (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
             (x:A->bool)) [18]
    proof
      assume (U:(A->bool)->bool) (x:A->bool) [19];
      (x:A->bool) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) [20]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (ASM_MESON_TAC [sub_union]),2,19;
      (x:A->bool) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)
      ==> (x:A->bool) INTER
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
          (x:A->bool) [21]
        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-1"] (REWRITE_TAC [SUBSET_INTER_ABSORPTION]),2,19;
      (x:A->bool) INTER
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
      (x:A->bool) [22]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 2 (TYPE_THEN (parse_term "x SUBSET (UNIONS U)") SUBGOAL_TAC),2,19,20,21;
      (U:(A->bool)->bool) (x:A->bool) /\
      (x:A->bool) INTER
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
      (x:A->bool) [23]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_REWRITE_TAC []),2,19,22;
      ?(B:A->bool).
          (U:(A->bool)->bool) (B:A->bool) /\
          (B:A->bool) INTER
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
          (x:A->bool) [24]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (TYPE_THEN (parse_term "x") EXISTS_TAC),2,19,23;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,19,24;
    (?(B:A->bool).
         (U:(A->bool)->bool) (B:A->bool) /\
         (B:A->bool) INTER
         (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) =
         (x:A->bool)) =
    (U:(A->bool)->bool) (x:A->bool) [25]
      by MIZ3_HOL_BRANCHES ["Z-0"] 2 (EQ_TAC),2,4,18;
    (euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
    (U:(A->bool)->bool)
    ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
    (x:A->bool) =
    (U:(A->bool)->bool) (x:A->bool) [26]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASM_SIMP_TAC [induced_top_open]),2,25;
  qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,26;
  (euclid'induced_top:((A->bool)->bool)->(A->bool)->(A->bool)->bool)
  (U:(A->bool)->bool)
  ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)) =
  (U:(A->bool)->bool) [27]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (IMATCH_MP_TAC EQ_EXT),2,3;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,27;
|miz}))]);;

  (* }}} *)

(* induced metric *)

let gen = euclid_def `gen (X:(A->bool)->bool)
  = {A | ?Y. (Y SUBSET X) /\ (A = UNIONS Y)}`;;

let top_of_metric_gen = prove_by_refinement(
  `!(X:(A)->bool) d. gen (open_balls(X,d))= (top_of_metric(X,d))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3169:4:top_of_metric_gen:0", {miz|!(X:A->bool) d. (gen (open_balls (X,d)) = top_of_metric (X,d)) by REWRITE_TAC [gen; top_of_metric];
|miz}))]);;
(* }}} *)

let gen_subset = prove_by_refinement(
  `!U (V:(A->bool)->bool).  (U SUBSET V) /\
     (!A. (A IN V) ==> (?Y. (Y SUBSET U) /\ (A = UNIONS Y)))
    ==> (gen U = (gen V))`,
(* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[EXTENSION];
  GEN_TAC THEN EQ_TAC;
  REWRITE_TAC[IN_ELIM_THM;gen];
  DISCH_THEN CHOOSE_TAC;
  ASM_MESON_TAC[SUBSET_TRANS];
  REWRITE_TAC[IN_ELIM_THM;gen];
  DISCH_THEN CHOOSE_TAC;
  UNDISCH_FIND_THEN `(?)` (fun t-> MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM]t));
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `UNIONS (IMAGE (Y':(A->bool)->((A->bool)->bool)) (Y:(A->bool)->bool))`;
  CONJ_TAC;
  MATCH_MP_TAC UNIONS_SUBSET;
  REWRITE_TAC[IN_IMAGE];
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  ASM_MESON_TAC[IN;SUBSET];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[UNIONS_IMAGE_UNIONS];
  AP_TERM_TAC;
  REWRITE_TAC[GSYM IMAGE_o];
  REWRITE_TAC[EXTENSION];
  X_GEN_TAC `A:(A->bool)`;
  REWRITE_TAC[IN_IMAGE;o_THM];
  ASM_MESON_TAC[SUBSET;IN];
  ]);;
(* }}} *)

let gen_subspace = prove_by_refinement(
  `!(X:A->bool) Y d. (Y SUBSET X) /\ (metric_space(X,d)) ==>
     (induced_top (top_of_metric(X,d)) Y =
         gen (induced_top (open_balls(X,d)) Y))`,
(* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[induced_top];
  REWRITE_TAC[EXTENSION];
  X_GEN_TAC `B:A->bool`;
  REWRITE_TAC[IN_IMAGE];
  EQ_TAC;
  DISCH_THEN (X_CHOOSE_TAC `C:A->bool`);
  FIRST_ASSUM MP_TAC;
  REWRITE_TAC[top_of_metric];
  REWRITE_TAC[IN_ELIM_THM];
  DISCH_ALL_TAC;
  UNDISCH_FIND_TAC `(?)`;
  DISCH_THEN (CHOOSE_TAC);
  UNDISCH_FIND_TAC `(INTER)`;
  ASM_REWRITE_TAC[UNIONS_INTER];
  REWRITE_TAC[gen;IN_ELIM_THM];
  EXISTS_TAC `IMAGE ((INTER) Y) (F':(A->bool)->bool)`;
  CONJ_TAC;
  REWRITE_TAC[INTER_THM];
  MATCH_MP_TAC IMAGE_SUBSET;
  ASM_REWRITE_TAC[];
  REFL_TAC;
  REWRITE_TAC[gen;IN_ELIM_THM];
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  DISCH_ALL_TAC;
  IMP_RES_THEN MP_TAC SUBSET_PREIMAGE;
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `UNIONS (Z:(A->bool)->bool)`;
  CONJ_TAC;
  REWRITE_TAC[UNIONS_INTER];
  UNDISCH_FIND_THEN `(UNIONS)` (fun t -> REWRITE_TAC[t]);
  AP_TERM_TAC;
  UNDISCH_FIND_TAC `(SUBSET)`;
  REWRITE_TAC[INTER_THM];
  ASM_MESON_TAC[];
  REWRITE_TAC[top_of_metric;IN_ELIM_THM];
  ASM_MESON_TAC[];
  ]);;
(* }}} *)

let gen_induced = prove_by_refinement(
 `!(X:A->bool) Y d. (Y SUBSET X) /\ (metric_space (X,d)) ==>
    (gen (open_balls(Y,d)) = gen (induced_top (open_balls(X,d)) Y))`,
(* {{{ proof *)
 [
 DISCH_ALL_TAC;
 MATCH_MP_TAC gen_subset;
 CONJ_TAC;
 REWRITE_TAC[induced_top;SUBSET;open_balls];
 REWRITE_TAC [IN_IMAGE];
 X_GEN_TAC `A:(A->bool)`;
 REWRITE_TAC[IN_ELIM_THM];
 REPEAT (DISCH_THEN (CHOOSE_THEN MP_TAC));
 DISCH_TAC;
 ASM_REWRITE_TAC[];
 ASM_CASES_TAC `(Y:A->bool) (x:A)`;
 CONV_TAC (relabel_bound_conv);
 EXISTS_TAC `open_ball (X,d) (x:A) r`;
 CONJ_TAC;
 MATCH_MP_TAC open_ball_intersect;
 ASM_MESON_TAC[IN];
 MESON_TAC[];
 EXISTS_TAC `open_ball (X,d) (x:A) (--. (&.1))`;
 CONJ_TAC;
 ASM_MESON_TAC[IN;INTER_EMPTY;open_ball_empty;open_ball_neg_radius;REAL_ARITH `(--.(&.1) <. (&.0))`];
 MESON_TAC[];  (* end of first half *)
 REWRITE_TAC[induced_top;IN_IMAGE];
 GEN_TAC;
 DISCH_THEN (CHOOSE_THEN MP_TAC);
 NAME_CONFLICT_TAC;
 REWRITE_TAC[IN;open_balls];
 REWRITE_TAC[IN_ELIM_THM'];
 NAME_CONFLICT_TAC;
 DISCH_ALL_TAC;
 ASM_REWRITE_TAC[];
 FIRST_ASSUM (CHOOSE_THEN ASSUME_TAC);
 FIRST_ASSUM (CHOOSE_THEN ASSUME_TAC);
 SUBGOAL_TAC `!(a:A). (a IN x INTER Y) ==> (?s. ((&.0) <. s) /\ open_ball(Y,d) a s SUBSET (x INTER Y))`;
 DISCH_ALL_TAC;
 TYPEL_THEN [`X`;`d`;`a`;`x'`;`r`] (fun t -> (CLEAN_ASSUME_TAC (ISPECL t open_ball_center)));
 SUBGOAL_TAC `(a:A) IN open_ball(X,d) x' r`;
 ASM_MESON_TAC[IN_INTER];
 DISCH_THEN (fun t -> ANTE_RES_THEN (MP_TAC) t);
 DISCH_THEN (CHOOSE_TAC);
 EXISTS_TAC `r':real`;
 ASM_REWRITE_TAC[SUBSET_INTER;open_ball_subset];
 ASM_MESON_TAC[open_ball_subspace;SUBSET_TRANS];
 DISCH_THEN (fun t -> MP_TAC (REWRITE_RULE[RIGHT_IMP_EXISTS_THM;SKOLEM_THM] t));
 DISCH_THEN CHOOSE_TAC;
 EXISTS_TAC `IMAGE (\t. open_ball(Y,d) t (s t) ) ((x:A->bool) INTER Y)`;
 REWRITE_TAC[SUBSET_INTER];
 CONJ_TAC;
 REWRITE_TAC[SUBSET;IN_ELIM_THM'];
 REWRITE_TAC[IN_IMAGE];
 GEN_TAC;
 MESON_TAC[];
 MATCH_MP_TAC SUBSET_ANTISYM;
 CONJ_TAC;
 REWRITE_TAC[SUBSET];
 GEN_TAC;
 REWRITE_TAC[IN_UNIONS];
 DISCH_TAC;
 EXISTS_TAC `open_ball (Y,d) (x'':A) (s x'')`;
 REWRITE_TAC[IN_IMAGE];
 CONJ_TAC;
 NAME_CONFLICT_TAC;
 EXISTS_TAC `x'':A`;
 ASM_REWRITE_TAC[];
 MATCH_MP_TAC open_ball_nonempty;
 ASM_SIMP_TAC[metric_subspace];
 ASM_MESON_TAC[IN_INTER;IN;metric_subspace];
 MATCH_MP_TAC UNIONS_SUBSET;
 GEN_TAC;
 REWRITE_TAC[IN_IMAGE];
 DISCH_THEN CHOOSE_TAC;
 ASM_MESON_TAC[];
 ]);;
(* }}} *)

let top_of_metric_induced = prove_by_refinement(
  `!(X:A->bool) Y d. (Y SUBSET X) /\ (metric_space(X,d)) ==>
    (induced_top (top_of_metric(X,d)) Y = (top_of_metric(Y,d)))`,
(* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3336:4:top_of_metric_induced:0", {miz|!(X:A->bool) Y d. (Y SUBSET X /\ metric_space (X,d)
==> induced_top (top_of_metric (X,d)) Y = top_of_metric (Y,d))
proof
  forall X (Y :A->bool) d.
      (Y :A->bool) SUBSET X /\ metric_space (X,d)
      ==> gen (induced_top (open_balls (X,d)) (Y :A->bool)) =
          top_of_metric ((Y :A->bool),d) [sufficient]
  proof
    let X Y be A->bool;
    let d be A->A->real;
    Y SUBSET X /\ metric_space (X,d)
    ==> gen (induced_top (open_balls (X,d)) Y) = gen (open_balls (Y,d)) [sufficient2] by MESON_TAC [gen_induced];
  qed by REWRITE_TAC [GSYM top_of_metric_gen], sufficient2;
qed by SIMP_TAC [gen_subspace], sufficient;
|miz}))]);;
(* }}} *)

(* ------------------------------------------------------------------ *)
(* Continuity *)
(* ------------------------------------------------------------------ *)


let continuous = euclid_def `continuous (f:A->B) U V <=> !v.
  (v IN V) ==> (preimage (UNIONS U) f v) IN U`;;

let metric_continuous_pt = euclid_def
  `metric_continuous_pt (f:A->B) (X,dX) ((Y:B->bool),dY) x =
  !epsilon. ?delta. (((&.0) < epsilon) ==> ((&.0) <. delta) /\
    (!y. ((x IN X) /\ (y IN X) /\ (dX x y) <. delta) ==>
     (dY (f x) (f y) <. epsilon)))`;;

let metric_continuous = euclid_def
  `metric_continuous (f:A->B) (X,dX) (Y,dY) <=> !x.
    metric_continuous_pt f (X,dX) (Y,dY) x`;;

let metric_continuous_pt_domain = prove_by_refinement(`!f X dX Y dY x .
   ~(x IN X) ==> (metric_continuous_pt (f:A->B) (X,dX) (Y,dY) x)`,
  (* {{{ proof *)

 [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3366:4:metric_continuous_pt_domain:0", {miz|!(f:A->B) X dX Y dY x. (~(x IN X) ==> metric_continuous_pt f (X,dX) (Y,dY) x)
proof
  forall f X dX (dY :B->B->real) (x :A).
      ~((x :A) IN X)
      ==> (forall epsilon.
               exists delta.
                   &0 < epsilon
                   ==> &0 < delta /\
                       (forall y.
                            (x :A) IN X /\ y IN X /\ dX (x :A) y < delta
                            ==> (dY :B->B->real) (f (x :A)) (f y) <
                                epsilon)) [sufficient] by MESON_TAC [];
qed by REWRITE_TAC [metric_continuous_pt], sufficient;
|miz}))]);;

 (* }}} *)

let metric_continuous_continuous = prove_by_refinement(
  `!f X Y dX dY. (IMAGE f X SUBSET Y) /\ (metric_space(X,dX)) /\ (metric_space(Y,dY))
    ==>
   (continuous (f:A->B) (top_of_metric(X,dX)) (top_of_metric(Y,dY))
   <=> (metric_continuous f (X,dX) (Y,dY)))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  EQ_TAC;
  REWRITE_TAC[continuous;metric_continuous];
  DISCH_TAC;
  GEN_TAC;
  ASM_CASES_TAC `(x:A) IN X` THENL[ALL_TAC;ASM_SIMP_TAC[metric_continuous_pt_domain]];
  REWRITE_TAC[metric_continuous_pt];
  GEN_TAC;
  SUBGOAL_TAC `(open_ball (Y,dY) ((f:A->B) x) epsilon) IN (top_of_metric(Y,dY))`;
  MATCH_MP_TAC (prove_by_refinement(`!(x:A) B. (?A. (x IN A /\ A SUBSET B)) ==> (x IN B)`,[SET_TAC[]]));
  EXISTS_TAC `open_balls((Y:B->bool),dY)`;
  REWRITE_TAC[top_of_metric_open_balls];
  REWRITE_TAC[open_balls;IN_ELIM_THM'];
  MESON_TAC[];
  DISCH_THEN (ANTE_RES_THEN ASSUME_TAC);
  REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM];
  DISCH_TAC;
  SUBGOAL_TAC `(x:A) IN preimage (UNIONS (top_of_metric (X,dX))) f (open_ball (Y,dY) ((f:A->B) x) epsilon)`;
  REWRITE_TAC[in_preimage];
  SUBGOAL_TAC `(Y:B->bool) ((f:A->B) x )`;
  UNDISCH_FIND_TAC `IMAGE`;
  UNDISCH_TAC `(x:A) IN X`;
  REWRITE_TAC[SUBSET;IMAGE];
  REWRITE_TAC[IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN];
  MESON_TAC[];
  ASM_MESON_TAC[top_of_metric_unions;open_ball_nonempty];
  ABBREV_TAC `B = preimage (UNIONS (top_of_metric (X,dX))) (f:A->B) (open_ball (Y,dY) (f x) epsilon)`;
  DISCH_TAC;
  SUBGOAL_TAC `?r. (&.0 <. r) /\ (open_ball(X,dX) (x:A) r SUBSET B)`;
  ASSUME_TAC top_of_metric_nbd;
  ASM_MESON_TAC[IN];
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `r:real`;
  ASM_REWRITE_TAC[];
  GEN_TAC;
  DISCH_ALL_TAC;
  SUBGOAL_TAC `y:A IN B`;
  MATCH_MP_TAC (prove_by_refinement(`!(x:A) B. (?A. (x IN A /\ A SUBSET B)) ==> (x IN B)`,[SET_TAC[]]));
  EXISTS_TAC `open_ball(X,dX) (x:A) r`;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  ASM_MESON_TAC[IN];
  UNDISCH_FIND_TAC `preimage`;
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  REWRITE_TAC[in_preimage];
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  MESON_TAC[]; (* first half done *)
  REWRITE_TAC[metric_continuous];
  DISCH_TAC;
  REWRITE_TAC[continuous];
  GEN_TAC;
  DISCH_TAC;
  REWRITE_TAC[IN];
  ASM_SIMP_TAC[top_of_metric_nbd];
  ASM_SIMP_TAC[GSYM top_of_metric_unions];
  CONJ_TAC;
  REWRITE_TAC[SUBSET;in_preimage];
  MESON_TAC[];
  GEN_TAC;
  DISCH_THEN (fun t -> ASSUME_TAC t THEN (MP_TAC (REWRITE_RULE[in_preimage] t)));
  DISCH_ALL_TAC;
  SUBGOAL_TAC `?eps. (&.0 <. eps) /\ (open_ball(Y,dY) ((f:A->B) a) eps SUBSET v)`;
  UNDISCH_FIND_TAC `v IN top_of_metric (Y,dY)`;
  REWRITE_TAC[IN];
  ASM_SIMP_TAC[top_of_metric_nbd];
  DISCH_THEN CHOOSE_TAC;
  FIRST_ASSUM (fun t -> MP_TAC (SPEC `a:A` t));
  REWRITE_TAC[metric_continuous_pt];
  DISCH_THEN (fun t-> MP_TAC (SPEC `eps:real` t));
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  EXISTS_TAC `delta:real`;
  ASM_REWRITE_TAC[SUBSET];
  REWRITE_TAC[in_preimage;open_ball];
  REWRITE_TAC[IN_ELIM_THM'];
  X_GEN_TAC `y:A`;
  DISCH_ALL_TAC;
  CONJ_TAC THENL [(ASM_REWRITE_TAC[IN]);ALL_TAC];
  FIRST_ASSUM (fun t -> (MP_TAC (SPEC `y:A` t)));
  ASM_REWRITE_TAC[IN];
  UNDISCH_FIND_TAC `open_ball`;
  REWRITE_TAC[open_ball];
  DISCH_THEN (fun t  -> (MP_TAC (CONJUNCT2 t)));
  REWRITE_TAC[SUBSET];
  DISCH_THEN (fun t-> (MP_TAC (SPEC `(f:A->B) y` t)));
  ASM_REWRITE_TAC[IN_ELIM_THM'];
  SUBGOAL_TAC `!x. (X x) ==> (Y ((f:A->B) x))`;
  UNDISCH_FIND_TAC `IMAGE`;
  REWRITE_TAC[SUBSET;IN_IMAGE];
  NAME_CONFLICT_TAC;
  ASM_MESON_TAC[IN];
  ASM_MESON_TAC[IN];
  ]);;
  (* }}} *)

let continuous_induced = prove_by_refinement(
  `!(f:A->B) U V A. (topology_ V) /\ (continuous f U V) /\ (V A) ==>
       (continuous f U (induced_top V A)) `,
  (* {{{ proof *)
  [
  REWRITE_TAC[continuous;induced_top;IN_IMAGE;Q_ELIM_THM''  ];
  ASM_MESON_TAC[top_inter;IN ];
  ]);;
  (* }}} *)

let metric_cont = prove_by_refinement(
  `!U X d f. (metric_space(X,d)) /\ (topology_ U) ==>
    ((continuous (f:A->B) U (top_of_metric(X,d))) =
      (!(x:B) r. U (preimage (UNIONS U) f (open_ball (X,d) x r))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3492:4:metric_cont:0", {miz|!(U:(A->bool)->bool) (X:B->bool) (d:B->B->real) 
    (f:A->B).
    (euclid'metric_space:(B->bool)#(B->B->real)->bool)
    ((X:B->bool),(d:B->B->real)) /\
    (euclid'topology_:((A->bool)->bool)->bool) (U:(A->bool)->bool)
    ==> (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
        (f:A->B)
        (U:(A->bool)->bool)
        ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
        ((X:B->bool),(d:B->B->real))) =
        (!(x:B) (r:real).
             (U:(A->bool)->bool)
             ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
              ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
              (f:A->B)
             ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
              ((X:B->bool),(d:B->B->real))
              (x:B)
             (r:real)))) [1]
proof
  !(U:(A->bool)->bool) (f:A->B) (X:B->bool) 
      (d:B->B->real).
      (euclid'metric_space:(B->bool)#(B->B->real)->bool)
      ((X:B->bool),(d:B->B->real))
      ==> (euclid'topology_:((A->bool)->bool)->bool)
          (U:(A->bool)->bool)
      ==> (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
          (f:A->B)
          (U:(A->bool)->bool)
          ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
          ((X:B->bool),(d:B->B->real))) =
          (!(x:B) (r:real).
               (U:(A->bool)->bool)
               ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (U:(A->bool)->bool))
                (f:A->B)
               ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                ((X:B->bool),(d:B->B->real))
                (x:B)
               (r:real)))) [2]
  proof
    let U be (A->bool)->bool;
    let f be A->B;
    let X be B->bool;
    let d be B->B->real;
    assume (euclid'metric_space:(B->bool)#(B->B->real)->bool)
           ((X:B->bool),(d:B->B->real)) [3];
    assume (euclid'topology_:((A->bool)->bool)->bool)
           (U:(A->bool)->bool) [4];
    (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
    (f:A->B)
    (U:(A->bool)->bool)
    ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
    ((X:B->bool),(d:B->B->real)))
    ==> (!(x:B) (r:real).
             (U:(A->bool)->bool)
             ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
              ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
              (f:A->B)
             ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
              ((X:B->bool),(d:B->B->real))
              (x:B)
             (r:real)))) [5]
    proof
      assume (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
             (f:A->B)
             (U:(A->bool)->bool)
             ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
             ((X:B->bool),(d:B->B->real))) [6];
      !(x:B) (r:real).
          (U:(A->bool)->bool)
          ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
           ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
           (f:A->B)
          ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
           ((X:B->bool),(d:B->B->real))
           (x:B)
          (r:real))) [7]
      proof
        let x be B;
        let r be real;
        (!(v:B->bool).
             (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
             ((X:B->bool),(d:B->B->real))
             (v:B->bool)
             ==> (U:(A->bool)->bool)
                 ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                 (v:B->bool)))
        ==> (U:(A->bool)->bool)
            ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
             ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
             (f:A->B)
            ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
             ((X:B->bool),(d:B->B->real))
             (x:B)
            (r:real))) [8]
        proof
          assume !(v:B->bool).
                     (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
                     ((X:B->bool),(d:B->B->real))
                     (v:B->bool)
                     ==> (U:(A->bool)->bool)
                         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          (U:(A->bool)->bool))
                          (f:A->B)
                         (v:B->bool)) [9];
          (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
          ((X:B->bool),(d:B->B->real))
          ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
           ((X:B->bool),(d:B->B->real))
           (x:B)
          (r:real)) [10]
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_MESON_TAC [open_ball_open]),4,3;
          (!(v:B->bool).
               (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
               ((X:B->bool),(d:B->B->real))
               (v:B->bool)
               ==> (U:(A->bool)->bool)
                   ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool))
                    (f:A->B)
                   (v:B->bool)))
          ==> (U:(A->bool)->bool)
              ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
              ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
               ((X:B->bool),(d:B->B->real))
               (x:B)
              (r:real))) [11]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (DISCH_THEN MATCH_MP_TAC),4,3,10;
          (U:(A->bool)->bool)
          ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
           ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
           (f:A->B)
          ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
           ((X:B->bool),(d:B->B->real))
           (x:B)
          (r:real))) [12]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (UND 2),4,3,9,11;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,9,12;
        (U:(A->bool)->bool)
        ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
         ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
         (f:A->B)
        ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
         ((X:B->bool),(d:B->B->real))
         (x:B)
        (r:real))) [13]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (USE 2 (REWRITE_RULE [continuous; IN])),4,3,6,8;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,6,13;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,6,7;
    (!(x:B) (r:real).
         (U:(A->bool)->bool)
         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
          ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
          (f:A->B)
         ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
          ((X:B->bool),(d:B->B->real))
          (x:B)
         (r:real))))
    ==> (!(v:B->bool).
             (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
             ((X:B->bool),(d:B->B->real))
             (v:B->bool)
             ==> (U:(A->bool)->bool)
                 ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                 (v:B->bool))) [14]
    proof
      assume !(x:B) (r:real).
                 (U:(A->bool)->bool)
                 ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                 ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                  ((X:B->bool),(d:B->B->real))
                  (x:B)
                 (r:real))) [15];
      !v.
          (?F. F SUBSET euclid'open_balls (X,d) /\ v = UNIONS F)
          ==> U (preimage (UNIONS U) f v) [16]
      proof
        let v be B->bool;
        assume ?F. F SUBSET euclid'open_balls (X,d) /\ v = UNIONS F [17];
        !(F':(B->bool)->bool).
            (F':(B->bool)->bool) SUBSET
            (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
            ((X:B->bool),(d:B->B->real)) /\
            (v:B->bool) =
            (UNIONS:((B->bool)->bool)->B->bool) (F':(B->bool)->bool)
            ==> (U:(A->bool)->bool)
                ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 (U:(A->bool)->bool))
                 (f:A->B)
                (v:B->bool)) [18]
        proof
          let F' be (B->bool)->bool;
          assume (F':(B->bool)->bool) SUBSET
                 (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                 ((X:B->bool),(d:B->B->real)) /\
                 (v:B->bool) =
                 (UNIONS:((B->bool)->bool)->B->bool)
                 (F':(B->bool)->bool) [19];
          (v:B->bool) =
          (UNIONS:((B->bool)->bool)->B->bool) (F':(B->bool)->bool)
          ==> (F':(B->bool)->bool) SUBSET
              (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
              ((X:B->bool),(d:B->B->real))
          ==> (U:(A->bool)->bool)
              ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
              (v:B->bool)) [20]
          proof
            assume (v:B->bool) =
                   (UNIONS:((B->bool)->bool)->B->bool)
                   (F':(B->bool)->bool) [21];
            assume (F':(B->bool)->bool) SUBSET
                   (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                   ((X:B->bool),(d:B->B->real)) [22];
            (!(x:B->bool).
                 (F':(B->bool)->bool) (x:B->bool)
                 ==> (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                     ((X:B->bool),(d:B->B->real))
                     (x:B->bool))
            ==> (!(x':B->bool).
                     (F':(B->bool)->bool) (x':B->bool)
                     ==> (U:(A->bool)->bool)
                         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          (U:(A->bool)->bool))
                          (f:A->B)
                         (x':B->bool))) [23]
            proof
              assume !(x:B->bool).
                         (F':(B->bool)->bool) (x:B->bool)
                         ==> (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                             ((X:B->bool),(d:B->B->real))
                             (x:B->bool) [24];
              !(x':B->bool).
                  (F':(B->bool)->bool) (x':B->bool)
                  ==> (U:(A->bool)->bool)
                      ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                      (x':B->bool)) [25]
              proof
                let x' be B->bool;
                assume (F':(B->bool)->bool) (x':B->bool) [26];
                ((F':(B->bool)->bool) (x':B->bool)
                 ==> (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                     ((X:B->bool),(d:B->B->real))
                     (x':B->bool))
                ==> (U:(A->bool)->bool)
                    ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                    (x':B->bool)) [27]
                proof
                  assume (F':(B->bool)->bool) (x':B->bool)
                         ==> (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                             ((X:B->bool),(d:B->B->real))
                             (x':B->bool) [28];
                  (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                  ((X:B->bool),(d:B->B->real))
                  (x':B->bool)
                  ==> (U:(A->bool)->bool)
                      ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                      (x':B->bool)) [29]
                  proof
                    assume (euclid'open_balls:(B->bool)#(B->B->real)->(B->bool)->bool)
                           ((X:B->bool),(d:B->B->real))
                           (x':B->bool) [30];
                    (?(x:B) (r:real).
                         (x':B->bool) =
                         (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                         ((X:B->bool),(d:B->B->real))
                         (x:B)
                         (r:real))
                    ==> (U:(A->bool)->bool)
                        ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                         ((UNIONS:((A->bool)->bool)->A->bool)
                         (U:(A->bool)->bool))
                         (f:A->B)
                        (x':B->bool)) [31]
                    proof
                      assume ?(x:B) (r:real).
                                 (x':B->bool) =
                                 (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                                 ((X:B->bool),(d:B->B->real))
                                 (x:B)
                                 (r:real) [32];
                      !(x:B).
                          (?(r:real).
                               (x':B->bool) =
                               (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                               ((X:B->bool),(d:B->B->real))
                               (x:B)
                               (r:real))
                          ==> (U:(A->bool)->bool)
                              ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (U:(A->bool)->bool))
                               (f:A->B)
                              (x':B->bool)) [33]
                      proof
                        let x be B;
                        assume ?(r:real).
                                   (x':B->bool) =
                                   (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                                   ((X:B->bool),(d:B->B->real))
                                   (x:B)
                                   (r:real) [34];
                        !(r:real).
                            (x':B->bool) =
                            (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                            ((X:B->bool),(d:B->B->real))
                            (x:B)
                            (r:real)
                            ==> (U:(A->bool)->bool)
                                ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                                 ((UNIONS:((A->bool)->bool)->A->bool)
                                 (U:(A->bool)->bool))
                                 (f:A->B)
                                (x':B->bool)) [35]
                        proof
                          let r be real;
                          assume (x':B->bool) =
                                 (euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
                                 ((X:B->bool),(d:B->B->real))
                                 (x:B)
                                 (r:real) [36];
                          (U:(A->bool)->bool)
                          ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                          (x':B->bool)) [37]
                            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] (ASM_MESON_TAC []),4,3,15,21,26,36;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,26,36,37;
                        (U:(A->bool)->bool)
                        ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                         ((UNIONS:((A->bool)->bool)->A->bool)
                         (U:(A->bool)->bool))
                         (f:A->B)
                        (x':B->bool)) [38]
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] 1 (CHO 4),4,3,15,21,26,34,35;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,26,34,38;
                      (U:(A->bool)->bool)
                      ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                      (x':B->bool)) [39]
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] 1 (CHO 4),4,3,15,21,26,32,33;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,26,32,39;
                    (U:(A->bool)->bool)
                    ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                    (x':B->bool)) [40]
                      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] 1 (USE 4 (REWRITE_RULE [open_balls; IN_ELIM_THM'])),4,3,15,21,26,30,31;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,26,30,40;
                  (U:(A->bool)->bool)
                  ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                  (x':B->bool)) [41]
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; "Z-4"] 1 (REWR 4),4,3,15,21,26,28,29;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,26,28,41;
                (U:(A->bool)->bool)
                ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 (U:(A->bool)->bool))
                 (f:A->B)
                (x':B->bool)) [42]
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"] 1 (TYPE_THEN (parse_term "x'") ((o) (USE 4) SPEC)),4,3,15,21,24,26,27;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-4"; "Z-5"] 1 (!EVERY_STEP_TAC),4,3,15,21,24,26,42;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),4,3,15,21,24,25;
            !(x':B->bool).
                (F':(B->bool)->bool) (x':B->bool)
                ==> (U:(A->bool)->bool)
                    ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                    (x':B->bool)) [43]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (USE 4 (REWRITE_RULE [SUBSET; IN])),4,3,15,22,21,23;
            !(x:A->bool).
                (?(x':B->bool).
                     (F':(B->bool)->bool) (x':B->bool) /\
                     (x:A->bool) =
                     (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                     (x':B->bool))
                ==> (U:(A->bool)->bool) (x:A->bool) [44]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (REWRITE_TAC [Q_ELIM_THM']),4,3,15,22,21,43;
            !(x:A->bool).
                (?(x':B->bool).
                     (F':(B->bool)->bool) (x':B->bool) /\
                     (x:A->bool) =
                     (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                     (x':B->bool))
                ==> (U:(A->bool)->bool) (x:A->bool) [45]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (NAME_CONFLICT_TAC),4,3,15,22,21,44;
            (euclid'topology_:((A->bool)->bool)->bool)
            (U:(A->bool)->bool) /\
            (IMAGE:((B->bool)->A->bool)->((B->bool)->bool)->(A->bool)->bool)
            ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
             ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
            (f:A->B))
            (F':(B->bool)->bool) SUBSET
            (U:(A->bool)->bool) [46]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (ASM_REWRITE_TAC [IMAGE; SUBSET; IN; IN_ELIM_THM']),4,3,15,22,21,45;
            (U:(A->bool)->bool)
            ((UNIONS:((A->bool)->bool)->A->bool)
            ((IMAGE:((B->bool)->A->bool)->((B->bool)->bool)->(A->bool)->bool)
             ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
              ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
             (f:A->B))
            (F':(B->bool)->bool))) [47]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (IMATCH_MP_TAC top_unions),4,3,15,22,21,46;
            (U:(A->bool)->bool)
            ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
             ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
             (f:A->B)
            ((UNIONS:((B->bool)->bool)->B->bool) (F':(B->bool)->bool))) [48]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (REWRITE_TAC [preimage_unions]),4,3,15,22,21,47;
            (U:(A->bool)->bool)
            ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
             ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
             (f:A->B)
            (v:B->bool)) [49]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-4"; "Z-3"] 1 (ASM_REWRITE_TAC []),4,3,15,22,21,48;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""; ""] 1 (!EVERY_STEP_TAC),4,3,15,22,21,49;
          (U:(A->bool)->bool)
          ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
           ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
           (f:A->B)
          (v:B->bool)) [50]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (AND 3),4,3,15,19,20;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,3,15,19,50;
        (U:(A->bool)->bool)
        ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
         ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
         (f:A->B)
        (v:B->bool)) [51]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (CHO 3),4,3,15,17,18;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (!EVERY_STEP_TAC),4,3,15,17,51;
      !(v:B->bool).
          (euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
          ((X:B->bool),(d:B->B->real))
          (v:B->bool)
          ==> (U:(A->bool)->bool)
              ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
              (v:B->bool)) [52]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (REWRITE_TAC [top_of_metric; IN_ELIM_THM']),4,3,15,16;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,15,52;
    (!(x:B) (r:real).
         (U:(A->bool)->bool)
         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
          ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
          (f:A->B)
         ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
          ((X:B->bool),(d:B->B->real))
          (x:B)
         (r:real))))
    ==> (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
        (f:A->B)
        (U:(A->bool)->bool)
        ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
        ((X:B->bool),(d:B->B->real))) [53]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [continuous; IN]),4,3,14;
    (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
    (f:A->B)
    (U:(A->bool)->bool)
    ((euclid'top_of_metric:(B->bool)#(B->B->real)->(B->bool)->bool)
    ((X:B->bool),(d:B->B->real))) =
    (!(x:B) (r:real).
         (U:(A->bool)->bool)
         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
          ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
          (f:A->B)
         ((euclid'open_ball:(B->bool)#(B->B->real)->B->real->B->bool)
          ((X:B->bool),(d:B->B->real))
          (x:B)
         (r:real)))) [54]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (EQ_TAC),4,3,5,53;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,54;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let continuous_sum = prove_by_refinement(
  `!U (f:A->(num->real)) g n. (topology_ U) /\
   (continuous f U (top_of_metric(euclid n,d_euclid))) /\
   (continuous g U (top_of_metric(euclid n,d_euclid))) /\
   (IMAGE f (UNIONS U) SUBSET (euclid n)) /\
   (IMAGE g (UNIONS U) SUBSET (euclid n)) ==>
   (continuous (\t. (f t + g t))  U (top_of_metric(euclid n,d_euclid)))`,
  (* {{{ proof *)
  [
  ASSUME_TAC metric_euclid;
  DISCH_ALL_TAC;
  ASM_SIMP_TAC[metric_cont];
  DISCH_ALL_TAC;
  ONCE_ASM_SIMP_TAC[open_nbd];
  X_GEN_TAC `t:A`;
  RIGHT_TAC "B";
  DISCH_ALL_TAC;
  USE 6 (REWRITE_RULE[REWRITE_RULE[IN] in_preimage]);
  USE 2 (REWRITE_RULE[continuous]);
  USE 3 (REWRITE_RULE[continuous]);
  AND 6;
  TYPE_THEN `n` (USE 0 o SPEC);
  COPY 0;
  JOIN 8 6;
  USE 6 (MATCH_MP (REWRITE_RULE[IN] open_ball_center));
  CHO 6;
  AND 6;
  TYPE_THEN `open_ball(euclid n,d_euclid) (f t) (r'/(&.2))` (USE 2 o SPEC);
  TYPE_THEN `open_ball(euclid n,d_euclid) (g t) (r'/(&.2))` (USE 3 o SPEC);
  UND 3;
  UND 2;
  REWRITE_TAC[IN];
  ASM_SIMP_TAC[open_ball_open];
  DISCH_ALL_TAC;
  TYPE_THEN `B = (preimage (UNIONS U) f (open_ball (euclid n,d_euclid) (f t) (r' / &2))) INTER (preimage (UNIONS U) g (open_ball (euclid n,d_euclid) (g t) (r' / &2)))` ABBREV_TAC ;
  TYPE_THEN `B` EXISTS_TAC;
  CONJ_TAC;
  (* cs1 *)
  USE 6 (MATCH_MP preimage_subset );
  TYPEL_THEN [`(\t. euclid_plus (f t) (g t))`;`UNIONS U`] (USE 6 o ISPECL);
  UND 6;
  IMATCH_MP_TAC  (prove_by_refinement(`!D B C. ((B:A->bool) SUBSET D) ==> ((D SUBSET C) ==> (B SUBSET C))`,[MESON_TAC [SUBSET_TRANS]]));
  REWRITE_TAC[subset_preimage];
  CONJ_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM'];
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;in_preimage;IN ;IN_ELIM_THM'  ];
  ASM_MESON_TAC[];
  REWRITE_TAC[IMAGE;SUBSET;IN;IN_ELIM_THM'];
  REWRITE_TAC[Q_ELIM_THM'];
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;in_preimage;IN ;IN_ELIM_THM'  ];
  REWRITE_TAC[open_ball;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  ASM_SIMP_TAC[euclid_add_closure];
  TYPE_THEN `d_euclid (f t + (g t)) (f x' + g x') <=. (d_euclid (f t + (g t)) (f x' + g t)) + (d_euclid (f x' + g t) (f x' + g x'))` SUBGOAL_TAC;
  TYPEL_THEN [`euclid n`;`d_euclid`] (fun t-> ASSUME_TAC (ISPECL t metric_space_triangle));
  REWR 17;
  UND 17 THEN DISCH_THEN IMATCH_MP_TAC  ;
  ASM_SIMP_TAC[euclid_add_closure];
  IMATCH_MP_TAC  (REAL_ARITH `b + C < d ==> (a <= b + C ==> (a < d))`);
  (* cs2 *)
  IMATCH_MP_TAC real_half_LT;
  CONJ_TAC;
  ASM_MESON_TAC  [euclid_add_closure;SPEC `n:num` metric_translate];
  ASM_MESON_TAC[euclid_add_closure;metric_translate_LEFT];
  CONJ_TAC;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;in_preimage ;IN_ELIM_THM];
  ASM_REWRITE_TAC[IN];
  UND 4;
  UND 5;
  REWRITE_TAC[SUBSET;IN;IN_IMAGE ;IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[Q_ELIM_THM''];
  USE 8 (ONCE_REWRITE_RULE [GSYM REAL_LT_HALF1]);
  ASM_MESON_TAC[REWRITE_RULE[IN] open_ball_nonempty];
  EXPAND_TAC "B";
  IMATCH_MP_TAC  top_inter;
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Cauchy sequences and completeness *)
(* ------------------------------------------------------------------ *)


let sequence = euclid_def
  `sequence X (f:num->A) <=> (IMAGE f UNIV) SUBSET X`;;

let converge = euclid_def
  `converge (X,d) (f:num -> A) <=> (?x. (x IN (X:A->bool)) /\
   (!eps. ?n. (&.0 <. eps) ==>
        (!i. (n <=| i) ==> (d x (f i) <. eps))))`;;

let cauchy_seq = euclid_def
  `cauchy_seq (X,d) (f:num->A) <=> (sequence X f) /\
    (!eps. ?n. !i j. (&.0 <. eps) /\
        (n <= i) /\ (n <= j) ==> (d (f i) (f j) <. eps))`;;

let complete = euclid_def
  `complete (X,d) <=> !(f:num->A). cauchy_seq (X,d) f ==>
    converge (X,d) f`;;

let converge_cauchy = prove_by_refinement(
  `!X d f. metric_space(X,d) /\ (sequence X f) /\ (converge((X:A->bool),d) f)
    ==> cauchy_seq(X,d) f`,
  (* {{{ proof *)

  [
  REWRITE_TAC[converge;metric_space];
  DISCH_ALL_TAC;
  REWRITE_TAC[cauchy_seq];
  ASM_REWRITE_TAC[];
  FIRST_ASSUM CHOOSE_TAC;
  GEN_TAC;
  UNDISCH_FIND_TAC `(IN)`;
  DISCH_ALL_TAC;
  FIRST_ASSUM (fun t-> MP_TAC (SPEC `eps/(&.2)` t));
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `n:num`;
  REPEAT GEN_TAC;
  DISCH_ALL_TAC;
  SUBGOAL_TAC ` (&.0 <. (eps/(&.2)))`;
  MATCH_MP_TAC REAL_LT_DIV;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_THEN (ANTE_RES_THEN ASSUME_TAC);
  UNDISCH_TAC `n <=| i`;
  DISCH_THEN (ANTE_RES_THEN ASSUME_TAC);
  UNDISCH_TAC `n <=| j`;
  DISCH_THEN (ANTE_RES_THEN ASSUME_TAC);
  FIRST_ASSUM (fun t-> MP_TAC (SPECL [`(f:num->A) i`;`x:A`;`(f:num->A) j`] t));
  UNDISCH_FIND_TAC `sequence`;
  REWRITE_TAC[sequence;SUBSET;IN_IMAGE;IN_UNIV];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN];
  DISCH_TAC;
  SUBGOAL_TAC `X ((f:num->A) i) /\ X x /\ X (f j)`;
  ASM_MESON_TAC[IN];
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  DISCH_ALL_TAC;
  ASM_MESON_TAC[REAL_LET_TRANS;REAL_LT_ADD2;REAL_HALF_DOUBLE];
  ]);;

  (* }}} *)


(* relate the metric space version to the real numbers version *)
let cauchy_seq_cauchy = prove_by_refinement(
  `!f. (cauchy_seq(euclid 1,d_euclid) f) ==> (cauchy (\x. (f x 0)))`,
  (* {{{ proof *)
  [
  GEN_TAC;
  REWRITE_TAC[cauchy_seq;cauchy;sequence;SUBSET;IN_IMAGE;IN_UNIV];
  REWRITE_TAC[IN];
  NAME_CONFLICT_TAC;
  DISCH_ALL_TAC;
  GEN_TAC;
  DISCH_TAC;
  FIRST_ASSUM (fun t -> MP_TAC (SPEC `e:real` t));
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `n:num`;
  REPEAT GEN_TAC;
  REWRITE_TAC[ARITH_RULE `a >=| b <=> b <=| a`];
  SUBGOAL_TAC `euclid 1 (f (m:num)) /\ euclid 1 (f (n':num))`;
  ASM_MESON_TAC[];
  ASM_MESON_TAC[euclid1_abs];
  ]);;
  (* }}} *)

(* a variant of SEQ_CAUCHY *)
let complete_real = prove_by_refinement(
  `complete (euclid 1,d_euclid)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[complete;converge];
  GEN_TAC;
  DISCH_THEN (fun t-> ASSUME_TAC t THEN MP_TAC t);
  DISCH_THEN (fun t -> MP_TAC (MATCH_MP cauchy_seq_cauchy t));
  REWRITE_TAC[SEQ_CAUCHY;SEQ_LIM;tends_num_real;SEQ_TENDS];
  ABBREV_TAC `z = lim (\x. f x 0)`;
  REWRITE_TAC[MR1_DEF];
  DISCH_TAC;
  ABBREV_TAC `c = \j. (if (j=0) then (z:real) else (&.0))`;
  EXISTS_TAC `(c:num->real)`;
  SUBGOAL_TAC `c IN (euclid 1)`;
  REWRITE_TAC[IN;euclid];
  EXPAND_TAC "c";
  GEN_TAC;
  COND_CASES_TAC;
  ASM_REWRITE_TAC[];
  ARITH_TAC;
  ARITH_TAC;
  DISCH_TAC;
  ASM_REWRITE_TAC[];
  GEN_TAC;
  REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM];
  DISCH_TAC;
  FIRST_ASSUM (fun t-> (MP_TAC (SPEC `eps:real` t)));
  FIRST_ASSUM (fun t-> REWRITE_TAC[t]);
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `N:num`;
  GEN_TAC;
  SUBGOAL_TAC `euclid 1 (f (i:num))`;
  UNDISCH_FIND_TAC `cauchy_seq`;
  REWRITE_TAC[cauchy_seq;sequence;SUBSET;IN_IMAGE;IN_UNIV];
  DISCH_THEN (fun t-> MP_TAC (CONJUNCT1 t));
  REWRITE_TAC[IN];
  MESON_TAC[];
  UNDISCH_FIND_TAC `(IN)`;
  REWRITE_TAC[IN];
  SIMP_TAC[euclid1_abs];
  DISCH_ALL_TAC;
  EXPAND_TAC "c";
  COND_CASES_TAC;
  ASM_MESON_TAC[ARITH_RULE `n >=| N <=> N <= n`];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)

let sequence_in = prove_by_refinement(
  `!X (f:num->A) i. sequence X f ==> X (f i)`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3753:4:sequence_in:0", {miz|!(X:A->bool) f i. (sequence X f ==> X (f i))
proof
  let X be A->bool;
  let f be num->A;
  let i be num;
  (forall x. (exists x'. x = f x') ==> X x) ==> X (f i) [sufficient2] by MESON_TAC [];
  (forall x. (exists x'. x = f x') ==> x IN X) ==> X (f i) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [sequence; SUBSET; IN_IMAGE; IN_UNIV], sufficient;
|miz}))]);;

  (* }}} *)

let proj_cauchy = prove_by_refinement(
  `!i f n. cauchy_seq (euclid n,d_euclid) f ==>
     (cauchy_seq (euclid 1,d_euclid) ((proj i) o f))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3766:4:proj_cauchy:0", {miz|!(i:num) (f:num->num->real) (n:num).
    (euclid'cauchy_seq:((num->real)->bool)#((num->real)->(num->real)->real)->(num->num->real)->bool)
    ((euclid'euclid:num->(num->real)->bool) (n:num),
     (euclid'd_euclid:(num->real)->(num->real)->real))
    (f:num->num->real)
    ==> (euclid'cauchy_seq:((num->real)->bool)#((num->real)->(num->real)->real)->(num->num->real)->bool)
        ((euclid'euclid:num->(num->real)->bool) 1,
         (euclid'd_euclid:(num->real)->(num->real)->real))
        ((euclid'proj:num->(num->real)->num->real) (i:num) o
         (f:num->num->real)) [1]
proof
  !(n:num) (i:num) (f:num->num->real).
      (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
      ((euclid'euclid:num->(num->real)->bool) (n:num))
      (f:num->num->real)
      ==> (!(eps:real).
               ?(n:num).
                   !(i:num) (j:num).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (eps:real) /\
                       (n:num) <= (i:num) /\
                       (n:num) <= (j:num)
                       ==> (real_lt:real->real->bool)
                           ((euclid'd_euclid:(num->real)->(num->real)->real)
                            ((f:num->num->real) (i:num))
                           ((f:num->num->real) (j:num)))
                           (eps:real))
      ==> (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
          ((euclid'euclid:num->(num->real)->bool) 1)
          ((euclid'proj:num->(num->real)->num->real) (i:num) o
           (f:num->num->real)) /\
          (!(eps:real).
               ?(n:num).
                   !(i':num) (j:num).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (eps:real) /\
                       (n:num) <= (i':num) /\
                       (n:num) <= (j:num)
                       ==> (real_lt:real->real->bool)
                           ((euclid'd_euclid:(num->real)->(num->real)->real)
                            (((euclid'proj:num->(num->real)->num->real)
                              (i:num) o
                              (f:num->num->real))
                            (i':num))
                           (((euclid'proj:num->(num->real)->num->real)
                             (i:num) o
                             (f:num->num->real))
                           (j:num)))
                           (eps:real)) [2]
  proof
    let n i be num;
    let f be num->num->real;
    assume (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
           ((euclid'euclid:num->(num->real)->bool) (n:num))
           (f:num->num->real) [3];
    assume !(eps:real).
               ?(n:num).
                   !(i:num) (j:num).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (eps:real) /\
                       (n:num) <= (i:num) /\
                       (n:num) <= (j:num)
                       ==> (real_lt:real->real->bool)
                           ((euclid'd_euclid:(num->real)->(num->real)->real)
                            ((f:num->num->real) (i:num))
                           ((f:num->num->real) (j:num)))
                           (eps:real) [4];
    !(x:num->real).
        (?(x':num).
             (x:num->real) =
             (euclid'proj:num->(num->real)->num->real) (i:num)
             ((f:num->num->real) (x':num)))
        ==> (x:num->real) IN (euclid'euclid:num->(num->real)->bool) 1 [5]
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (MESON_TAC [IN; proj_euclid1]),4,3;
    !(x:num->real).
        (?(x':num).
             (x:num->real) =
             (euclid'proj:num->(num->real)->num->real) (i:num)
             ((f:num->num->real) (x':num)))
        ==> (x:num->real) IN (euclid'euclid:num->(num->real)->bool) 1 [6]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (NAME_CONFLICT_TAC),4,3,5;
    (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
    ((euclid'euclid:num->(num->real)->bool) 1)
    ((euclid'proj:num->(num->real)->num->real) (i:num) o
     (f:num->num->real)) [7]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [sequence; SUBSET; IN_IMAGE; o_DEF; IN_UNIV]),4,3,6;
    (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
    ((euclid'euclid:num->(num->real)->bool) 1)
    ((euclid'proj:num->(num->real)->num->real) (i:num) o
     (f:num->num->real))
    ==> (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
        ((euclid'euclid:num->(num->real)->bool) 1)
        ((euclid'proj:num->(num->real)->num->real) (i:num) o
         (f:num->num->real)) /\
        (!(eps:real).
             ?(n:num).
                 !(i':num) (j:num).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (eps:real) /\
                     (n:num) <= (i':num) /\
                     (n:num) <= (j:num)
                     ==> (real_lt:real->real->bool)
                         ((euclid'd_euclid:(num->real)->(num->real)->real)
                          (((euclid'proj:num->(num->real)->num->real)
                            (i:num) o
                            (f:num->num->real))
                          (i':num))
                         (((euclid'proj:num->(num->real)->num->real)
                           (i:num) o
                           (f:num->num->real))
                         (j:num)))
                         (eps:real)) [8]
    proof
      assume (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
             ((euclid'euclid:num->(num->real)->bool) 1)
             ((euclid'proj:num->(num->real)->num->real) (i:num) o
              (f:num->num->real)) [9];
      !(eps:real).
          ?(n:num).
              !(i':num) (j:num).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (eps:real) /\
                  (n:num) <= (i':num) /\
                  (n:num) <= (j:num)
                  ==> (real_lt:real->real->bool)
                      ((euclid'd_euclid:(num->real)->(num->real)->real)
                       (((euclid'proj:num->(num->real)->num->real)
                         (i:num) o
                         (f:num->num->real))
                       (i':num))
                      (((euclid'proj:num->(num->real)->num->real)
                        (i:num) o
                        (f:num->num->real))
                      (j:num)))
                      (eps:real) [10]
      proof
        let eps be real;
        !(n':num).
            (!(i:num) (j:num).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (eps:real) /\
                 (n':num) <= (i:num) /\
                 (n':num) <= (j:num)
                 ==> (real_lt:real->real->bool)
                     ((euclid'd_euclid:(num->real)->(num->real)->real)
                      ((f:num->num->real) (i:num))
                     ((f:num->num->real) (j:num)))
                     (eps:real))
            ==> (?(n:num).
                     !(i':num) (j:num).
                         (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (eps:real) /\
                         (n:num) <= (i':num) /\
                         (n:num) <= (j:num)
                         ==> (real_lt:real->real->bool)
                             ((euclid'd_euclid:(num->real)->(num->real)->real)
                              (((euclid'proj:num->(num->real)->num->real)
                                (i:num) o
                                (f:num->num->real))
                              (i':num))
                             (((euclid'proj:num->(num->real)->num->real)
                               (i:num) o
                               (f:num->num->real))
                             (j:num)))
                             (eps:real)) [11]
        proof
          let n' be num;
          assume !(i:num) (j:num).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (eps:real) /\
                 (n':num) <= (i:num) /\
                 (n':num) <= (j:num)
                 ==> (real_lt:real->real->bool)
                     ((euclid'd_euclid:(num->real)->(num->real)->real)
                      ((f:num->num->real) (i:num))
                     ((f:num->num->real) (j:num)))
                     (eps:real) [12];
          !(i':num) (j:num).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (eps:real)
              ==> (n':num) <= (i':num)
              ==> (n':num) <= (j:num)
              ==> (real_lt:real->real->bool)
                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                   (((euclid'proj:num->(num->real)->num->real) (i:num) o
                     (f:num->num->real))
                   (i':num))
                  (((euclid'proj:num->(num->real)->num->real) (i:num) o
                    (f:num->num->real))
                  (j:num)))
                  (eps:real) [13]
          proof
            let i' j be num;
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (eps:real) [14];
            assume (n':num) <= (i':num) [15];
            assume (n':num) <= (j:num) [16];
            (euclid'euclid:num->(num->real)->bool) (n:num)
            ((f:num->num->real) (i':num)) /\
            (euclid'euclid:num->(num->real)->bool) (n:num)
            ((f:num->num->real) (j:num)) [17]
              by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] (ASM_MESON_TAC [sequence_in]),4,3,9,16,15,14;
            ?(n:num).
                (euclid'euclid:num->(num->real)->bool) (n:num)
                ((f:num->num->real) (i':num)) /\
                (euclid'euclid:num->(num->real)->bool) (n:num)
                ((f:num->num->real) (j:num)) [18]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] 1 (EXISTS_TAC (parse_term "n:num")),4,3,9,16,15,14,17;
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_sub:real->real->real)
             ((f:num->num->real) (i':num) (i:num))
            ((f:num->num->real) (j:num) (i:num))))
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             ((f:num->num->real) (i':num))
            ((f:num->num->real) (j:num))) [19]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] 1 (MATCH_MP_TAC proj_contraction),4,3,9,16,15,14,18;
            (real_le:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             (((euclid'proj:num->(num->real)->num->real) (i:num) o
               (f:num->num->real))
             (i':num))
            (((euclid'proj:num->(num->real)->num->real) (i:num) o
              (f:num->num->real))
            (j:num)))
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             ((f:num->num->real) (i':num))
            ((f:num->num->real) (j:num))) [20]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] 1 (REWRITE_TAC [o_DEF; proj_d_euclid]),4,3,9,16,15,14,19;
            (real_lt:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             ((f:num->num->real) (i':num))
            ((f:num->num->real) (j:num)))
            (eps:real)
            ==> (real_lt:real->real->bool)
                ((euclid'd_euclid:(num->real)->(num->real)->real)
                 (((euclid'proj:num->(num->real)->num->real) (i:num) o
                   (f:num->num->real))
                 (i':num))
                (((euclid'proj:num->(num->real)->num->real) (i:num) o
                  (f:num->num->real))
                (j:num)))
                (eps:real) [21]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <=. b ==> (b <. eps ==> a <. eps)"))),4,3,9,16,15,14,20;
            ((real_lt:real->real->bool) ((real_of_num:num->real)0)
             (eps:real) /\
             (n':num) <= (i':num) /\
             (n':num) <= (j:num)
             ==> (real_lt:real->real->bool)
                 ((euclid'd_euclid:(num->real)->(num->real)->real)
                  ((f:num->num->real) (i':num))
                 ((f:num->num->real) (j:num)))
                 (eps:real))
            ==> (real_lt:real->real->bool)
                ((euclid'd_euclid:(num->real)->(num->real)->real)
                 (((euclid'proj:num->(num->real)->num->real) (i:num) o
                   (f:num->num->real))
                 (i':num))
                (((euclid'proj:num->(num->real)->num->real) (i:num) o
                  (f:num->num->real))
                (j:num)))
                (eps:real) [22]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-6"; "Z-5"; "Z-4"] 1 (ASM_REWRITE_TAC []),4,3,9,16,15,14,21;
            (real_lt:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             (((euclid'proj:num->(num->real)->num->real) (i:num) o
               (f:num->num->real))
             (i':num))
            (((euclid'proj:num->(num->real)->num->real) (i:num) o
              (f:num->num->real))
            (j:num)))
            (eps:real) [23]
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-6"; "Z-5"; "Z-4"] 1 (FIRST_ASSUM
  (fun t -> MP_TAC (SPECL [parse_term "i':num"; parse_term "j:num"] t))),4,3,9,12,16,15,14,22;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"; "Z-6"; "Z-5"; "Z-4"] 1 (!EVERY_STEP_TAC),4,3,9,12,16,15,14,23;
          !(i':num) (j:num).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (eps:real) /\
              (n':num) <= (i':num) /\
              (n':num) <= (j:num)
              ==> (real_lt:real->real->bool)
                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                   (((euclid'proj:num->(num->real)->num->real) (i:num) o
                     (f:num->num->real))
                   (i':num))
                  (((euclid'proj:num->(num->real)->num->real) (i:num) o
                    (f:num->num->real))
                  (j:num)))
                  (eps:real) [24]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (DISCH_ALL_TAC),4,3,9,12,13;
          ?(n:num).
              !(i':num) (j:num).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (eps:real) /\
                  (n:num) <= (i':num) /\
                  (n:num) <= (j:num)
                  ==> (real_lt:real->real->bool)
                      ((euclid'd_euclid:(num->real)->(num->real)->real)
                       (((euclid'proj:num->(num->real)->num->real)
                         (i:num) o
                         (f:num->num->real))
                       (i':num))
                      (((euclid'proj:num->(num->real)->num->real)
                        (i:num) o
                        (f:num->num->real))
                      (j:num)))
                      (eps:real) [25]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; "Z-3"] 1 (EXISTS_TAC (parse_term "n':num")),4,3,9,12,24;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"; ""] 1 (!EVERY_STEP_TAC),4,3,9,12,25;
        ?(n:num).
            !(i':num) (j:num).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (eps:real) /\
                (n:num) <= (i':num) /\
                (n:num) <= (j:num)
                ==> (real_lt:real->real->bool)
                    ((euclid'd_euclid:(num->real)->(num->real)->real)
                     (((euclid'proj:num->(num->real)->num->real)
                       (i:num) o
                       (f:num->num->real))
                     (i':num))
                    (((euclid'proj:num->(num->real)->num->real) (i:num) o
                      (f:num->num->real))
                    (j:num)))
                    (eps:real) [26]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (FIRST_ASSUM (fun t -> CHOOSE_TAC (SPEC (parse_term "eps:real") t))),4,3,9,11;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (!EVERY_STEP_TAC),4,3,9,26;
      (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
      ((euclid'euclid:num->(num->real)->bool) 1)
      ((euclid'proj:num->(num->real)->num->real) (i:num) o
       (f:num->num->real)) /\
      (!(eps:real).
           ?(n:num).
               !(i':num) (j:num).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (eps:real) /\
                   (n:num) <= (i':num) /\
                   (n:num) <= (j:num)
                   ==> (real_lt:real->real->bool)
                       ((euclid'd_euclid:(num->real)->(num->real)->real)
                        (((euclid'proj:num->(num->real)->num->real)
                          (i:num) o
                          (f:num->num->real))
                        (i':num))
                       (((euclid'proj:num->(num->real)->num->real)
                         (i:num) o
                         (f:num->num->real))
                       (j:num)))
                       (eps:real)) [27]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; "Z-2"] 1 (ASM_REWRITE_TAC []),4,3,9,10;
    qed
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),4,3,9,27;
    (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
    ((euclid'euclid:num->(num->real)->bool) 1)
    ((euclid'proj:num->(num->real)->num->real) (i:num) o
     (f:num->num->real)) /\
    (!(eps:real).
         ?(n:num).
             !(i':num) (j:num).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (eps:real) /\
                 (n:num) <= (i':num) /\
                 (n:num) <= (j:num)
                 ==> (real_lt:real->real->bool)
                     ((euclid'd_euclid:(num->real)->(num->real)->real)
                      (((euclid'proj:num->(num->real)->num->real)
                        (i:num) o
                        (f:num->num->real))
                      (i':num))
                     (((euclid'proj:num->(num->real)->num->real)
                       (i:num) o
                       (f:num->num->real))
                     (j:num)))
                     (eps:real)) [28]
      by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 2 (SUBGOAL_TAC (parse_term "sequence (euclid 1) (proj (i:num) o f)")),4,3,7,8;
  qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),4,3,28;
  !(i:num) (f:num->num->real) (n:num).
      (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
      ((euclid'euclid:num->(num->real)->bool) (n:num))
      (f:num->num->real) /\
      (!(eps:real).
           ?(n:num).
               !(i:num) (j:num).
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   (eps:real) /\
                   (n:num) <= (i:num) /\
                   (n:num) <= (j:num)
                   ==> (real_lt:real->real->bool)
                       ((euclid'd_euclid:(num->real)->(num->real)->real)
                        ((f:num->num->real) (i:num))
                       ((f:num->num->real) (j:num)))
                       (eps:real))
      ==> (euclid'sequence:((num->real)->bool)->(num->num->real)->bool)
          ((euclid'euclid:num->(num->real)->bool) 1)
          ((euclid'proj:num->(num->real)->num->real) (i:num) o
           (f:num->num->real)) /\
          (!(eps:real).
               ?(n:num).
                   !(i':num) (j:num).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (eps:real) /\
                       (n:num) <= (i':num) /\
                       (n:num) <= (j:num)
                       ==> (real_lt:real->real->bool)
                           ((euclid'd_euclid:(num->real)->(num->real)->real)
                            (((euclid'proj:num->(num->real)->num->real)
                              (i:num) o
                              (f:num->num->real))
                            (i':num))
                           (((euclid'proj:num->(num->real)->num->real)
                             (i:num) o
                             (f:num->num->real))
                           (j:num)))
                           (eps:real)) [29]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cauchy_seq]),29;
|miz}))]);;

  (* }}} *)

let complete_euclid = prove_by_refinement(
  `!n. complete (euclid n,d_euclid)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[complete;IN];
  REPEAT GEN_TAC;
  DISCH_ALL_TAC;
  IMP_RES_THEN MP_TAC proj_cauchy;
  DISCH_TAC;
  SUBGOAL_TAC `!i. converge (euclid 1,d_euclid) (proj i o f)`;
  GEN_TAC;
  ASM_MESON_TAC[complete;complete_real];
  REWRITE_TAC[converge;IN];
  DISCH_THEN (fun t-> MP_TAC (ONCE_REWRITE_RULE[SKOLEM_THM] t));
  DISCH_THEN (X_CHOOSE_TAC `L:num->(num->real)`);
  EXISTS_TAC `(\j. ((L:num->num->real) j 0))`;
  SUBCONJ_TAC;
  REWRITE_TAC[euclid];
  GEN_TAC;
  FIRST_ASSUM (fun t->(MP_TAC (SPEC `m:num` t)));
  DISCH_ALL_TAC;
  FIRST_ASSUM (fun t-> (MP_TAC (SPEC `abs((L:num->num->real) m 0)` t)));
  DISCH_THEN CHOOSE_TAC;
  PROOF_BY_CONTR_TAC;
  ASSUME_TAC (REAL_ARITH `!x. ~(x=(&.0)) ==> (&.0 <. abs(x))`);
  UNDISCH_FIND_TAC `d_euclid`;
  ASM_SIMP_TAC[];
  REWRITE_TAC[GSYM EXISTS_NOT_THM];
  EXISTS_TAC `(n:num)+n'`;
  REWRITE_TAC[o_DEF];
  REWRITE_TAC[ARITH_RULE `n' <=| n+| n'`];
  MATCH_MP_TAC(REAL_ARITH `(x = y) ==> ~(x<y)`);
  ALL_TAC; (* #buffer "CE1"; *)
  SUBGOAL_TAC `euclid 1 (proj m (f (n +| n')))`;
  REWRITE_TAC[proj_euclid1];
  ASM_SIMP_TAC[euclid1_abs];
  DISCH_TAC;
  MATCH_MP_TAC (REAL_ARITH `(&.0 = x) ==> (abs(u - x) = abs(u))`);
  REWRITE_TAC[proj];
  SUBGOAL_TAC `euclid n (f (n+| n'))`;
  ASM_MESON_TAC[cauchy_seq;sequence_in];
  REWRITE_TAC[euclid];
  DISCH_THEN (fun t->  ASM_SIMP_TAC[t]);
  ALL_TAC; (* #buffer "CE2"; *)
  DISCH_TAC;
  GEN_TAC;
  CONV_TAC (quant_right_CONV "n");
  DISCH_TAC;
  USE 2 (CONV_RULE (quant_left_CONV "eps"));
  USE 2 (CONV_RULE (quant_left_CONV "eps"));
  USE 2 (SPEC `eps/(&.1 +. &. n)`);
  USE 2 (CONV_RULE (quant_left_CONV "n'"));
  USE 2 (CONV_RULE (quant_left_CONV "n'"));
  CHO 2;
  SUBGOAL_TAC `&.0 <. eps/ (&.1 +. &.n)`;
  MATCH_MP_TAC REAL_LT_DIV;
  ASM_REWRITE_TAC[REAL_OF_NUM_ADD;REAL_OF_NUM_LT];
  ARITH_TAC;
  DISCH_THEN (fun t-> (USE 2 (REWRITE_RULE[t])));
  SUBGOAL_TAC `!i j. euclid 1 ((proj i o f) (j:num))`;
  ASM_MESON_TAC[cauchy_seq;sequence_in];
  DISCH_TAC;
  SUBGOAL_TAC `!i. euclid n (f (i:num))`;
  GEN_TAC;
  ASM_MESON_TAC[cauchy_seq;sequence_in];
  DISCH_TAC;
  ASM_SIMP_TAC[d_euclid_n];
  SUBGOAL_TAC `!(j:num). ?c. !i. (c <=| i) ==> ||. (L j 0 -. f i j) <. eps/(&.1 + &. n)`;
  CONV_TAC (quant_left_CONV "c");
  EXISTS_TAC `n':num->num`;
  REPEAT GEN_TAC;
  USE 2 ((SPEC `j:num`));
  UND 2;
  DISCH_ALL_TAC;
  USE 8 (SPEC `i:num`);
  UND 8;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[euclid1_abs];
  REWRITE_TAC[proj;o_DEF];
  CONV_TAC (quant_left_CONV "c");
  DISCH_THEN CHOOSE_TAC;
  ABBREV_TAC `t = (\u. (if (u <| n) then (c u) else (0)))`;
  SUBGOAL_TAC `?M. (!j. (t:num->num) j <=| M)`;
  MATCH_MP_TAC max_num_sequence;
  EXISTS_TAC `n:num`;
  GEN_TAC;
  EXPAND_TAC "t";
  COND_CASES_TAC;
  ASM_MESON_TAC[ARITH_RULE `m <| n ==> ~(n <= m)`];
  REWRITE_TAC[];
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `M:num`;
  GEN_TAC;
  ALL_TAC; (* #set "CE3"; *)
  DISCH_TAC;
  MATCH_MP_TAC REAL_POW_2_LT;
  CONJ_TAC;
  MATCH_MP_TAC SQRT_POS_LE;
  REWRITE_TAC[REAL_SUM_SQUARE_POS];
  CONJ_TAC;
  UND 4;
  REAL_ARITH_TAC;
  SIMP_TAC[REAL_SUM_SQUARE_POS;SQRT_POW_2];
  SUBGOAL_TAC `sum (0,n) (\i'. (L i' 0 - f (i:num) i') * (L i' 0 - f i i')) <=. sum (0,n) (\i'. (eps/(&.1 + &.n)) * (eps/(&.1 + &.n)))`;
  MATCH_MP_TAC SUM_LE;
  BETA_TAC;
  GEN_TAC;
  DISCH_ALL_TAC;
  SUBGOAL_TAC `c (r:num) = (t:num->num) r`;
  EXPAND_TAC "t";
  COND_CASES_TAC;
  REFL_TAC;
  ASM_MESON_TAC[ARITH_RULE `n +| 0 = n`];
  DISCH_TAC;
  SUBGOAL_TAC `(abs (L r 0 - f (i:num) (r:num)) < eps/(&.1 + &.n))`;
  USE 7 (SPECL [`r:num`;`i:num`]);
  UND 7;
  DISCH_THEN MATCH_MP_TAC;
  ASM_REWRITE_TAC[];
  USE 9 (SPEC `r:num`);
  JOIN 7 10;
  UND 7;
  REWRITE_TAC[LE_TRANS];
  ALL_TAC; (* "CE4" *)
  ABBREV_TAC `b = eps/(&1 + &n)`;
  ABBREV_TAC `a = (L r 0 - (f:num->num->real) i r)`;
  REWRITE_TAC[GSYM REAL_POW_2];
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS];
  REAL_ARITH_TAC;
  MATCH_MP_TAC (REAL_ARITH `(b <. c)   ==> ((a <=. b) ==> (a <. c))`);
  REWRITE_TAC[SUM_CONST];
  REWRITE_TAC[REAL_MUL_AC;real_div];
  SUBGOAL_TAC `eps pow 2 = eps*eps*(&. 1)`;
  REWRITE_TAC[REAL_POW_2];
  REAL_ARITH_TAC;
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  MATCH_MP_TAC REAL_PROP_LT_LMUL;
  ASM_REWRITE_TAC[];
  MATCH_MP_TAC REAL_PROP_LT_LMUL;
  ASM_REWRITE_TAC[];
  SUBGOAL_TAC `&.0 <. &.1 + &.n `;
  REWRITE_TAC[REAL_OF_NUM_ADD;REAL_OF_NUM_LT];
  ARITH_TAC;
  ALL_TAC; (*  "CE5" *)
  SIMP_TAC[REAL_INV_LT];
  DISCH_TAC;
  REWRITE_TAC[REAL_OF_NUM_ADD;REAL_OF_NUM_LT;REAL_OF_NUM_MUL];
  REWRITE_TAC[ARITH_RULE `(1+n)*(1+n)*1 = 1+n+n+n*n`];
  MATCH_MP_TAC (ARITH_RULE `(0<=a)/\(0<=b) /\(0<1)  ==> (a <| 1 + a + a + b)`);
  CONJ_TAC;
  ARITH_TAC;
  CONJ_TAC;
  ONCE_REWRITE_TAC [ARITH_RULE `0 = n *| 0`];
  REWRITE_TAC[LE_MULT_LCANCEL];
  ARITH_TAC;
  ARITH_TAC;
  ]);;
  (* }}} *)

let subset_sequence = prove_by_refinement(
  `!(X:A->bool) S f. S SUBSET X /\ sequence S f ==>
         sequence X f`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3955:4:subset_sequence:0", {miz|!(X:A->bool) S f. (S SUBSET X /\ sequence S f ==> sequence X f)
proof
  forall X (S :A->bool) f.
      (S :A->bool) SUBSET X /\ IMAGE f (:num) SUBSET (S :A->bool)
      ==> IMAGE f (:num) SUBSET X [sufficient] by SET_TAC [];
qed by REWRITE_TAC [sequence], sufficient;
|miz}))]);;
  (* }}} *)

let subset_cauchy = prove_by_refinement(
  `!(X:A->bool) S d f. S SUBSET X /\ cauchy_seq(S,d) f ==>
         cauchy_seq(X,d) f`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:3965:4:subset_cauchy:0", {miz|!(X:A->bool) S d f. (S SUBSET X /\ cauchy_seq (S,d) f ==> cauchy_seq (X,d) f)
proof
  let X S be A->bool;
  let d be A->A->real;
  let f be num->A;
  S SUBSET X /\
  sequence S f /\
  (forall eps.
       exists n.
           forall i j.
               &0 < eps /\ n <=| i /\ n <=| j ==> d (f i) (f j) < eps)
  ==> sequence X f /\
      (forall eps.
           exists n.
               forall i j.
                   &0 < eps /\ n <=| i /\ n <=| j ==> d (f i) (f j) < eps) [sufficient]
  proof
    assume S SUBSET X /\
    sequence S f /\
    (forall eps.
         exists n.
             forall i j.
                 &0 < eps /\ n <=| i /\ n <=| j ==> d (f i) (f j) < eps) [hyp];
  qed by ASM_MESON_TAC [subset_sequence], hyp;
qed by REWRITE_TAC [cauchy_seq], sufficient;
|miz}))]);;
  (* }}} *)

let complete_closed = prove_by_refinement(
  `!n S. (closed_ (top_of_metric (euclid n,d_euclid)) S) /\
    (S SUBSET (euclid n)) ==>
     (complete (S,d_euclid))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[complete];
  REPEAT GEN_TAC;
  DISCH_ALL_TAC;
  GEN_TAC;
  DISCH_TAC;
  USE 0 (MATCH_MP closed_open);
  UND 0;
  SIMP_TAC[GSYM top_of_metric_unions;metric_euclid];
  DISCH_TAC;
  SUBGOAL_TAC `cauchy_seq(euclid n,d_euclid) f`;
  ASM_MESON_TAC[subset_cauchy];
  DISCH_TAC;
  SUBGOAL_TAC `converge(euclid n,d_euclid) f`;
  ASM_MESON_TAC[complete_euclid;complete];
  REWRITE_TAC[converge];
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `(x:num->real)`;
  ASM_REWRITE_TAC[];
  PROOF_BY_CONTR_TAC;
  SUBGOAL_TAC `~(x IN S) ==> (x IN (euclid n DIFF S))`;
  ASM SET_TAC[];
  DISCH_TAC;
  H_MATCH_MP (HYP "6") (HYP "5");
  USE 0 (REWRITE_RULE[open_DEF]);
  USE 0 (REWRITE_RULE[(MATCH_MP (CONV_RULE (quant_right_CONV "A") top_of_metric_nbd) (SPEC `n:num` metric_euclid))]);
  USE 0 (CONV_RULE (quant_left_CONV "a"));
  USE 0 (SPEC `x:num->real`);
  UND 0;
  ASM_REWRITE_TAC[SUBSET_DIFF];
  ALL_TAC; (* #CC1; *)
  PROOF_BY_CONTR_TAC;
  USE 0 (REWRITE_RULE[]);
  CHO 0;
  USE 0 (REWRITE_RULE[SUBSET;IN_ELIM_THM';open_ball]);
  AND 0;
  AND 4;
  USE 4 (SPEC `r:real`);
  CHO 4;
  H_MATCH_MP (HYP "4") (HYP "8");
  USE 10 (SPEC `n':num`);
  USE 10 (REWRITE_RULE[ARITH_RULE `n <=| n`]);
  USE 0 (SPEC `(f:num->num->real) n'`);
  UND 0;
  USE 9 (REWRITE_RULE[IN]);
  ASM_REWRITE_TAC[];
  SUBGOAL_TAC `(S:(num->real)->bool) ((f:num->num->real) n')`;
  ASM_MESON_TAC[cauchy_seq;sequence_in];
  UND 1;
  ABBREV_TAC `X = euclid n`;
  ABBREV_TAC `a = (f:num->num->real) n'`;
  REWRITE_TAC[IN_DIFF];
  REWRITE_TAC[IN;SUBSET];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Totally bounded metric spaces *)
(* ------------------------------------------------------------------ *)


let totally_bounded = euclid_def `totally_bounded ((X:A->bool),d) =
  (!eps. ?B.  (&.0 <. eps) ==>
    (FINITE B) /\
    (!b. (B b) ==> ?x. b = open_ball(X,d) x eps) /\
    (X = UNIONS B))`;;

let totally_bounded_subset = prove_by_refinement(
  `!(X:A->bool) d S. (metric_space (X,d)) /\ (totally_bounded(X,d))
      /\ (S SUBSET X)  ==>
     (totally_bounded (S,d)) `,
  (* {{{ proof *)

  [
  REPEAT GEN_TAC;
  REWRITE_TAC[totally_bounded];
  DISCH_ALL_TAC;
  GEN_TAC;
  USE 1 (SPEC `eps/(&.2)`);
  CHO 1;
  CONV_TAC (quant_right_CONV "B");
  DISCH_TAC;
  SUBGOAL_TAC `&.0 <. eps ==> &.0 <. eps/(&.2)`;
  DISCH_THEN (fun t-> MP_TAC (ONCE_REWRITE_RULE[GSYM REAL_HALF_DOUBLE] t));
  REWRITE_TAC[REAL_DIV_LZERO];
  REAL_ARITH_TAC;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  (UND 1) THEN (ASM_REWRITE_TAC[]) THEN DISCH_ALL_TAC;
  SUBGOAL_TAC `!b. ?s. (?t. (t IN (b:A->bool) INTER S)) ==> (s IN b INTER S)`;
  GEN_TAC;
  CONV_TAC (quant_left_CONV "t");
  MESON_TAC[IN];
  CONV_TAC (quant_left_CONV "s");
  DISCH_THEN CHOOSE_TAC;
  ALL_TAC; (* #set "TB1"; *)
  EXISTS_TAC `IMAGE (\c. (open_ball ((S:A->bool),d) ((s) c) eps)) (B:(A->bool)->bool)`;
  CONJ_TAC;
  MATCH_MP_TAC FINITE_IMAGE;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  GEN_TAC;
  REWRITE_TAC[IMAGE;IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  DISCH_THEN (X_CHOOSE_TAC `c:A->bool`);
  ASM_MESON_TAC[];
  MATCH_MP_TAC EQ_EXT;
  X_GEN_TAC `u:A`;
  EQ_TAC;
  DISCH_TAC;
  SUBGOAL_TAC `(X:A->bool) (u:A)`;
  ASM_MESON_TAC[SUBSET;IN];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REWRITE_RULE[IN] IN_UNIONS];
  DISCH_THEN (X_CHOOSE_TAC `b:A->bool`);
  USE 7 (SPEC `b:A->bool`);
  REWRITE_TAC[IMAGE];
  REWRITE_TAC[IN_ELIM_THM'];
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x");
  EXISTS_TAC `b:A->bool`;
  EXISTS_TAC `open_ball((S:A->bool),d) (s (b:A->bool)) eps`;
  ASM_REWRITE_TAC[IN];
  REWRITE_TAC[open_ball];
  REWRITE_TAC[IN_ELIM_THM'];
  ALL_TAC; (* #set "TB2"; *)
  SUBGOAL_TAC `(u:A) IN (b INTER S)`;
  REWRITE_TAC[IN_INTER];
  ASM_MESON_TAC[IN];
  UND 7;
  CONV_TAC (quant_left_CONV "t");
  CONV_TAC (quant_left_CONV "t");
  EXISTS_TAC `u:A`;
  DISCH_TAC;
  DISCH_TAC;
  SUBGOAL_TAC `(S:A->bool) ((s:(A->bool)->A) b)`;
  UND 7;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[IN_INTER];
  MESON_TAC[IN];
  DISCH_TAC;
  ASM_REWRITE_TAC[];
  SUBGOAL_TAC `(b:A->bool) ((s:(A->bool)->A) b)`;
  UND 11;
  UND 7;
  REWRITE_TAC[IN_INTER];
  ASM_MESON_TAC[IN];
  ALL_TAC; (* #set "TB3"; *)
  DISCH_TAC;
  AND 9;
  USE 5 (SPEC `b:A->bool`);
  H_MATCH_MP (HYP "5") (HYP "13");
  CHO 14;
  ABBREV_TAC `v = (s:(A->bool)->A) b`;
  COPY 9;
  UND 9;
  UND 12;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  SUBGOAL_TAC `(X x) /\ ((X:A->bool) u) /\ (X v)`;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[SUBSET;IN];
  DISCH_ALL_TAC;
  USE 0 (REWRITE_RULE[metric_space]);
  COPY 16;
  KILL 1;
  KILL 7;
  KILL 11;
  UND 21;
  KILL 6;
  UND 14;
  DISCH_THEN (fun t-> ASSUME_TAC t THEN (REWRITE_TAC[t]));
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  USE 0 (SPECL [`v:A`;`x:A`;`u:A`]);
  UND 0;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  USE 22 (MATCH_MP (REAL_ARITH `(a <=. b + c) ==> !e. (b + c <. e ==> (a <. e))`));
  USE 22 (SPEC `eps:real`);
  UND 22 THEN (DISCH_THEN (MATCH_MP_TAC));
  ASM_REWRITE_TAC[];
  UND 11;
  UND 17;
  MP_TAC (SPEC `eps:real` REAL_HALF_DOUBLE);
  REAL_ARITH_TAC;
  REWRITE_TAC[IMAGE;IN_ELIM_THM'];
  REWRITE_TAC[UNIONS;IN_ELIM_THM'];
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x");
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x");
  X_GEN_TAC `c:A->bool`;
  CONV_TAC (quant_left_CONV "u'");
  GEN_TAC;
  DISCH_ALL_TAC;
  UND 10;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  MESON_TAC[];
  ]);;

  (* }}} *)

let integer_cube_finite = prove_by_refinement(
  `!n N. FINITE { f | (euclid n f) /\
       (!i. (?j. (abs(f i) = &.j) /\ (j <=| N)))}`,
  (* {{{ proof *)

  [
  REP_GEN_TAC;
  ABBREV_TAC `fs = FUN {m | m <| n} {x |  ?j. (abs x = &.j) /\ (j <=| N)}`;
  ABBREV_TAC `gs = { f | (euclid n f) /\ (!i. (?j. (abs(f i) = &.j) /\ (j <=| N)))}`;
  SUBGOAL_TAC `FINITE (fs:(num->real)->bool)`;
  EXPAND_TAC "fs";
  MP_TAC(prove(`!(a:num->bool) (b:real->bool). FINITE a /\ FINITE b ==> (FINITE (FUN a b))`,MESON_TAC[HAS_SIZE;FUN_SIZE]));
  DISCH_THEN MATCH_MP_TAC;
  REWRITE_TAC[interval_finite;FINITE_NUMSEG_LT];
  DISCH_TAC;
  ABBREV_TAC `G = (\ u. (\ j. if (n <=| j) then (&.0) else (u j)))`;
  SUBGOAL_TAC `FINITE { y | ?x. x IN fs /\ (y:(num->real) = G (x:num->real))}`;
  MATCH_MP_TAC FINITE_IMAGE_EXPAND;
  ASM_REWRITE_TAC[];
  SUBGOAL_TAC `!a b. ((a:(num->real)->bool) = b) ==> (FINITE a ==> FINITE b)`;
  REP_GEN_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  DISCH_THEN (fun t-> MATCH_MP_TAC t);
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  EXPAND_TAC "gs";
  REWRITE_TAC[IN_ELIM_THM'];
  EXPAND_TAC "fs";
  REWRITE_TAC[FUN;IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  EQ_TAC;
  DISCH_THEN (CHOOSE_TAC );
  SUBGOAL_TAC `euclid n x`;
  REWRITE_TAC[euclid];
  GEN_TAC;
  AND 4;
  UND 4;
  EXPAND_TAC "G";
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  DISCH_TAC THEN (ASM_REWRITE_TAC[]);
  GEN_TAC;
  AND 4;
  EXPAND_TAC "G";
  COND_CASES_TAC;
  REDUCE_TAC;
  EXISTS_TAC `0`;
  REDUCE_TAC;
  AND 6;
  USE 8 (SPEC `i:num`);
  ASM_MESON_TAC[ARITH_RULE `~(n <=| i) ==> (i <| n)`];
  DISCH_ALL_TAC;
  EXISTS_TAC `\p. (if (p <| n) then ((x:num->real) p) else (CHOICE UNIV))`;
  CONJ_TAC;
  REWRITE_TAC[SUPP;SUBSET;IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  CONJ_TAC;
  GEN_TAC;
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  UND 5;
  MESON_TAC[];
  GEN_TAC;
  COND_CASES_TAC;
  REWRITE_TAC[];
  REWRITE_TAC[];
  MATCH_MP_TAC EQ_EXT;
  X_GEN_TAC `q:num`;
  EXPAND_TAC "G";
  COND_CASES_TAC;
  ASM_MESON_TAC[euclid];
  USE 6 (MATCH_MP (ARITH_RULE `~(n <=| q) ==> (q <| n)`));
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

let FINITE_scaled_lattice = prove_by_refinement(
  `!n N s. (&.0 <. s) ==> FINITE {x | euclid n x /\ (!i. (?j. abs(x i) = s*(&.j)) /\ (abs(x i) <=. (&.N) ) ) }`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  ABBREV_TAC `map  = ( *# ) s`;
  ASSUME_TAC REAL_ARCH_SIMPLE;
  USE 2 (SPEC `inv(s)*(&.N)`);
  UND 2 THEN (DISCH_THEN (X_CHOOSE_TAC `M:num`));
  ASSUME_TAC integer_cube_finite;
  USE 3 (SPECL [`n:num`;`M:num`]);
  USE 3 (MATCH_MP (ISPEC `map:(num->real)->(num->real)` FINITE_IMAGE_EXPAND));
  UND 3;
  MATCH_MP_TAC (prove_by_refinement (`!a b. ((b:A->bool) SUBSET a) ==> (FINITE a ==> FINITE b)`,[MESON_TAC[FINITE_SUBSET]]));
  REWRITE_TAC[SUBSET];
  X_GEN_TAC `c:num->real`;
  REWRITE_TAC[IN_ELIM_THM'];
  EXPAND_TAC "map";
  DISCH_ALL_TAC;
  EXISTS_TAC `inv(s) *# c`;
  REWRITE_TAC[euclid_scale_act];
  ASM_SIMP_TAC[euclid_scale_closure];
  WITH 0 (MATCH_MP (REAL_ARITH `&.0 < s ==> ~(s = &.0)`));
  ASM_SIMP_TAC[REAL_MUL_RINV];
  CONJ_TAC;
  GEN_TAC;
  USE 4 (SPEC `i:num`);
  AND 4;
  CHO 6;
  REWRITE_TAC[euclid_scale;REAL_ABS_MUL;REAL_ABS_INV];
  SUBGOAL_TAC `abs s = s`;
  UND 0;
  REAL_ARITH_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  EXISTS_TAC `j:num`;
  ALL_TAC; (* save_goal "C" *)
  SUBCONJ_TAC;
  ASM_REWRITE_TAC[];
  UND 5;
  REWRITE_TAC[GSYM (CONJUNCT1 (CONJUNCT2 (REAL_MUL_AC)))];
  SIMP_TAC[REAL_MUL_LINV];
  REAL_ARITH_TAC;
  DISCH_TAC;
  REWRITE_TAC[GSYM REAL_OF_NUM_LE];
  USE 7 (GSYM);
  UND 7 THEN DISCH_THEN (fun t-> REWRITE_TAC[t]);
  USE 0 (MATCH_MP REAL_LT_INV);
  ABBREV_TAC `s' = inv(s)`;
  USE 0 (MATCH_MP (REAL_ARITH `&.0 < s' ==> &.0 <=. s'`));
  JOIN 0 4;
  USE 0 (MATCH_MP REAL_LE_LMUL);
  JOIN 0 2;
  UND 0;
  REAL_ARITH_TAC;
  REWRITE_TAC[euclid_scale_one];
  ]);;

  (* }}} *)

let totally_bounded_cube = prove_by_refinement(
  `!n N. totally_bounded
        ({x | euclid n x /\ (!i. abs(x i) <=. (&.N))},d_euclid)`,
  (* {{{ proof *)
  [
  REP_GEN_TAC;
  REWRITE_TAC[totally_bounded];
  GEN_TAC;
  CONV_TAC (quant_right_CONV "B");
  DISCH_TAC;
  ABBREV_TAC `cent = {x | euclid n x /\ (!i. (?j. abs(x i) = (eps/(&.n+. &.1))*(&.j)) /\ (abs(x i) <=. (&.N) ) ) }`;
  SUBGOAL_TAC `&.0 <. (&.n +. &.1)`;
  REDUCE_TAC;
  ARITH_TAC;
  DISCH_TAC;
  ABBREV_TAC `s = eps/(&.n +. &.1)`;
  SUBGOAL_TAC `&.0 < s`;
  EXPAND_TAC "s";
  ASM_SIMP_TAC[REAL_LT_DIV];
  DISCH_TAC;
  SUBGOAL_TAC `FINITE (cent:(num->real)->bool)`;
  EXPAND_TAC "cent";
  ASM_SIMP_TAC[FINITE_scaled_lattice];
  DISCH_TAC;
  ABBREV_TAC `cube = {x | euclid n x /\ (!i. abs(x i) <=. (&.N))}`;
  EXISTS_TAC `IMAGE (\c. open_ball(cube,d_euclid) c eps) cent`;
  SUBCONJ_TAC;
  ASM_MESON_TAC[FINITE_IMAGE];
  DISCH_TAC;
  SUBCONJ_TAC;
  GEN_TAC;
  REWRITE_TAC[IMAGE;IN_ELIM_THM'];
  ASM_MESON_TAC[];
  DISCH_TAC;
  ALL_TAC; (* # TB1; *)
  SUBGOAL_TAC `cent SUBSET (cube:(num->real)->bool)`;
  REWRITE_TAC[SUBSET];
  EXPAND_TAC "cent";
  EXPAND_TAC "cube";
  REWRITE_TAC[IN_ELIM_THM'];
  MESON_TAC[];
  DISCH_TAC;
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  EQ_TAC;
  DISCH_TAC;
  REWRITE_TAC[UNIONS;IN_IMAGE;IN_ELIM_THM'];
  ASSUME_TAC REAL_ARCH_LEAST;
  USE 11 (SPEC `s:real`);
  UND 11 THEN (ASM_REWRITE_TAC[]) THEN DISCH_TAC;
  USE 11 (CONV_RULE (quant_left_CONV "n"));
  USE 11 (CONV_RULE (quant_left_CONV "n"));
  UND 11 THEN (DISCH_THEN (X_CHOOSE_TAC `cs:real->num`));
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x'");
  ABBREV_TAC `cx = \ (i:num) . if (&.0 <=. (x i)) then &(cs (x i))* s else --. (&.(cs (--. (x i))) * s )`;
  EXISTS_TAC `cx:num->real`;
  EXISTS_TAC `open_ball(cube,d_euclid) cx eps`;
  ASM_REWRITE_TAC[];
  ALL_TAC; (* # TB2; *)
  SUBGOAL_TAC `euclid n x`;
  UND 10;
  EXPAND_TAC "cube";
  REWRITE_TAC[IN_ELIM_THM'];
  MESON_TAC[];
  DISCH_TAC;
  SUBGOAL_TAC `cx IN (euclid n)`;
  REWRITE_TAC[IN;euclid;];
  DISCH_ALL_TAC;
  EXPAND_TAC "cx";
  UND 13;
  REWRITE_TAC[euclid];
  DISCH_THEN (fun t-> MP_TAC(SPEC `m:num` t));
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  REDUCE_TAC;
  USE 11 (SPEC `&.0`);
  UND 11;
  REDUCE_TAC;
  ABBREV_TAC `(a:num) = (cs (&.0))`;
  SUBGOAL_TAC `&.0 <=. &.a *s`;
  REWRITE_TAC[REAL_MUL_NN];
  DISJ1_TAC;
  REDUCE_TAC;
  UND 4;
  REAL_ARITH_TAC;
  ABBREV_TAC `q = (&.a)*. s`;
  REAL_ARITH_TAC;
  DISCH_TAC;
  ALL_TAC; (* # TB3; *)
  SUBCONJ_TAC;
  EXPAND_TAC "cent";
  REWRITE_TAC[IN_ELIM_THM'];
  USE 14 (REWRITE_RULE[IN]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  EXPAND_TAC "cx";
  BETA_TAC;
  COND_CASES_TAC;
  SUBCONJ_TAC;
  EXISTS_TAC `((cs:real->num) (x (i:num)))`;
  REWRITE_TAC[REAL_ABS_MUL];
  REDUCE_TAC;
  REWRITE_TAC[REAL_MUL_AC];
  AP_THM_TAC;
  AP_TERM_TAC;
  UND 4;
  REAL_ARITH_TAC;
  DISCH_TAC;
  ALL_TAC; (* # TB4; *)
  SUBGOAL_TAC `(&.0 <=. &.(cs ((x:num->real) i)) * s)`;
  REWRITE_TAC[REAL_MUL_NN];
  DISJ1_TAC;
  REDUCE_TAC;
  UND 4 THEN REAL_ARITH_TAC;
  DISCH_THEN (fun t-> MP_TAC (REWRITE_RULE[GSYM REAL_ABS_REFL] t));
  DISCH_THEN (fun t-> REWRITE_TAC [t]);
  USE 11 (SPEC `(x:num->real) i`);
  UND 11;
  ASM_REWRITE_TAC [];
  UND 10;
  EXPAND_TAC "cube";
  REWRITE_TAC [IN_ELIM_THM'];
  DISCH_THEN (fun t -> ASSUME_TAC (CONJUNCT2 t));
  USE 10 (SPEC `i:num`);
  UND 10;
  ASSUME_TAC(prove(`&.0 <= x ==> (abs x = x)`,MESON_TAC[REAL_ABS_REFL]));
  ASM_SIMP_TAC[];
  MESON_TAC[REAL_LE_TRANS];
  ALL_TAC ; (* #TB5; *)
  REWRITE_TAC[REAL_ABS_NEG];
  SUBCONJ_TAC;
  EXISTS_TAC `((cs:real->num) (--. (x (i:num))))`;
  REWRITE_TAC [REAL_ABS_MUL];
  REDUCE_TAC;
  ASSUME_TAC(prove(`&.0 <= x ==> (abs x = x)`,MESON_TAC[REAL_ABS_REFL]));
  ASSUME_TAC(REAL_ARITH `&.0 < x ==> &. 0 <=. x`);
  ASM_SIMP_TAC[];
  REWRITE_TAC [REAL_MUL_AC];
  DISCH_TAC;
  USE 11 (SPEC `--. (x (i:num))`);
  UND 11;
  ASSUME_TAC (REAL_ARITH `!x. ~(&.0 <= x) ==> (&.0 <= --. x)`);
  ASM_SIMP_TAC[];
  UND 10;
  EXPAND_TAC "cube";
  REWRITE_TAC[IN_ELIM_THM'];
  DISCH_THEN (fun t -> ASSUME_TAC (CONJUNCT2 t));
  USE 10 (SPEC `i:num`);
  UND 10;
  MP_TAC(prove(`!v. (-- v <=. abs(v))`,REAL_ARITH_TAC));
  REWRITE_TAC [REAL_ABS_MUL];
  REDUCE_TAC;
  ASSUME_TAC(prove(`&.0 <= x ==> (abs x = x)`,MESON_TAC[REAL_ABS_REFL]));
  ASSUME_TAC(REAL_ARITH `&.0 < x ==> &. 0 <=. x`);
  ASM_SIMP_TAC[];
  MESON_TAC[REAL_LE_TRANS];
  ALL_TAC;  (* #TB6; *)
  DISCH_TAC;
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 15;
  UND 9;
  REWRITE_TAC[SUBSET;IN];
  MESON_TAC[];
  SUBGOAL_TAC `d_euclid cx x <= sqrt(&.n)*s`;
  MATCH_MP_TAC D_EUCLID_BOUND;
  USE 14 (REWRITE_RULE[IN]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  EXPAND_TAC "cx";
  BETA_TAC;
  ASSUME_TAC (REAL_ARITH `!x a b. a <=. x /\ x <. b ==> abs(a - x) <= b -a`);
  SUBGOAL_TAC `!x. &.0 <=. x ==> abs(&.(cs x)*.s -. x) <=. s`;
  DISCH_ALL_TAC;
  USE 11 (SPEC `x':real`);
  H_MATCH_MP (HYP "11") (HYP "17");
  H_MATCH_MP (HYP "16") (HYP "18");
  USE 19 (REWRITE_RULE [GSYM REAL_SUB_RDISTRIB]);
  ALL_TAC; (* # TB7; *)
  USE 19 (CONV_RULE REDUCE_CONV);
  ASM_REWRITE_TAC [];
  DISCH_TAC;
  COND_CASES_TAC;
  ASM_MESON_TAC[];
  REWRITE_TAC[REAL_ARITH `--x - y = --(x+.y)`;REAL_ABS_NEG];
  REWRITE_TAC[REAL_ARITH `x+. y = (x -. (--. y))`];
  ASM_MESON_TAC[REAL_ARITH `!u. ~(&.0 <=. u) ==> (&.0 <=. (--. u))`];
  ALL_TAC; (* # TB8; *)
  MATCH_MP_TAC(REAL_ARITH `b < c ==> ((a<=b) ==> (a < c))`);
  EXPAND_TAC "s";
  REWRITE_TAC[real_div;REAL_MUL_AC];
  MATCH_MP_TAC(REAL_ARITH`(t < e *(&.1)) ==> (t <. e)`);
  MATCH_MP_TAC (REAL_LT_LMUL);
  ASM_REWRITE_TAC[];
  ASSUME_TAC REAL_PROP_LT_LCANCEL ;
  USE 16 (SPEC `&.n +. &.1`);
  UND 16;
  DISCH_THEN (MATCH_MP_TAC);
  REDUCE_TAC;
  SUBGOAL_TAC `~(&.(n+1) = &.0)`;
  REDUCE_TAC;
  ARITH_TAC;
  REWRITE_TAC[REAL_ARITH`a*b*c = (a*b)*c`];
  ALL_TAC; (* # TB8; *)
  SIMP_TAC[REAL_MUL_RINV];
  REDUCE_TAC;
  DISCH_TAC;
  CONJ_TAC;
  ARITH_TAC;
  SQUARE_TAC;
  SUBCONJ_TAC;
  MATCH_MP_TAC SQRT_POS_LE;
  REDUCE_TAC;
  DISCH_TAC;
  SUBCONJ_TAC;
  REDUCE_TAC;
  DISCH_TAC;
  SUBGOAL_TAC `&.0 <=. &.n`;
  REDUCE_TAC;
  SIMP_TAC[prove(`!x. (&.0 <=. x) ==> (sqrt(x) pow 2 = x)`,MESON_TAC[SQRT_POW2])];
  DISCH_TAC;
  REWRITE_TAC[REAL_POW_2];
  REDUCE_TAC;
  REWRITE_TAC[LEFT_ADD_DISTRIB;RIGHT_ADD_DISTRIB];
  REDUCE_TAC;
  ABBREV_TAC `m = n*|n +| n`;
  ARITH_TAC;
  ALL_TAC; (* # TB9;  *)
  REWRITE_TAC[UNIONS;IN_IMAGE;IN_ELIM_THM'];
  DISCH_THEN CHOOSE_TAC;
  AND 10;
  CHO 11;
  AND 11;
  UND 10;
  ASM_REWRITE_TAC[];
  MP_TAC (ISPEC `cube:(num->real)->bool` open_ball_subset);
  REWRITE_TAC[SUBSET];
  REWRITE_TAC[IN];
  MESON_TAC[];
  ]);;
  (* }}} *)

let center_FINITE = prove_by_refinement(
  `!X d  . metric_space ((X:A->bool),d) /\ (totally_bounded (X,d))
   ==> (!eps. (&.0 < eps) ==> (?C. (C SUBSET X) /\ (FINITE C) /\ (X = UNIONS (IMAGE (\x. open_ball(X,d) x eps) C))))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[totally_bounded];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  USE 1 (SPEC `eps:real`);
  CHO 1;
  REWR 1;
  AND 1;
  AND 1;
  USE 4 (CONV_RULE ((quant_left_CONV "x")));
  USE 4 (CONV_RULE ((quant_left_CONV "x")));
  CHO 4;
  ABBREV_TAC `C'={z | (X (z:A)) /\ (?b. (B (b:A->bool)) /\ (z = x b))}`;
  EXISTS_TAC `C':A->bool`;
  SUBCONJ_TAC;
  EXPAND_TAC"C'";
  REWRITE_TAC[SUBSET;IN_ELIM_THM'];
  REWRITE_TAC[IN];
  MESON_TAC[];
  DISCH_TAC;
  CONJ_TAC;
  SUBGOAL_TAC `C' SUBSET (IMAGE (x:(A->bool)->A) B)`;
  EXPAND_TAC"C'";
  REWRITE_TAC[SUBSET;IN_IMAGE;IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  MESON_TAC[IN];
  DISCH_TAC;
  SUBGOAL_TAC `FINITE (IMAGE (x:(A->bool)->A) B)`;
  ASM_MESON_TAC[FINITE_IMAGE];
  ASM_MESON_TAC[FINITE_SUBSET];
  ALL_TAC; (* #g1; *)
  (ASM (GEN_REWRITE_TAC LAND_CONV)) [];
  ( (GEN_REWRITE_TAC LAND_CONV)) [UNIONS_DELETE];
  AP_TERM_TAC;
  MATCH_MP_TAC EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[DELETE;IN_ELIM_THM';IMAGE];
  EXPAND_TAC "C'";
  REWRITE_TAC[IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  EQ_TAC;
  DISCH_ALL_TAC;
  USE 4 (SPEC `x':A->bool`);
  CONV_TAC (quant_left_CONV "b");
  CONV_TAC (quant_left_CONV "b");
  CONV_TAC (quant_left_CONV "b");
  EXISTS_TAC `x':(A->bool)`;
  EXISTS_TAC `(x:(A->bool)->A) x'`;
  REWRITE_TAC[];
  USE 7 (REWRITE_RULE[IN]);
  H_MATCH_MP (HYP "4") (HYP"7");
  ALL_TAC; (* #g2 *)
  ABBREV_TAC `a = (x:(A->bool)->A) x'`;
  KILL 1;
  ASM_REWRITE_TAC[];
  UND 8;
  ASM_REWRITE_TAC[];
  MESON_TAC[open_ball_empty;IN];
  ALL_TAC; (* #g3 *)
  DISCH_THEN CHOOSE_TAC;
  UND 7;
  DISCH_ALL_TAC;
  CHO 8;
  AND 8;
  CONJ_TAC;
  KILL 1;
  ASM_REWRITE_TAC[];
  KILL 9;
  USE 4 (SPEC `b:A->bool`);
  REWR 1;
  ASM_MESON_TAC[IN];
  KILL 1;
  ASM_REWRITE_TAC[];
  UND 7;
  ASM_REWRITE_TAC[];
  ABBREV_TAC `a = (x:(A->bool)->A) b`;
  DISCH_TAC;
  JOIN 2 7;
  JOIN 0 2;
  USE 0 (MATCH_MP open_ball_nonempty);
  UND 0;
  ABBREV_TAC `E= open_ball(X,d) (a:A) eps `;
  MESON_TAC[IN;EMPTY];
  ]);;
  (* }}} *)

let open_ball_dist = prove_by_refinement(
  `!X d x y r. (open_ball(X,d) x r y) ==> (d (x:A) y <. r)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:4660:4:open_ball_dist:0", {miz|!(X:A->bool) d x y r. (open_ball (X,d) x r y ==> d x y < r)
proof
  forall (X :A->bool) d x y r.
      (X :A->bool) x /\ (X :A->bool) y /\ d x y < r ==> d x y < r [sufficient]
  proof
    let X be A->bool;
    let d be A->A->real;
    let x y be A;
    let r be real;
    assume X x /\ X y /\ d x y < r [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [open_ball; IN_ELIM_THM'], sufficient;
|miz}))]);;
  (* }}} *)

let totally_bounded_bounded = prove_by_refinement(
  `!(X:A->bool) d. metric_space(X,d) /\ totally_bounded (X,d) ==>
    (?a r. X SUBSET (open_ball(X,d) a r))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  COPY 0;
  JOIN 0 1;
  USE 0 (MATCH_MP center_FINITE);
  USE 0 (SPEC `&.1`);
  USE 0 (CONV_RULE REDUCE_CONV);
  CHO 0;
  EXISTS_TAC `CHOICE (X:A->bool)`;
  ASM_CASES_TAC `(X:A->bool) = EMPTY`;
  ASM_REWRITE_TAC[EMPTY_SUBSET];
  USE 1 (MATCH_MP CHOICE_DEF);
  UND 0 THEN DISCH_ALL_TAC;
  ABBREV_TAC `(dset:real->bool) = IMAGE (\c. (d (CHOICE (X:A->bool)) (c:A))) C`;
  SUBGOAL_TAC `FINITE (dset:real->bool)`;
  EXPAND_TAC"dset";
  MATCH_MP_TAC FINITE_IMAGE;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  USE 6 (MATCH_MP real_FINITE);
  CHO 6;
  EXISTS_TAC `a +. &.1`;
  REWRITE_TAC[SUBSET];
  GEN_TAC;
  REWRITE_TAC[open_ball;IN_ELIM_THM'];
  UND 1;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  UND 4;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  (* ASM (GEN_REWRITE_TAC LAND_CONV) []; *)
  USE 4(REWRITE_RULE[UNIONS;IN_IMAGE;IN_ELIM_THM']);
  USE 4(fun t -> AP_THM t `x:A`);
  UND 1;
  DISCH_THEN (fun t-> ((MP_TAC t) THEN (ASM_REWRITE_TAC[])) THEN ASSUME_TAC t);
  DISCH_TAC;
  USE 8 (REWRITE_RULE[IN_ELIM_THM']);
  CHO 8;
  AND 8;
  USE 9 (CONV_RULE NAME_CONFLICT_CONV);
  CHO 9;
  ALL_TAC; (* # "tbb"; *)
  REWR 8;
  USE 8(REWRITE_RULE[IN]);
  USE 8 (MATCH_MP open_ball_dist);
  AND 9;
  SUBGOAL_TAC `d (CHOICE (X:A->bool)) (x':A) IN (dset:real->bool)`;
  EXPAND_TAC"dset";
  REWRITE_TAC[IN_IMAGE];
  ASM_MESON_TAC[];
  DISCH_TAC;
  H_MATCH_MP (HYP"6") (HYP"11");
  USE 2 (REWRITE_RULE[metric_space]);
  USE 2 (SPECL[`(CHOICE (X:A->bool))`;`(x':A)`;`x:A`]);
  KILL 4;
  REWR 2;
  SUBGOAL_TAC `(X:A->bool) x'`;
  UND 9;
  UND 0;
  SET_TAC[IN;SUBSET];
  DISCH_TAC;
  REWR 2;
  UND 2 THEN DISCH_ALL_TAC;
  UND 8;
  UND 12;
  UND 15;
  ARITH_TAC;
  ]);;
  (* }}} *)

let subsequence_rec = prove_by_refinement(
  `!(X:A->bool) d f C s n r.
   metric_space(X,d) /\ (totally_bounded(X,d)) /\ (sequence X f) /\
   (C SUBSET X) /\ (&.0 < r) /\
   (~FINITE{j| C (f j)} /\ C(f s) /\ (!x y. (C x /\ C y) ==>
       d x y <. r*twopow(--: (&:n)))) ==>
   (? C' s'. ((C' SUBSET C) /\ (s < s') /\
   (~FINITE{j| C' (f j)} /\ C'(f s') /\ (!x y. (C' x /\ C' y) ==>
        d x y <. r*twopow(--: (&:(SUC n)))))))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  USE 1 (REWRITE_RULE[totally_bounded]);
  USE 1 (SPEC `r*twopow(--: (&:(n+| 2)))`);
  CHO 1;
  ASSUME_TAC twopow_pos;
  USE 8 (SPEC `--: (&: (n+| 2))`);
  ALL_TAC; (* ## need a few lines here to match Z8 with Z1. *)
  COPY 4;
  JOIN 9 8;
  USE 8 (MATCH_MP REAL_LT_MUL);
  REWR 1;
  UND 1 THEN DISCH_ALL_TAC;
  ALL_TAC ; (* "sr1"  OK TO HERE *)
  ASSUME_TAC (ISPECL [`UNIV:num->bool`;`f:num->A`;`B:(A->bool)->bool`;`C:A->bool`] INFINITE_PIGEONHOLE);
  UND 11;
  ASM_SIMP_TAC[UNIV];
  H_REWRITE_RULE[HYP "10"] (HYP "3");
  ASM_REWRITE_TAC [];
  DISCH_THEN CHOOSE_TAC;
  EXISTS_TAC `C INTER (b:A->bool)`;
  CONV_TAC (quant_right_CONV "s'");
  SUBCONJ_TAC;
  REWRITE_TAC[INTER_SUBSET];
  DISCH_TAC;
  AND 12;
  ASM_REWRITE_TAC[];
  SUBGOAL_TAC `~(FINITE ({i | (C INTER b) ((f:num->A) i)} INTER {i | s <| i}))`;
  PROOF_BY_CONTR_TAC;
  (USE 15) (REWRITE_RULE[]);
  USE 15 (MATCH_MP num_above_finite);
  UND 12;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ABBREV_TAC `J = ({i | (C INTER b) ((f:num->A) i)} INTER {i | s <| i})`;
  EXISTS_TAC `CHOICE (J:num->bool)`; (* ok to here *)
  SUBGOAL_TAC `J (CHOICE (J:num->bool))`;
  MATCH_MP_TAC (REWRITE_RULE [IN] CHOICE_DEF);
  PROOF_BY_CONTR_TAC;
  USE 17 (REWRITE_RULE[]);
  H_REWRITE_RULE[(HYP "17")] (HYP "15");
  UND 18;
  REWRITE_TAC[FINITE_RULES];
  ALL_TAC; (* "sr2" *)
  ABBREV_TAC `s' = (CHOICE (J:num->bool))`;
  EXPAND_TAC "J";
  REWRITE_TAC[INTER;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  KILL 5 THEN (KILL 2) THEN (KILL 1) THEN (KILL 13) THEN (KILL 12);
  SUBGOAL_TAC `(X x) /\ (X (y:A))`;
  UND 21 THEN UND 23 THEN UND 3;
  MESON_TAC[SUBSET;IN];
  USE 9 (SPEC `b:A->bool`);
  H_REWRITE_RULE[HYP "14"] (HYP "1");
  CHO 2;
  ALL_TAC; (* #"gg1" *)
  JOIN 22 24;
  JOIN 0 5;
  H_REWRITE_RULE[(HYP "2")] (HYP "0");
  USE 5 (REWRITE_RULE[IN]);
  USE 5 (MATCH_MP BALL_DIST);
  DISCH_ALL_TAC;
  UND 5;
  MATCH_MP_TAC (REAL_ARITH `(b = c) ==> ((a<. b) ==> (a<c))`);
  ALL_TAC;  (* insert here *)
  REWRITE_TAC[REAL_MUL_ASSOC];
  REWRITE_TAC[REAL_ARITH `&.2 *.r = r*. (&.2)`];
  REWRITE_TAC[GSYM REAL_MUL_ASSOC];
  REWRITE_TAC[REAL_EQ_LMUL];
  USE 4 (MATCH_MP (REAL_ARITH `&.0 <. r ==> ~(r = &.0)`));
  ASM_REWRITE_TAC[];
  REWRITE_TAC[TWOPOW_NEG];
  REWRITE_TAC[ARITH_RULE `(n+|2) = 1 + (SUC n)`];
  REWRITE_TAC[REAL_POW_ADD;REAL_INV_MUL];
  REWRITE_TAC [REAL_MUL_ASSOC];
  REWRITE_TAC[REAL_INV2;REAL_POW_1];
  REDUCE_TAC;
  ]);;
  (* }}} *)

let sequence_subseq = prove_by_refinement(
  `!(X:A->bool) f (ss:num->num). (sequence X f) ==>
    (sequence X (f o ss))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:4837:4:sequence_subseq:0", {miz|!(X:A->bool) f ss. (sequence X f ==> sequence X (f o ss))
proof
  (((!) :((A->bool)->bool)->bool)
   (\(X :A->bool).
    (((!) :((num->A)->bool)->bool)
     (\(f :num->A).
      (((!) :((num->num)->bool)->bool)
       (\(ss :num->num).
        ((((==>) :bool->bool->bool)
          (((!) :(A->bool)->bool)
           (\(x :A).
            ((((==>) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(x' :num).
                ((((=) :A->A->bool) (x :A)) ((f :num->A) (x' :num))))))
             ((X :A->bool) (x :A))))))
         (((!) :(A->bool)->bool)
          (\(x :A).
           ((((==>) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(x' :num).
               ((((=) :A->A->bool) (x :A))
                ((f :num->A) ((ss :num->num) (x' :num)))))))
            ((X :A->bool) (x :A)))))))))))) [sufficient2] by MESON_TAC [];
  (((!) :((A->bool)->bool)->bool)
   (\(X :A->bool).
    (((!) :((num->A)->bool)->bool)
     (\(f :num->A).
      (((!) :((num->num)->bool)->bool)
       (\(ss :num->num).
        ((((==>) :bool->bool->bool)
          (((!) :(A->bool)->bool)
           (\(x :A).
            ((((==>) :bool->bool->bool)
              (((?) :(num->bool)->bool)
               (\(x' :num).
                ((((=) :A->A->bool) (x :A)) ((f :num->A) (x' :num))))))
             ((((IN) :A->(A->bool)->bool) (x :A)) (X :A->bool))))))
         (((!) :(A->bool)->bool)
          (\(x :A).
           ((((==>) :bool->bool->bool)
             (((?) :(num->bool)->bool)
              (\(x' :num).
               ((((=) :A->A->bool) (x :A))
                ((f :num->A) ((ss :num->num) (x' :num)))))))
            ((((IN) :A->(A->bool)->bool) (x :A)) (X :A->bool)))))))))))) [sufficient] by REWRITE_TAC [IN], sufficient2;
qed by REWRITE_TAC [sequence; IMAGE; IN_UNIV; SUBSET; IN_ELIM_THM'; o_DEF], sufficient;
|miz}))]);;
  (* }}} *)

let cauchy_subseq = prove_by_refinement(
  `!(X:A->bool) d f. ((metric_space(X,d))/\(totally_bounded(X,d)) /\
        (sequence X f)) ==>
     (?ss. (subseq ss) /\ (cauchy_seq(X,d) (f o ss)))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  COPY 0 THEN COPY 1;
  JOIN 4 3;
  USE 3 (MATCH_MP totally_bounded_bounded);
  CHO 3;
  CHO 3;
  ALL_TAC; (* {{{ xxx *)
  ALL_TAC; (* make r pos *)
  ASSUME_TAC (REAL_ARITH `r <. (&.1 + abs(r))`);
  ASSUME_TAC (REAL_ARITH `&.0 <. (&.1 + abs(r))`);
  ABBREV_TAC (`r' = &.1 +. abs(r)`);
  SUBGOAL_TAC `open_ball(X,d) a r SUBSET open_ball(X,d) (a:A) r'`;
  ASM_SIMP_TAC[open_ball_nest];
  DISCH_TAC;
  JOIN 3 7;
  USE 3 (MATCH_MP SUBSET_TRANS);
  KILL 6;
  KILL 4;
  ALL_TAC; (* "cs1" *)
  SUBGOAL_TAC `( !(x:A) y.  (X x) /\ (X y) ==> (d x y <. &.2 *. r'))`;
  DISCH_ALL_TAC;
  USE 3 (REWRITE_RULE[SUBSET;IN]);
  COPY 3;
  USE 7 (SPEC `x:A`);
  USE 3 (SPEC `y:A`);
  H_MATCH_MP (HYP "3") (HYP "6");
  H_MATCH_MP (HYP "7") (HYP "4");
  JOIN 9 8;
  JOIN 0 8;
  USE 0 (MATCH_MP BALL_DIST);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ABBREV_TAC `cond = (\ ((C:A->bool),(s:num)) n. ~FINITE{j| C (f j)} /\ (C(f s)) /\ (!x y. (C x /\ C y) ==> d x y <. (&.2*.r')*. twopow(--: (&:n))))`;
  ABBREV_TAC `R = (&.2)*r'`;
  ALL_TAC ; (* 0 case of recursio *)
  ALL_TAC; (* cs2 *)
  SUBGOAL_TAC ` (X SUBSET X) /\ (cond ((X:A->bool),0) 0)`;
  REWRITE_TAC[SUBSET_REFL];
  EXPAND_TAC "cond";
  CONV_TAC (TOP_DEPTH_CONV  GEN_BETA_CONV);
  USE 2 (REWRITE_RULE[sequence;SUBSET;IN_IMAGE;IN_UNIV]);
  USE 2 (REWRITE_RULE[IN]);
  USE 2 (CONV_RULE (NAME_CONFLICT_CONV));
  SUBGOAL_TAC `!x. X((f:num->A) x)`;
  ASM_MESON_TAC[];
  REDUCE_TAC;
  REWRITE_TAC[TWOPOW_0] THEN REDUCE_TAC;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  SUBGOAL_TAC `{ j | (X:A->bool) (f j) } = (UNIV:num->bool)`;
  MATCH_MP_TAC EQ_EXT;
  REWRITE_TAC[IN_ELIM_THM;UNIV];
  ASM_REWRITE_TAC[];
  DISCH_THEN REWRT_TAC;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[num_infinite];
  ALL_TAC; (* #save_goal "cs3" *)
  SUBGOAL_TAC `&.0 <. R`;
  EXPAND_TAC "R";
  UND 5;
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  SUBGOAL_TAC `!cs n. ?cs' . (FST cs SUBSET X) /\ (cond cs n)==>( (FST cs' SUBSET (FST cs)) /\(SND cs <| ((SND:((A->bool)#num)->num) cs') /\ (cond cs' (SUC n))) )`;
  DISCH_ALL_TAC;
  CONV_TAC (quant_right_CONV "cs'");
  DISCH_TAC;
  AND 11;
  H_REWRITE_RULE[GSYM o (HYP "6")] (HYP "11");
  USE 13 (CONV_RULE (SUBS_CONV[GSYM(ISPEC `cs:(A->bool)#num` PAIR)]));
  USE 13 (CONV_RULE (TOP_DEPTH_CONV GEN_BETA_CONV));
  JOIN 10 13;
  JOIN 12 10;
  JOIN 2 10;
  JOIN 1 2;
  JOIN 0 1;
  USE 0 (MATCH_MP subsequence_rec);
  CHO 0;
  CHO 0;
  EXISTS_TAC `(C':A->bool,s':num)`;
  ASM_REWRITE_TAC[FST;SND];
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ALL_TAC; (* "cs4" *)
  USE 11 (REWRITE_RULE[SKOLEM_THM]);
  CHO 11;
  ASSUME_TAC (ISPECL[`((X:A->bool),0)`;`cs':(((A->bool)#num)->(num->(A->bool)#num))`] num_RECURSION);
  CHO 12;
  EXISTS_TAC `\i. (SND ((fn : num->(A->bool)#num) i))`;
  USE 11 (CONV_RULE (quant_left_CONV "n"));
  USE 11 (SPEC `n:num`);
  USE 11 (SPEC `(fn:num->(A->bool)#num) n`);
  AND 12;
  H_REWRITE_RULE[GSYM o (HYP "12")] (HYP "11");
  USE 14 (GEN_ALL);
  ABBREV_TAC `sn = (\i. SND ((fn:num->(A->bool)#num) i))`;
  ABBREV_TAC `Cn = (\i. FST ((fn:num->(A->bool)#num) i))`;
  SUBGOAL_TAC `((sn:num->num) 0 = 0) /\ (Cn 0 = (X:A->bool))`;
  EXPAND_TAC "sn";
  EXPAND_TAC "Cn";
  UND 13;
  MESON_TAC[FST;SND];
  DISCH_TAC;
  KILL 13;
  KILL 11;
  SUBGOAL_TAC `!(n:num). ((fn n):(A->bool)#num) = (Cn n,sn n)`;
  EXPAND_TAC "sn";
  EXPAND_TAC "Cn";
  REWRITE_TAC[PAIR];
  DISCH_TAC;
  H_REWRITE_RULE[(HYP "11")] (HYP"14");
  KILL 12;
  KILL 14;
  KILL 11;
  KILL 16;
  KILL 15;
  ALL_TAC; (* }}} *)
  ALL_TAC; (* KILL 10; cs4m *)
  KILL 8;
  KILL 7;
  KILL 3;
  KILL 5;
  ALL_TAC; (* cs5 *)
  TYPE_THEN `!n. (Cn n SUBSET X) /\ (cond (Cn n,sn n) n)` SUBGOAL_TAC;
  INDUCT_TAC;
  ASM_REWRITE_TAC[];
  SET_TAC[SUBSET];
  USE 13 (SPEC `n:num`);
  REWR 5;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[SUBSET_TRANS];
  DISCH_TAC;
  REWR 13;
  SUBCONJ_TAC;
  ASM_REWRITE_TAC[SUBSEQ_SUC];
  DISCH_TAC;
  ASM_REWRITE_TAC[cauchy_seq];
  ASM_SIMP_TAC[sequence_subseq];
  GEN_TAC;
  TYPE_THEN `!i j. (i <=| j) ==> (Cn j SUBSET (Cn i))` SUBGOAL_TAC;
  MATCH_MP_TAC SUBSET_SUC2;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ALL_TAC; (* cs6 *)
  SUBGOAL_TAC `!R e. ?n. (&.0 <. R)/\ (&.0 <. e) ==> R*(twopow(--: (&:n))) <. e`;
  DISCH_ALL_TAC;
  REWRITE_TAC[TWOPOW_NEG]; (* cs6b *)
  ASSUME_TAC (prove(`!n. &.0 < &.2 pow n`,REDUCE_TAC THEN ARITH_TAC));
  ONCE_REWRITE_TAC[REAL_MUL_AC];
  ASM_SIMP_TAC[REAL_INV_LT];
  ASM_SIMP_TAC[GSYM REAL_LT_LDIV_EQ];
  CONV_TAC (quant_right_CONV "n");
  DISCH_ALL_TAC;
  ASSUME_TAC (SPEC `R'/e` REAL_ARCH_SIMPLE);
  CHO 14;
  EXISTS_TAC `n:num`;
  UND 14;
  MESON_TAC[POW_2_LT;REAL_LET_TRANS];
  DISCH_TAC;
  USE 11 (SPECL [`R:real`;`eps:real`]);
  CHO 11;
  EXISTS_TAC `n:num`;
  DISCH_ALL_TAC;
  REWR 11;
  ALL_TAC; (* cs7 *)
  COPY 3;
  USE 3 (SPEC `n:num`);
  AND 3;
  UND 3;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  DISCH_ALL_TAC;
  COPY 15;
  USE 15 (SPEC `i:num`);
  AND 15;
  UND 15;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  DISCH_ALL_TAC;
  COPY 20;
  USE 20 (SPEC `j:num`);
  AND 20;
  UND 20;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  DISCH_ALL_TAC;
  ABBREV_TAC `e2 = R * twopow (--: (&:n))`;
  REWRITE_TAC[o_DEF];
  TYPEL_THEN [`f (sn i)`;`f (sn j)`] (fun t-> (USE 19 (SPECL t)));
  KILL 27;
  KILL 23;
  KILL 25;
  KILL 21;
  KILL 16;
  KILL 9;
  KILL 6;
  KILL 28;
  COPY 8;
  USE 8 (SPECL [`n:num`;`i:num`]);
  USE 6 (SPECL [`n:num`;`j:num`]);
  UND 11;
  MATCH_MP_TAC (REAL_ARITH `(c < a) ==> ((a < b) ==> (c < b))`);
  UND 19;
  DISCH_THEN (MATCH_MP_TAC);
  UND 6;
  UND 8;
  ASM_REWRITE_TAC[];
  UND 22;
  UND 26;
  MESON_TAC[IN;SUBSET];
  ]);;

  (* }}} *)

let convergent_subseq = prove_by_refinement(
  `!(X:A->bool) d f. metric_space(X,d) /\ (totally_bounded(X,d)) /\
     (complete (X,d)) /\ (sequence X f)  ==>
     ((?(ss:num->num). (subseq ss) /\ (converge (X,d) (f o ss))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:5070:4:convergent_subseq:0", {miz|!(X:A->bool) (d:A->A->real) (f:num->A).
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (euclid'totally_bounded:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (euclid'complete:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (euclid'sequence:(A->bool)->(num->A)->bool) (X:A->bool) (f:num->A)
    ==> (?(ss:num->num).
             (subseq:(num->num)->bool) (ss:num->num) /\
             (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
             ((X:A->bool),(d:A->A->real))
             ((f:num->A) o (ss:num->num))) [1]
proof
  !(X:A->bool) (d:A->A->real) (f:num->A).
      (euclid'metric_space:(A->bool)#(A->A->real)->bool)
      ((X:A->bool),(d:A->A->real))
      ==> (euclid'totally_bounded:(A->bool)#(A->A->real)->bool)
          ((X:A->bool),(d:A->A->real))
      ==> (euclid'complete:(A->bool)#(A->A->real)->bool)
          ((X:A->bool),(d:A->A->real))
      ==> (euclid'sequence:(A->bool)->(num->A)->bool) (X:A->bool)
          (f:num->A)
      ==> (?(ss:num->num).
               (subseq:(num->num)->bool) (ss:num->num) /\
               (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
               ((X:A->bool),(d:A->A->real))
               ((f:num->A) o (ss:num->num))) [2]
  proof
    let X be A->bool;
    let d be A->A->real;
    let f be num->A;
    assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) [3];
    assume (euclid'totally_bounded:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) [4];
    assume (euclid'complete:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) [5];
    assume (euclid'sequence:(A->bool)->(num->A)->bool) (X:A->bool)
           (f:num->A) [6];
    ?(ss:num->num).
        (subseq:(num->num)->bool) (ss:num->num) /\
        (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
        ((X:A->bool),(d:A->A->real))
        ((f:num->A) o (ss:num->num)) [7]
      by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [cauchy_subseq]),6,5,4,3;
    (?(ss:num->num).
         (subseq:(num->num)->bool) (ss:num->num) /\
         (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
         ((X:A->bool),(d:A->A->real))
         ((f:num->A) o (ss:num->num)))
    ==> (?(ss:num->num).
             (subseq:(num->num)->bool) (ss:num->num) /\
             (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
             ((X:A->bool),(d:A->A->real))
             ((f:num->A) o (ss:num->num))) [8]
    proof
      assume ?(ss:num->num).
                 (subseq:(num->num)->bool) (ss:num->num) /\
                 (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
                 ((X:A->bool),(d:A->A->real))
                 ((f:num->A) o (ss:num->num)) [9];
      !(ss:num->num).
          (subseq:(num->num)->bool) (ss:num->num) /\
          (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
          ((X:A->bool),(d:A->A->real))
          ((f:num->A) o (ss:num->num))
          ==> (?(ss:num->num).
                   (subseq:(num->num)->bool) (ss:num->num) /\
                   (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
                   ((X:A->bool),(d:A->A->real))
                   ((f:num->A) o (ss:num->num))) [10]
      proof
        let ss be num->num;
        assume (subseq:(num->num)->bool) (ss:num->num) /\
               (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
               ((X:A->bool),(d:A->A->real))
               ((f:num->A) o (ss:num->num)) [11];
        (!(f:num->A).
             (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
             ((X:A->bool),(d:A->A->real))
             (f:num->A)
             ==> (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
                 ((X:A->bool),(d:A->A->real))
                 (f:num->A))
        ==> (subseq:(num->num)->bool) (ss:num->num) /\
            (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
            ((X:A->bool),(d:A->A->real))
            ((f:num->A) o (ss:num->num)) [12]
        proof
          assume !(f:num->A).
                   (euclid'cauchy_seq:(A->bool)#(A->A->real)->(num->A)->bool)
                   ((X:A->bool),(d:A->A->real))
                   (f:num->A)
                   ==> (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
                       ((X:A->bool),(d:A->A->real))
                       (f:num->A) [13];
          (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
          ((X:A->bool),(d:A->A->real))
          ((f:num->A) o (ss:num->num)) [14]
            by MIZ3_HOL_CONTEXT ["Z-3"; "Z-1"; "Z-0"; "Z-4"; "Z-2"] (ASM_MESON_TAC []),6,4,3,11,13;
          (subseq:(num->num)->bool) (ss:num->num) /\
          (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
          ((X:A->bool),(d:A->A->real))
          ((f:num->A) o (ss:num->num)) [15]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-1"; "Z-0"; "Z-4"; "Z-2"] 1 (ASM_REWRITE_TAC []),6,4,3,11,13,14;
        qed
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-1"; "Z-0"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),6,4,3,11,13,15;
        (subseq:(num->num)->bool) (ss:num->num) /\
        (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
        ((X:A->bool),(d:A->A->real))
        ((f:num->A) o (ss:num->num)) [16]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (USE 2 (REWRITE_RULE [complete])),6,5,4,3,11,12;
        ?(ss:num->num).
            (subseq:(num->num)->bool) (ss:num->num) /\
            (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
            ((X:A->bool),(d:A->A->real))
            ((f:num->A) o (ss:num->num)) [17]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (EXISTS_TAC (parse_term "ss:num->num")),6,5,4,3,11,16;
      qed
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),6,5,4,3,11,17;
      ?(ss:num->num).
          (subseq:(num->num)->bool) (ss:num->num) /\
          (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
          ((X:A->bool),(d:A->A->real))
          ((f:num->A) o (ss:num->num)) [18]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (CHO 4),6,5,4,3,9,10;
    qed
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (!EVERY_STEP_TAC),6,5,4,3,9,18;
    ?(ss:num->num).
        (subseq:(num->num)->bool) (ss:num->num) /\
        (euclid'converge:(A->bool)#(A->A->real)->(num->A)->bool)
        ((X:A->bool),(d:A->A->real))
        ((f:num->A) o (ss:num->num)) [19] by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (TYPE_THEN (parse_term "?ss. (subseq ss) /\\ (cauchy_seq(X,d) (f o ss))")
  SUBGOAL_TAC),6,5,4,3,7,8;
  qed
    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,3,19;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let dense = euclid_def `!U Z. dense U Z <=>
  (closure U (Z:A->bool) = UNIONS U)`;;

let hausdorff = euclid_def `hausdorff U  <=> (!x y.
   (UNIONS U (x:A) /\ UNIONS U y /\ ~(x = y)) ==>
   (?A B. (U A) /\ (U B) /\ (A x) /\ (B y) /\ (A INTER B = EMPTY)))`;;

let dense_subset = prove_by_refinement(
  `!U Z. (topology_ U) /\ (dense U (Z:A->bool)) ==>
      (Z SUBSET (UNIONS U))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:5095:4:dense_subset:0", {miz|!(U:(A->bool)->bool) Z. (topology_ U /\ dense U Z ==> Z SUBSET UNIONS U)
proof
  forall (U :(A->bool)->bool) Z.
      topology_ (U :(A->bool)->bool) /\
      closure (U :(A->bool)->bool) Z = UNIONS (U :(A->bool)->bool)
      ==> Z SUBSET UNIONS (U :(A->bool)->bool) [sufficient] by MESON_TAC [subset_closure];
qed by REWRITE_TAC [dense], sufficient;
|miz}))]);;
  (* }}} *)

let dense_open = prove_by_refinement(
  `!U Z. (topology_ U) /\ (Z SUBSET (UNIONS U)) ==>
   (dense U (Z:A->bool) <=>
    (!A. (open_ U A) /\ ( (A INTER Z) = EMPTY) ==> (A = EMPTY)))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  EQ_TAC;
  DISCH_TAC;
  DISCH_ALL_TAC;
  COPY 3;
  COPY 0;
  JOIN 0 3;
  USE 0 (MATCH_MP (open_closed));
  TYPE_THEN `Z SUBSET (UNIONS U DIFF A)` SUBGOAL_TAC;
  ALL_TAC ; (* do1 *)
  REWRITE_TAC[DIFF_SUBSET];
  ONCE_REWRITE_TAC[INTER_COMM];
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  JOIN 0 3;
  JOIN 6 0;
  USE 0 (MATCH_MP closure_subset);
  USE 0 (REWRITE_RULE[DIFF_SUBSET]);
  AND 0;
  USE 2 (REWRITE_RULE[dense]);
  H_REWRITE_RULE [(HYP "2")] (HYP "0");
  (USE 5 (REWRITE_RULE[open_DEF]));
  USE 5 (MATCH_MP sub_union);
  USE 5 (REWRITE_RULE[ SUBSET_INTER_ABSORPTION]);
  USE 5 (ONCE_REWRITE_RULE[INTER_COMM]);
  ASM_MESON_TAC[];
  REWRITE_TAC[dense];
  DISCH_TAC ;
  MATCH_MP_TAC  EQ_SYM;
  UND 0;
  UND 1;
  SIMP_TAC [closure_open];
  DISCH_TAC ;
  SIMP_TAC[closed_UNIV];
  DISCH_TAC ;
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  USE 2 (SPEC `B:A->bool`);
  REWR 2;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[INTER_EMPTY];
   ]);;
  (* }}} *)

let countable_dense = prove_by_refinement(
  `!(X:A->bool) d. (metric_space(X,d)) /\ (totally_bounded(X,d)) ==>
     ?Z. (COUNTABLE Z) /\ (dense (top_of_metric(X,d)) Z)`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  TYPE_THEN `!r. ?z. (COUNTABLE z) /\ (z SUBSET X) /\ (X = UNIONS (IMAGE (\x. open_ball(X,d) x (twopow(--: (&:r)))) z))` SUBGOAL_TAC;
  GEN_TAC;
  COPY 0;
  COPY 1;
  JOIN 2 3;
  USE 2 (MATCH_MP center_FINITE);
  USE 2 (SPEC `twopow (--: (&:r))`);
  H_MATCH_MP (HYP "2") (THM (SPEC `(--: (&:r))` twopow_pos));
  X_CHO 3 `z:A->bool`;
  EXISTS_TAC `z:A->bool`;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[FINITE_COUNTABLE];
  ASM_MESON_TAC[];
  CONV_TAC (quant_left_CONV "z");
  DISCH_THEN CHOOSE_TAC;
  TYPE_THEN  `UNIONS (IMAGE z (UNIV:num->bool))` EXISTS_TAC;
  CONJ_TAC;
  MATCH_MP_TAC  COUNTABLE_UNIONS;
  CONJ_TAC;
  MATCH_MP_TAC  (ISPEC `UNIV:num->bool` COUNTABLE_IMAGE);
  REWRITE_TAC[NUM_COUNTABLE];
  TYPE_THEN `z` EXISTS_TAC ;
  SET_TAC[];
  GEN_TAC;
  REWRITE_TAC[IN_IMAGE;IN_UNIV];
  ASM_MESON_TAC[ ];
  TYPE_THEN `U = top_of_metric (X,d)` ABBREV_TAC;
  TYPE_THEN `Z = UNIONS (IMAGE z UNIV)` ABBREV_TAC;
  TYPE_THEN `topology_ U /\ (Z SUBSET (UNIONS U))` SUBGOAL_TAC;
  EXPAND_TAC "U";
  KILL 3;
  ASM_SIMP_TAC[top_of_metric_top;GSYM top_of_metric_unions];
  EXPAND_TAC "Z";
  MATCH_MP_TAC  UNIONS_SUBSET;
  REWRITE_TAC[IN_IMAGE;IN_UNIV];
  ASM_MESON_TAC[];
  SIMP_TAC[dense_open];
  DISCH_ALL_TAC;
  GEN_TAC;
  REWRITE_TAC[open_DEF];
  MATCH_MP_TAC  (TAUT `( a /\ ~b ==> ~c) ==> (a /\ c ==> b)`);
  EXPAND_TAC "U";
  ASM_SIMP_TAC [top_of_metric_nbd];
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY];
  DISCH_ALL_TAC;
  CHO 9;
  TYPE_THEN `x` (fun t-> (USE 8 (SPEC t)));
  REWR 8;
  X_CHO 8 `eps:real`;
  ALL_TAC; (*"cd5"*)
  SUBGOAL_TAC `?r. twopow(--: (&:r)) < eps`;
  ASSUME_TAC (SPECL [`&.1`;`eps:real`] twopow_eps);
  USE 10 (CONV_RULE REDUCE_CONV);
  ASM_MESON_TAC[];
  DISCH_THEN CHOOSE_TAC;
  USE 2 (SPEC `r:num`);
  AND 2;
  AND 2;
  TYPE_THEN `x IN X` SUBGOAL_TAC;
  ASM SET_TAC[IN;SUBSET];
  ASM ONCE_REWRITE_TAC[];
  REWRITE_TAC[UNIONS;IN_ELIM_THM';IN_IMAGE];
  DISCH_THEN CHOOSE_TAC;
  AND 13;
  X_CHO 14 `z0:A`;
  REWR 13;
  AND 14;
  EXISTS_TAC `z0:A`;
  REWRITE_TAC[IN_INTER];
  USE 13  (REWRITE_RULE[IN]);
  USE 13 (MATCH_MP open_ball_dist);
  CONJ_TAC;
  USE 8 (REWRITE_RULE [open_ball;SUBSET]);
  AND 8;
  USE 8 (SPEC `z0:A`);
  USE 8 (REWRITE_RULE [IN_ELIM_THM']);
  UND 8;
  DISCH_THEN (MATCH_MP_TAC  );
  ALL_TAC; (* "cd6" *)
  SUBCONJ_TAC;
  ASM SET_TAC[IN;SUBSET];
  DISCH_TAC;
  SUBCONJ_TAC;
  ASM SET_TAC[IN;SUBSET];
  DISCH_TAC;
  UND 13;
  UND 10;
  USE 0 (REWRITE_RULE[metric_space]);
  TYPEL_THEN [`z0`;`x`;`z0`] (fun t-> USE 0 (SPECL t));
  REWR 0;
  UND 0;
  REAL_ARITH_TAC;
  EXPAND_TAC "Z";
  REWRITE_TAC[IN_UNIONS;IN_IMAGE;IN_UNIV];
  UND 14;
  MESON_TAC[];
  ]);;

  (* }}} *)

let metric_hausdorff = prove_by_refinement(
  `! (X:A->bool) d. (metric_space(X,d))==>
    (hausdorff (top_of_metric(X,d)))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  REWRITE_TAC[hausdorff;];
  ASM_SIMP_TAC [GSYM top_of_metric_unions];
  DISCH_ALL_TAC;
  COPY 0;
  USE 4 (REWRITE_RULE[metric_space]);
  TYPEL_THEN [`x`;`y`;`x`] (USE 4 o SPECL);
  REWR 4;
  TYPE_THEN  `r = d x y` ABBREV_TAC;
  SUBGOAL_TAC `&.0 <. r`;
  UND 4;
  ARITH_TAC;
  DISCH_TAC;
  TYPE_THEN  `open_ball(X,d) x (r/(&.2))`   EXISTS_TAC;
  TYPE_THEN  `open_ball(X,d) y (r/(&.2))`   EXISTS_TAC;
  ALL_TAC; (* mh1 *)
  KILL 4;
  ASM_SIMP_TAC[open_ball_open];
  COPY 6;
  USE 4 (ONCE_REWRITE_RULE[GSYM REAL_LT_HALF1]);
  ASM_SIMP_TAC[REWRITE_RULE[IN] open_ball_nonempty];
  PROOF_BY_CONTR_TAC;
  USE 7 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 7;
  USE 7 (REWRITE_RULE[IN_INTER]);
  USE 7 (REWRITE_RULE[IN]);
  ALL_TAC; (* mh2 *)
  AND 7;
  COPY 7;
  COPY 8;
  USE 7 (MATCH_MP open_ball_dist);
  USE 8 (MATCH_MP open_ball_dist);
  USE 0 (REWRITE_RULE[metric_space]);
  COPY 0;
  TYPEL_THEN [`x`;`u`;`y`] (fun t-> (USE 0 (ISPECL t)));
  TYPEL_THEN [`y`;`u`;`y`] (fun t-> (USE 11 (ISPECL t)));
  UND 11;
  UND 0;
  ASM_REWRITE_TAC[];
  TYPE_THEN `X u` SUBGOAL_TAC;
  ASM_MESON_TAC[ open_ball_subset;IN;SUBSET];
  DISCH_THEN (REWRT_TAC);
  DISCH_ALL_TAC;
  UND 14;
  UND 0;
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  JOIN 7 8;
  USE 0 (MATCH_MP (REAL_ARITH `(a <. c) /\ (b < c) ==> b+a < c + c`));
  USE 0 (CONV_RULE REDUCE_CONV);
  ASM_MESON_TAC[real_lt];
  ]);;

  (* }}} *)

(* compactness *)

let compact = euclid_def `compact U (K:A->bool) <=>
     (K SUBSET UNIONS U) /\ (!V. (K SUBSET UNIONS V ) /\ (V SUBSET U) ==>
        (?W. (W SUBSET V) /\ (FINITE W) /\ (K SUBSET UNIONS W )))`;;

let closed_compact = prove_by_refinement(
  `!U K (S:A->bool). ((topology_ U) /\ (compact U K) /\
     (closed_ U S) /\ (S SUBSET K)) ==> (compact U S)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[compact];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  ASM_MESON_TAC[ SUBSET_TRANS];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `A = UNIONS U DIFF S` ABBREV_TAC;
  TYPE_THEN `open_ U A` SUBGOAL_TAC ;
  ASM_MESON_TAC[ closed_open];
  TYPE_THEN `V' = (A INSERT V)` ABBREV_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `V'` (USE 2 o SPEC);
  ALL_TAC; (* cc1 *)
  TYPE_THEN `K SUBSET UNIONS V'` SUBGOAL_TAC;
  EXPAND_TAC "V'";
  EXPAND_TAC "A";
  UND 6;
  UND 4;
  UND  1;
  TYPE_THEN `X = UNIONS U ` ABBREV_TAC;
  ALL_TAC; (* cc2 *)
  REWRITE_TAC[SUBSET_UNIONS_INSERT];
  SET_TAC[SUBSET;UNIONS;DIFF];
  DISCH_ALL_TAC;
  TYPE_THEN `V' SUBSET U` SUBGOAL_TAC;
  EXPAND_TAC "V'";
  EXPAND_TAC "A";
  REWRITE_TAC[INSERT_SUBSET];
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[IN;open_DEF];
  DISCH_ALL_TAC;
  REWR 2;
  CHO 2;
  TYPE_THEN `W DELETE A` EXISTS_TAC;
  CONJ_TAC;
  AND 2;
  UND 13;
  EXPAND_TAC "V'";
  SET_TAC[SUBSET;INSERT;DELETE];
  ASM_REWRITE_TAC[FINITE_DELETE];
  AND 2;
  AND 2;
  UND 2;
  UND 4;
  UND 1;
  EXPAND_TAC "A";
  TYPE_THEN `X = UNIONS U ` ABBREV_TAC;
  ALL_TAC; (* cc3 *)
  DISCH_ALL_TAC;
  MATCH_MP_TAC  UNIONS_DELETE2;
  CONJ_TAC;
  ASM_MESON_TAC[SUBSET_TRANS];
  SET_TAC[INTER;DIFF];
  ]);;
  (* }}} *)


let compact_closed = prove_by_refinement(
  `!U (K:A->bool). (topology_ U) /\ (hausdorff U) /\ (compact U K) ==>
     (closed_ U K)`,
  (* {{{ proof *)

  [
   REWRITE_TAC[hausdorff;compact;closed];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[open_DEF];
  ONCE_ASM_SIMP_TAC[open_nbd];
  TYPE_THEN `C = UNIONS U DIFF K` ABBREV_TAC;
  GEN_TAC;
  CONV_TAC (quant_right_CONV "B");
  DISCH_ALL_TAC;
  (* cc1 *)
  TYPE_THEN `!y. (K y) ==> (?A B. (U A /\ U B /\ A x /\ B y /\ (A INTER B = {})))` SUBGOAL_TAC;
  DISCH_ALL_TAC;
  UND 1;
  DISCH_THEN MATCH_MP_TAC;
  CONJ_TAC;
  UND 5;
  EXPAND_TAC "C";
  REWRITE_TAC[DIFF;IN_ELIM_THM'];
  REWRITE_TAC [IN];
  MESON_TAC[];
  CONJ_TAC;
  UND 6;
  UND 2;
  REWRITE_TAC[SUBSET;IN];
  MESON_TAC[];
  PROOF_BY_CONTR_TAC;
  REWR 1;
  REWR 5;
  UND 5;
  UND 6;
  EXPAND_TAC "C";
  REWRITE_TAC[DIFF;IN_ELIM_THM'];
  MESON_TAC[IN];
  (* cc2 *)
  DISCH_ALL_TAC;
  USE 6 (CONV_RULE (quant_left_CONV "B"));
  USE 6 (CONV_RULE (quant_left_CONV "B"));
  USE 6 (CONV_RULE (quant_left_CONV "B"));
  CHO 6;
  TYPE_THEN `IMAGE B K` (USE 3 o SPEC);
  TYPE_THEN `K SUBSET UNIONS (IMAGE B K) /\ IMAGE B K SUBSET U` SUBGOAL_TAC;
  CONJ_TAC;
  REWRITE_TAC[SUBSET;UNIONS;IN_IMAGE;IN_ELIM_THM'];
  X_GEN_TAC `y:A`;
  REWRITE_TAC[IN];
  ASM_MESON_TAC[];
  REWRITE_TAC[SUBSET;IN_IMAGE];
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x'");
  CONV_TAC (quant_left_CONV "x'");
  ASM_MESON_TAC[IN];
  DISCH_TAC;
  REWR 3;
  CHO 3;
  (* cc3 *)
  AND 3;
  AND 3;
  JOIN 8 9;
  USE 8 (MATCH_MP finite_subset);
  X_CHO 8 `kc:A->bool`;
  USE 6 (CONV_RULE (quant_left_CONV "A"));
  USE 6 (CONV_RULE (quant_left_CONV "A"));
  CHO 6;
  (* cc4 *)
  TYPE_THEN  `K = EMPTY` ASM_CASES_TAC;
  REWR 4;
  USE 4 (REWRITE_RULE[DIFF_EMPTY]);
  EXISTS_TAC `C:A->bool`;
  ASM_REWRITE_TAC[SUBSET_REFL];
  EXPAND_TAC "C";
  USE 0 (REWRITE_RULE[topology]);
  UND 0;
  MESON_TAC[topology;IN;SUBSET_REFL];
  TYPE_THEN `~(kc = EMPTY)` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC;
  USE 10 (REWRITE_RULE[]);
  REWR 8;
  USE 8 (REWRITE_RULE[IMAGE_CLAUSES]);
  REWR 3;
  USE 3 (REWRITE_RULE[UNIONS_0;SUBSET_EMPTY]);
  ASM_MESON_TAC[ ];
  REWRITE_TAC[EMPTY_EXISTS];
  DISCH_THEN CHOOSE_TAC;
  ALL_TAC; (* cc5 *)
  TYPE_THEN `INTERS (IMAGE A kc)` EXISTS_TAC;
  TYPE_THEN `INTERS (IMAGE A kc) INTER (UNIONS (IMAGE B kc)) = EMPTY` SUBGOAL_TAC;
  REWRITE_TAC[INTER;UNIONS];
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM';EMPTY];
  MATCH_MP_TAC  (TAUT `(a ==> ~b )==> ~(a /\ b)`);
  REWRITE_TAC[IN_INTERS;IN_IMAGE];
  DISCH_ALL_TAC;
  CHO 11;
  AND 11;
  CHO 13;
  IN_ELIM 13;
  REWR 11;
  USE  12 (CONV_RULE (quant_left_CONV "x"));
  USE  12 (CONV_RULE (quant_left_CONV "x"));
  TYPE_THEN `x''` (USE 12 o SPEC);
  TYPE_THEN `A x''` (USE 12 o SPEC);
  IN_ELIM 12;
  REWR 12;
  TYPE_THEN `x''` (USE 6 o SPEC);
  TYPE_THEN `K x''` SUBGOAL_TAC;
  UND 13;
  AND 8;
  UND 13;
  MESON_TAC[SUBSET;IN];
  DISCH_TAC;
  REWR 6;
  USE 6 (REWRITE_RULE [INTER]);
  (AND 6);
  (AND 6);
  (AND 6);
  (AND 6);
  USE 6 (fun t-> AP_THM t `x':A`);
  USE 6 (REWRITE_RULE[IN_ELIM_THM';EMPTY]);
  ASM_MESON_TAC[IN];
  DISCH_TAC;
  ALL_TAC; (* cc6 *)
  SUBCONJ_TAC;
  EXPAND_TAC "C";
  REWRITE_TAC[DIFF_SUBSET];
  CONJ_TAC;
  MATCH_MP_TAC  INTERS_SUBSET2;
  TYPE_THEN `A u` EXISTS_TAC ;
  REWRITE_TAC[IMAGE;IN_ELIM_THM'];
  CONJ_TAC;
  TYPE_THEN `u` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  MATCH_MP_TAC  sub_union;
  TYPE_THEN `u` (USE 6 o SPEC);
  AND 8;
  USE 12 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[IN];
  UND 3;
  ASM_REWRITE_TAC[];
  UND 11;
  TYPE_THEN `a' = INTERS (IMAGE A kc)` ABBREV_TAC;
  TYPE_THEN `b' = UNIONS (IMAGE B kc)` ABBREV_TAC;
  SET_TAC[INTER;SUBSET;EMPTY];
  DISCH_TAC;
  ALL_TAC; (* cc7 *)
  CONJ_TAC;
  REWRITE_TAC[INTERS;IN_IMAGE;IN_ELIM_THM'];
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  TYPE_THEN `x'` (USE 6 o SPEC);
  ASM_REWRITE_TAC[];
  USE 8 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[IN];
  MATCH_MP_TAC  open_inters;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;];
  NAME_CONFLICT_TAC;
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  USE 6 (SPEC `x'':A`);
  USE 8 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[IN];
  CONJ_TAC;
  ASM_MESON_TAC[FINITE_IMAGE];
  REWRITE_TAC[EMPTY_EXISTS];
  TYPE_THEN `A u` EXISTS_TAC;
  REWRITE_TAC[IN_IMAGE];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)

let compact_totally_bounded = prove_by_refinement(
  `!(X:A->bool) d.( metric_space(X,d)) /\ (compact (top_of_metric(X,d)) X)
    ==> (totally_bounded (X,d))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[totally_bounded;compact];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  CONV_TAC (quant_right_CONV "B");
  DISCH_TAC;
  TYPE_THEN `IMAGE (\x. open_ball(X,d) x eps) X` (USE 2 o SPEC);
  TYPE_THEN `X SUBSET UNIONS (IMAGE (\x. open_ball (X,d) x eps) X)` SUBGOAL_TAC;
  (REWRITE_TAC[SUBSET;IN_UNIONS;IN_IMAGE]);
  GEN_TAC;
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN];
  DISCH_TAC;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x'");
  TYPE_THEN `x` EXISTS_TAC;
  TYPE_THEN `open_ball (X,d) x eps` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[open_ball_nonempty;IN];
  DISCH_TAC;
  REWR 2;
  ALL_TAC; (* ctb1 *)
  TYPE_THEN `IMAGE (\x. open_ball (X,d) x eps) X SUBSET top_of_metric (X,d)` SUBGOAL_TAC;
  TYPE_THEN `IMAGE (\x. open_ball (X,d) x eps) X SUBSET open_balls(X,d)` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;open_balls;IN_ELIM_THM'];
  MESON_TAC[IN];
  MESON_TAC[SUBSET_TRANS;top_of_metric_open_balls];
  DISCH_TAC;
  REWR 2;
  CHO 2;
  TYPE_THEN `W` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  DISCH_ALL_TAC;
  AND 2;
  USE  7 (REWRITE_RULE [SUBSET;IN_IMAGE]);
  ASM_MESON_TAC[IN];
  MATCH_MP_TAC  SUBSET_ANTISYM;
  ASM_REWRITE_TAC[];
  TYPE_THEN `W SUBSET top_of_metric (X,d)` SUBGOAL_TAC;
  ASM_MESON_TAC[SUBSET_TRANS];
  DISCH_ALL_TAC;
  USE 6 (MATCH_MP UNIONS_UNIONS);
  ASM_MESON_TAC[top_of_metric_unions];
  ]);;
  (* }}} *)

(*
   If W is empty then INTERS W = UNIV, rather than EMPTY.
   Thus, extra arguments must be provided for this case. *)

let finite_inters = prove_by_refinement(
  `!U V . (topology_ U) /\ (compact U (UNIONS U)) /\ (INTERS V = EMPTY) /\
        (!(u:A->bool). (V u) ==> (closed_ U u))
    ==> (?W. (W SUBSET V) /\ (FINITE W) /\ (INTERS W = EMPTY))`,
  (* {{{ proof *)

  [
  REWRITE_TAC[compact;SUBSET_REFL];
  DISCH_ALL_TAC;
  (* {{{ proof *)

  TYPE_THEN `IMAGE (\r. ((UNIONS U) DIFF r)) V` (USE 1 o SPEC);
  TYPE_THEN `IMAGE (\r. UNIONS U DIFF r) V SUBSET U` SUBGOAL_TAC;
  REWRITE_TAC[IMAGE;SUBSET;IN_ELIM_THM'];
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[top_univ;IN;SUBSET_DIFF];
  IN_ELIM 4;
  TYPE_THEN `x'` (USE 3 o SPEC);
  REWR 3;
  USE 3 (REWRITE_RULE[closed;open_DEF]);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  REWR 1;
  ALL_TAC; (* fi1 *)
  TYPE_THEN `UNIONS U SUBSET UNIONS (IMAGE (\r. UNIONS U DIFF r) V)` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN_UNIONS;IN_IMAGE];
  GEN_TAC;
  DISCH_THEN CHOOSE_TAC;
  NAME_CONFLICT_TAC;
  USE 2 (REWRITE_RULE[INTERS_EQ_EMPTY]);
  TYPE_THEN `x` (USE 2 o SPEC);
  CHO 2;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x");
  TYPE_THEN `a` EXISTS_TAC;
  TYPE_THEN `UNIONS U DIFF a` EXISTS_TAC ;
  ASM_REWRITE_TAC[IN];
  REWRITE_TAC[DIFF;IN_ELIM_THM';IN_UNIONS];
  ASM_MESON_TAC[IN];
  DISCH_TAC;
  REWR 1;
  CHO 1;
  AND 1;
  AND 1;
  JOIN 7 6;
(*** Modified by JRH for changed theorem name
  USE 6 (MATCH_MP FINITE_SUBSET_IMAGE);
 ****)
  USE 6 (MATCH_MP FINITE_SUBSET_IMAGE_IMP);
  CHO 6;
  ALL_TAC; (* fi2*)
  TYPE_THEN `s'={}` ASM_CASES_TAC ;
  REWR 6;
  USE  6 (REWRITE_RULE[IMAGE_CLAUSES;SUBSET_EMPTY]);
  REWR 1;
  USE 1 (REWRITE_RULE[UNIONS_0;SUBSET_EMPTY]);
  USE 1 (REWRITE_RULE [UNIONS_EQ_EMPTY]);
  UND 1;
  DISCH_THEN DISJ_CASES_TAC;
  REWR 4;
  USE 4 (REWRITE_RULE[SUBSET_EMPTY;IMAGE;EQ_EMPTY;IN_ELIM_THM']);
  TYPE_THEN `V = {}` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC;
  USE 8 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 8;
  USE 4 (CONV_RULE (quant_left_CONV "x'"));
  USE 4 (CONV_RULE (quant_left_CONV "x'"));
  TYPE_THEN `u` (USE 4 o SPEC);
  TYPE_THEN `UNIONS {} DIFF u` (USE 4 o SPEC);
  ASM_MESON_TAC[];
  USE 2 (REWRITE_RULE[INTERS_EQ_EMPTY]);
  REWRITE_TAC[EQ_EMPTY];
  ASM_MESON_TAC[];
  ALL_TAC; (* fi3*)
  TYPE_THEN `V` EXISTS_TAC;
  ASM_REWRITE_TAC[SUBSET_REFL];
  USE 3 (REWRITE_RULE[closed;open_DEF]);
  REWR 3;
  USE 3 (REWRITE_RULE[REWRITE_RULE[IN] IN_SING]);
  TYPE_THEN `!u. V u ==> (u = EMPTY)` SUBGOAL_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `u` (USE 3 o SPEC);
  REWR 3;
  AND 3;
  ASM_MESON_TAC[ SUBSET_EMPTY;UNIONS_EQ_EMPTY];
  DISCH_TAC;
  TYPE_THEN `V SUBSET {EMPTY}` SUBGOAL_TAC;
  REWRITE_TAC[INSERT_DEF];
  REWRITE_TAC[IN_ELIM_THM'];
  REWRITE_TAC[IN;EMPTY;SUBSET];
  ASM_MESON_TAC[IN;EMPTY];

  (* }}} *)
  MESON_TAC[FINITE_SING;FINITE_SUBSET];
  ALL_TAC; (* fi4*)
  TYPE_THEN `s'` EXISTS_TAC;
  ASM_REWRITE_TAC[INTERS_EQ_EMPTY];
  GEN_TAC;
  USE 7 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 7;
  TYPE_THEN `UNIONS U x` ASM_CASES_TAC ;
  TYPE_THEN `UNIONS W x` SUBGOAL_TAC;
  USE 1 (REWRITE_RULE[SUBSET;IN]);
  UND 8;
  UND 1;
  MESON_TAC[];
  DISCH_ALL_TAC;
  TYPE_THEN `UNIONS (IMAGE (\r. UNIONS U DIFF r) s') x` SUBGOAL_TAC;
  AND 6;
  AND 6;
  USE 6 (MATCH_MP UNIONS_UNIONS);
  USE 6 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[];
  REWRITE_TAC[UNIONS;IN_IMAGE;IN_ELIM_THM'];
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  LEFT 10 "x";
  LEFT 10 "x";
  TYPE_THEN `S:A->bool` (X_CHO 10) ;
  CHO 10;
  AND 10;
  REWR 10;
  TYPE_THEN `S` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  USE 10(REWRITE_RULE[REWRITE_RULE[IN] IN_DIFF]);
  ASM_REWRITE_TAC[];
  TYPE_THEN `u` EXISTS_TAC;
  IN_ELIM 7;
  ASM_REWRITE_TAC[];
  PROOF_BY_CONTR_TAC;
  USE 9 (REWRITE_RULE[]);
  TYPE_THEN `V u` SUBGOAL_TAC;
  AND 6;
  AND 6;
  USE 11 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[];
  DISCH_TAC;
  H_MATCH_MP (HYP "3") (HYP "10");
  USE 11(REWRITE_RULE[closed;open_DEF]);
  USE 11 (REWRITE_RULE [SUBSET;IN]);
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)


(* first part of the proof of cauchy_subseq *)
let cauchy_subseq_sublemma = prove_by_refinement(
  `!(X:A->bool) d f. ((metric_space(X,d))/\(totally_bounded(X,d)) /\
        (sequence X f)) ==>
    (?R Cn sn cond.
       (&0 < R) /\
       (!x y. X x /\ X y ==> d x y < R) /\
       (cond (X,0) 0) /\
       (sn 0 = 0) /\ (Cn 0 = X) /\
       (!n. Cn n SUBSET X /\ cond (Cn n,sn n) n) /\
       (!n. Cn (SUC n) SUBSET Cn n /\ sn n <| sn (SUC n)) /\
       (((\ (C,s). \n.
            (~FINITE {j | C (f j)}) /\
            (C (f s)) /\
           (!x y. (C x /\ C y) ==> d x y < R * (twopow (--: (&:n))))) =
       cond)
    ))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  COPY 0 THEN COPY 1;
  JOIN 4 3;
  USE 3 (MATCH_MP totally_bounded_bounded);
  CHO 3;
  CHO 3;
  ALL_TAC; (* {{{ xxx *)
  ALL_TAC; (* make r pos *)
  ASSUME_TAC (REAL_ARITH `r <. (&.1 + abs(r))`);
  ASSUME_TAC (REAL_ARITH `&.0 <. (&.1 + abs(r))`);
  ABBREV_TAC (`r' = &.1 +. abs(r)`);
  SUBGOAL_TAC `open_ball(X,d) a r SUBSET open_ball(X,d) (a:A) r'`;
  ASM_SIMP_TAC[open_ball_nest];
  DISCH_TAC;
  JOIN 3 7;
  USE 3 (MATCH_MP SUBSET_TRANS);
  KILL 6;
  KILL 4;
  ALL_TAC; (* "cs1" *)
  SUBGOAL_TAC `( !(x:A) y.  (X x) /\ (X y) ==> (d x y <. &.2 *. r'))`;
  DISCH_ALL_TAC;
  USE 3 (REWRITE_RULE[SUBSET;IN]);
  COPY 3;
  USE 7 (SPEC `x:A`);
  USE 3 (SPEC `y:A`);
  H_MATCH_MP (HYP "3") (HYP "6");
  H_MATCH_MP (HYP "7") (HYP "4");
  JOIN 9 8;
  JOIN 0 8;
  USE 0 (MATCH_MP BALL_DIST);
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ABBREV_TAC `cond = (\ ((C:A->bool),(s:num)) n. ~FINITE{j| C (f j)} /\ (C(f s)) /\ (!x y. (C x /\ C y) ==> d x y <. (&.2*.r')*. twopow(--: (&:n))))`;
  ABBREV_TAC `R = (&.2)*r'`;
  ALL_TAC ; (* 0 case of recursio *)
  ALL_TAC; (* cs2 *)
  SUBGOAL_TAC ` (X SUBSET X) /\ (cond ((X:A->bool),0) 0)`;
  REWRITE_TAC[SUBSET_REFL];
  EXPAND_TAC "cond";
  CONV_TAC (TOP_DEPTH_CONV  GEN_BETA_CONV);
  USE 2 (REWRITE_RULE[sequence;SUBSET;IN_IMAGE;IN_UNIV]);
  USE 2 (REWRITE_RULE[IN]);
  USE 2 (CONV_RULE (NAME_CONFLICT_CONV));
  SUBGOAL_TAC `!x. X((f:num->A) x)`;
  ASM_MESON_TAC[];
  REDUCE_TAC;
  REWRITE_TAC[TWOPOW_0] THEN REDUCE_TAC;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  SUBGOAL_TAC `{ j | (X:A->bool) (f j) } = (UNIV:num->bool)`;
  MATCH_MP_TAC EQ_EXT;
  REWRITE_TAC[IN_ELIM_THM;UNIV];
  ASM_REWRITE_TAC[];
  DISCH_THEN REWRT_TAC;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[num_infinite];
  ALL_TAC; (* #save_goal "cs3" *)
  SUBGOAL_TAC `&.0 <. R`;
  EXPAND_TAC "R";
  UND 5;
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  SUBGOAL_TAC `!cs n. ?cs' . (FST cs SUBSET X) /\ (cond cs n)==>( (FST cs' SUBSET (FST cs)) /\(SND cs <| ((SND:((A->bool)#num)->num) cs') /\ (cond cs' (SUC n))) )`;
  DISCH_ALL_TAC;
  CONV_TAC (quant_right_CONV "cs'");
  DISCH_TAC;
  AND 11;
  H_REWRITE_RULE[GSYM o (HYP "6")] (HYP "11");
  USE 13 (CONV_RULE (SUBS_CONV[GSYM(ISPEC `cs:(A->bool)#num` PAIR)]));
  USE 13 (CONV_RULE (TOP_DEPTH_CONV GEN_BETA_CONV));
  JOIN 10 13;
  JOIN 12 10;
  JOIN 2 10;
  JOIN 1 2;
  JOIN 0 1;
  USE 0 (MATCH_MP subsequence_rec);
  CHO 0;
  CHO 0;
  EXISTS_TAC `(C':A->bool,s':num)`;
  ASM_REWRITE_TAC[FST;SND];
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  ALL_TAC; (* "cs4" *)
  USE 11 (REWRITE_RULE[SKOLEM_THM]);
  CHO 11;
  ASSUME_TAC (ISPECL[`((X:A->bool),0)`;`cs':(((A->bool)#num)->(num->(A->bool)#num))`] num_RECURSION);
  CHO 12;
  ALL_TAC;(* EXISTS_TAC `\i. (SND ((fn : num->(A->bool)#num) i))`; *)
  USE 11 (CONV_RULE (quant_left_CONV "n"));
  USE 11 (SPEC `n:num`);
  USE 11 (SPEC `(fn:num->(A->bool)#num) n`);
  AND 12;
  H_REWRITE_RULE[GSYM o (HYP "12")] (HYP "11");
  USE 14 (GEN_ALL);
  ABBREV_TAC `sn = (\i. SND ((fn:num->(A->bool)#num) i))`;
  ABBREV_TAC `Cn = (\i. FST ((fn:num->(A->bool)#num) i))`;
  SUBGOAL_TAC `((sn:num->num) 0 = 0) /\ (Cn 0 = (X:A->bool))`;
  EXPAND_TAC "sn";
  EXPAND_TAC "Cn";
  UND 13;
  MESON_TAC[FST;SND];
  DISCH_TAC;
  KILL 13;
  KILL 11;
  SUBGOAL_TAC `!(n:num). ((fn n):(A->bool)#num) = (Cn n,sn n)`;
  EXPAND_TAC "sn";
  EXPAND_TAC "Cn";
  REWRITE_TAC[PAIR];
  DISCH_TAC;
  H_REWRITE_RULE[(HYP "11")] (HYP"14");
  KILL 12;
  KILL 14;
  KILL 11;
  KILL 16;
  KILL 15;
  ALL_TAC; (* }}} *)
  ALL_TAC; (* KILL 10; cs4m *)
  KILL 8;
  KILL 7;
  KILL 3;
  KILL 5;
  ALL_TAC; (* cs5 *)
  TYPE_THEN `!n. (Cn n SUBSET X) /\ (cond (Cn n,sn n) n)` SUBGOAL_TAC;
  INDUCT_TAC;
  ASM_REWRITE_TAC[];
  SET_TAC[SUBSET];
  USE 13 (SPEC `n:num`);
  REWR 5;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[SUBSET_TRANS];
  DISCH_TAC;
  REWR 13;
  ALL_TAC; (* TO HERE EVERYTHING WORKS GENERALLY *)
  TYPE_THEN `R` EXISTS_TAC;
  TYPE_THEN `Cn` EXISTS_TAC;
  TYPE_THEN `sn` EXISTS_TAC;
  TYPE_THEN `cond` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)

(* more on metric spaces and topology *)

let subseq_cauchy = prove_by_refinement(
  `!(X:A->bool) d f s. (metric_space(X,d)) /\
    (cauchy_seq (X,d) f) /\ (subseq s) /\
    (converge(X,d) (f o s)) ==> (converge(X,d) f)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[cauchy_seq;converge;sequence_in];
  DISCH_ALL_TAC;
  CHO 4;
  TYPE_THEN `x` EXISTS_TAC ;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  AND 4;
  TYPE_THEN `eps/(&.2)` (USE 2 o SPEC);
  TYPE_THEN `eps/(&.2)` (USE 4 o SPEC);
  CHO 4;
  CHO 2;
  CONV_TAC (quant_right_CONV "n");
  DISCH_ALL_TAC;
  USE 2 (REWRITE_RULE[REAL_LT_HALF1]);
  USE 4 (REWRITE_RULE[REAL_LT_HALF1]);
  REWR 2;
  REWR 4;
  TYPE_THEN `n'` EXISTS_TAC ;
  DISCH_ALL_TAC;
  TYPE_THEN `n +| n'` (USE 4 o SPEC);
  USE 4 (REWRITE_RULE[ARITH_RULE `n  <=| n +| n'`]);
  TYPE_THEN `s(n +| n')` (USE 2 o SPEC);
  TYPE_THEN `i` (USE 2 o SPEC);
  TYPE_THEN `n' <=| s (n +| n')` SUBGOAL_TAC;
  USE 3 (MATCH_MP SEQ_SUBLE);
  TYPE_THEN `n +| n'` (USE 3 o SPEC);
  ASM_MESON_TAC[ LE_TRANS; ARITH_RULE `n' <=| n +| n'`];
  DISCH_TAC;
  REWR 2;
  USE 4 (REWRITE_RULE[o_DEF]);
  (* save_goal"sc1"; *)
  TYPEL_THEN [`X`;`d`;`x`;`f (s(n +| n'))`;`f i`] (fun t-> ASSUME_TAC (ISPECL t metric_space_triangle));
  USE 5 (REWRITE_RULE[IN]);
  REWR 9;
  USE 1 (MATCH_MP sequence_in);
  REWR 9;
  UND 9;
  UND 4;
  UND 2;
  MP_TAC (SPEC `eps:real` REAL_HALF_DOUBLE);
  TYPE_THEN `a = d (f (s (n +| n'))) (f i)` ABBREV_TAC ;
  TYPE_THEN `b = d x (f (s (n +| n')))` ABBREV_TAC ;
  TYPE_THEN `c = d x (f i)` ABBREV_TAC ;
  REAL_ARITH_TAC;
  ]);;
  (* }}} *)

let compact_complete = prove_by_refinement(
  `!(X:A->bool) d. metric_space(X,d) /\
     (compact (top_of_metric(X,d)) X) ==>
     (complete(X,d))`,
  (* {{{ proof *)

  [
  REWRITE_TAC [complete];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  COPY 0;
  COPY 1;
  JOIN 3 4;
  USE 3 (MATCH_MP compact_totally_bounded);
  COPY 2;
  USE 4 (REWRITE_RULE[cauchy_seq]);
  AND 4;
  COPY 0;
  COPY 3;
  COPY 5;
  JOIN 7 8;
  JOIN 6 7;
  USE 6 (MATCH_MP cauchy_subseq_sublemma);
  CHO 6;
  CHO 6;
  CHO 6;
  CHO 6;
  (AND 6);
  (AND 6);
  (AND 6);
  (AND 6);
  (AND 6);
  (AND 6);
  (AND 6);
  ALL_TAC ; (* cc1 *)
  MATCH_MP_TAC subseq_cauchy;
  TYPE_THEN `sn` EXISTS_TAC;
  ASM_REWRITE_TAC [converge];
  SUBCONJ_TAC;
  REWRITE_TAC[SUBSEQ_SUC];
  ASM_MESON_TAC[ ];
  DISCH_ALL_TAC;
  TYPE_THEN `~(INTERS {z | ?n. z = closed_ball(X,d) (f (sn n)) (R* twopow(--: (&:n)))} =EMPTY)` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC ;
  REWR 15;
  TYPEL_THEN [`top_of_metric(X,d)`;`{z | ?n. z = closed_ball (X,d) (f(sn n)) (R * twopow (--: (&:n)))}`] (fun t-> ASSUME_TAC (ISPECL t finite_inters));
  REWR 16;
  TYPE_THEN `topology_ (top_of_metric (X,d)) /\ compact (top_of_metric (X,d)) (UNIONS (top_of_metric (X,d))) /\ (!u. {z | ?n. z = closed_ball (X,d) (f(sn n)) (R * twopow (--: (&:n)))} u ==> closed_ (top_of_metric (X,d)) u)` SUBGOAL_TAC ;
  ASM_SIMP_TAC[GSYM top_of_metric_unions;];
  ASM_SIMP_TAC[top_of_metric_top];
  REWRITE_TAC[IN_ELIM_THM'];
  ASM_MESON_TAC[closed_ball_closed];
  DISCH_TAC;
  REWR 16;
  CHO 16;
  ALL_TAC ; (* cc2 *)
  TYPE_THEN `{z | ?n. z = closed_ball (X,d) (f (sn n)) (R * twopow (--: (&:n)))} = IMAGE (\n. closed_ball (X,d) (f (sn n)) (R * twopow (--: (&:n)))) (UNIV)` SUBGOAL_TAC ;
  MATCH_MP_TAC  EQ_EXT;
  GEN_TAC ;
  REWRITE_TAC[IN_ELIM_THM';INR IN_IMAGE;UNIV];
  DISCH_TAC;
  REWR 16;
  AND 16;
  AND 16;
  JOIN 20 19;
(*** Modified by JRH for new theorem name
  USE 19 (MATCH_MP FINITE_SUBSET_IMAGE);
 ***)
  USE 19 (MATCH_MP FINITE_SUBSET_IMAGE_IMP);
  CHO 19;
  AND 19;
  AND 19;
(*** JRH --- originally for implicational num_FINITE:
  USE 20 (MATCH_MP num_FINITE);
 ***)
  USE 20 (CONV_RULE (REWR_CONV num_FINITE));
  CHO 20;
  TYPE_THEN `f (sn a) IN (INTERS W)` SUBGOAL_TAC ;
  REWRITE_TAC[IN_INTERS];
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  USE 19 (REWRITE_RULE [SUBSET;IN_IMAGE]);
  TYPE_THEN `t` (USE 19 o SPEC);
  USE 19 (REWRITE_RULE [IN]);
  REWR 19;
  X_CHO 19 `m:num`;
  USE 20 (SPEC `m:num`);
  USE 20 (REWRITE_RULE[IN]);
  REWR 20;
  TYPE_THEN `Cn m SUBSET closed_ball (X,d) (f (sn m)) (R * twopow (--: (&:m)))` SUBGOAL_TAC ;
  REWRITE_TAC[SUBSET;closed_ball;IN_ELIM_THM'];
  USE 12 (SPEC `m:num`);
  UND 12;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  REWRITE_TAC[SUBSET];
  MESON_TAC[IN;REAL_ARITH `x <. y ==> x <=. y`];
  REWRITE_TAC[SUBSET;IN];
  DISCH_THEN (MATCH_MP_TAC  );
  ALL_TAC ; (* cc3 *)
  TYPE_THEN `Cn a SUBSET Cn m` SUBGOAL_TAC ;
  UND 13;
  UND 20;
  MESON_TAC [SUBSET_SUC2];
  REWRITE_TAC[SUBSET;IN];
  DISCH_THEN (MATCH_MP_TAC  );
  USE 12 (SPEC `a:num`);
  AND 12;
  UND 12;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  MESON_TAC[];
  ASM_REWRITE_TAC [NOT_IN_EMPTY];
  DISCH_TAC;
  ALL_TAC ; (* cc4 *)
  USE 15 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 15;
  TYPE_THEN `u` EXISTS_TAC ;
  REWRITE_TAC[IN];
  SUBCONJ_TAC;
  USE 15 (REWRITE_RULE [IN_INTERS]);
  TYPE_THEN `closed_ball (X,d) (f (sn 0)) (R * twopow (--: (&:0)))` (USE 15 o SPEC);
  USE 15 (REWRITE_RULE[IN_ELIM_THM']);
  LEFT 15 "n";
  TYPE_THEN `0` (USE 15 o SPEC);
  USE 15 (REWRITE_RULE[IN;closed_ball]);
  USE 15 (REWRITE_RULE [IN_ELIM_THM']);
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  CONV_TAC (quant_right_CONV "n");
  DISCH_ALL_TAC;
  TYPEL_THEN [`(&.2)*R`;`eps`] (fun t-> ASSUME_TAC (ISPECL t twopow_eps));
  CHO 18;
  REWR 18;
  TYPE_THEN `n` EXISTS_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `&0 < &2 * R ` SUBGOAL_TAC;
  MATCH_MP_TAC  REAL_PROP_POS_MUL2;
  REDUCE_TAC;
  ASM_REWRITE_TAC[];
  ARITH_TAC;
  DISCH_ALL_TAC;
  REWR 18;
  UND 18;
  MATCH_MP_TAC  (REAL_ARITH `x <= a ==> ((a < b) ==> (x < b))`);
  USE 15 (REWRITE_RULE[IN_INTERS]);
  TYPE_THEN `closed_ball (X,d) (f (sn n)) (R * twopow (--: (&:n)))` (USE 15 o SPEC);
  USE 15 (REWRITE_RULE[IN_ELIM_THM']);
  LEFT 15 "n'";
  USE 15 (SPEC `n:num`);
  REWR 15;
  TYPE_THEN `Cn n SUBSET closed_ball (X,d) (f (sn n)) (R * twopow (--: (&:n)))`  SUBGOAL_TAC ;
  REWRITE_TAC[SUBSET;closed_ball;IN_ELIM_THM'];
  USE 12 (SPEC `n:num`);
  UND 12;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  REWRITE_TAC[SUBSET];
  MESON_TAC[IN;REAL_ARITH `x <. y ==> x <=. y`];
  DISCH_TAC;
  TYPE_THEN `Cn i SUBSET Cn n` SUBGOAL_TAC ;
  UND 13;
  UND 19;
  MESON_TAC [SUBSET_SUC2];
  ALL_TAC ; (* REWRITE_TAC[SUBSET;IN];*)
  DISCH_ALL_TAC;
  USE 12 (SPEC `i:num`);
  AND 12;
  UND 12;
  EXPAND_TAC "cond";
  (CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV));
  DISCH_ALL_TAC;
  TYPE_THEN `((f o sn) i)  IN closed_ball (X,d) (f (sn n)) (R * twopow (--: (&:n)))` SUBGOAL_TAC;
  KILL 1;
  KILL 0;
  KILL 2;
  KILL 3;
  KILL 5;
  KILL 4;
  JOIN  21 18;
  USE 0 (MATCH_MP SUBSET_TRANS);
  ALL_TAC; (* "CC5"; *)
  ASM_MESON_TAC[IN;o_DEF;SUBSET];
  REWRITE_TAC[GSYM REAL_MUL_ASSOC];
  UND 15;
  TYPE_THEN  `r = R * twopow (--: (&:n))` ABBREV_TAC;
  UND 0;
  REWRITE_TAC[IN];
  MESON_TAC[BALL_DIST_CLOSED];
  ]);;

  (* }}} *)

let countable_cover = prove_by_refinement(
  `!(X:A->bool) d U. (metric_space(X,d)) /\ (totally_bounded(X,d)) /\
       (X SUBSET (UNIONS U)) /\ (U SUBSET (top_of_metric(X,d))) ==>
     (?V. (V SUBSET U) /\ (X SUBSET (UNIONS V)) /\ (COUNTABLE V))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  TYPE_THEN `(?Z. COUNTABLE Z /\ dense (top_of_metric (X,d)) Z)` SUBGOAL_TAC;
  ASM_MESON_TAC[countable_dense];
  DISCH_ALL_TAC;
  CHO 4;
  TYPE_THEN  `S = {(z,n) | ?A. (Z z) /\ (open_ball(X,d) z (twopow(--: (&:n))) SUBSET A) /\ U A}` ABBREV_TAC ;
  TYPE_THEN `COUNTABLE S` SUBGOAL_TAC;
  IMATCH_MP_TAC  (INST_TYPE [`:A#num`,`:A`] COUNTABLE_IMAGE);
  TYPE_THEN `{(z,(n:num)) | (Z z) /\ (UNIV n)}` EXISTS_TAC ;
  CONJ_TAC ;
  IMATCH_MP_TAC  countable_prod;
  ASM_REWRITE_TAC [NUM_COUNTABLE];
  TYPE_THEN `I:(A#num) -> (A#num)` EXISTS_TAC;
  REWRITE_TAC[IMAGE_I;UNIV;SUBSET];
  IN_OUT_TAC;
  EXPAND_TAC "S";
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  ASM_MESON_TAC[GSPEC];
  DISCH_TAC;
  TYPE_THEN `!z n. (S (z,n) ==> ?A. Z z /\ open_ball (X,d) z (twopow (--: (&:n))) SUBSET A /\ U A)` SUBGOAL_TAC;
  EXPAND_TAC "S";
  REWRITE_TAC[IN_ELIM_THM'];
  DISCH_ALL_TAC;
  CHO 7;
  CHO 7;
  AND 7;
  CHO 8;
  TYPE_THEN `A` EXISTS_TAC;
  ASM_MESON_TAC[PAIR_EQ];
  DISCH_TAC ;
  LEFT 7 "A";
  LEFT 7 "A";
  LEFT 7 "A";
  CHO 7;
  ALL_TAC ; (* "cc1"; *)
  TYPE_THEN `IMAGE (\ (z,n). A z n) S` EXISTS_TAC;
  SUBCONJ_TAC ;
  REWRITE_TAC[SUBSET;IN_IMAGE];
  NAME_CONFLICT_TAC;
  TYPE_THEN `Azn:A->bool`  X_GEN_TAC;
  DISCH_THEN (X_CHOOSE_TAC `zn:A#num`);
  USE 8 (SUBS [(ISPEC `zn:A#num` (GSYM PAIR))]);
  USE 8 (GBETA_RULE);
  TYPE_THEN `z = FST zn`  ABBREV_TAC ;
  TYPE_THEN `n = SND zn`  ABBREV_TAC ;
  IN_OUT_TAC;
  ASM_MESON_TAC[];
  DISCH_TAC;
  CONJ_TAC ;
  REWRITE_TAC[SUBSET];
  USE 2 (REWRITE_RULE[SUBSET;IN_UNIONS]);
  IN_OUT_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `x` (  USE 6 o SPEC);
  REWR 6;
  CHO 6;
  TYPE_THEN `top_of_metric (X,d) t` SUBGOAL_TAC;
  AND 6;
  UND 10;
  UND 5;
  REWRITE_TAC[SUBSET;IN];
  MESON_TAC[];
  ASM_SIMP_TAC[top_of_metric_nbd];
  DISCH_ALL_TAC;
  TYPE_THEN `x` (USE 11 o SPEC);
  IN_OUT_TAC;
  REWR 0;
  CHO 0;
  AND 0;
  ASSUME_TAC (SPECL[`&.1`;`r:real`] twopow_eps);
  CHO 13;
  USE 13 (CONV_RULE REDUCE_CONV);
  REWR 13;
  TYPEL_THEN [`X`;`d`;`x`] (fun t-> USE 13 (MATCH_MP (SPECL t open_ball_nest)));
  JOIN 13 0;
  USE 0 (MATCH_MP SUBSET_TRANS);
  ASSUME_TAC (SPEC `(--: (&:n))` twopow_pos);
  WITH 3 (MATCH_MP top_of_metric_top);
  AND 7;
  COPY 7;
  COPY 14;
  JOIN  14 7;
  USE 7 (MATCH_MP dense_subset);
  UND 16;
  ASM_SIMP_TAC [dense_open];
  DISCH_TAC ;
  TYPE_THEN `(open_ball(X,d) x (twopow (--: (&:(n+1)))))` (USE 14 o SPEC);
  ALL_TAC ; (* "cc2"; *)
  TYPE_THEN `open_ball (X,d) x (twopow (--: (&:(n +| 1)))) x` SUBGOAL_TAC;
  IMATCH_MP_TAC  open_ball_nonempty;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  TYPE_THEN `?z. (Z z) /\ (open_ball(X,d) x (twopow (--: (&:(n+1)))) z)` SUBGOAL_TAC;
  UND 14;
  REWRITE_TAC[open_DEF];
  ASM_SIMP_TAC[open_ball_open];
  UND 16;
  TYPE_THEN `B = open_ball (X,d) x (twopow (--: (&:(n +| 1))))` ABBREV_TAC ;
  REWRITE_TAC[INTER;IN];
  POP_ASSUM_LIST (fun t->ALL_TAC);
  REWRITE_TAC[EMPTY_NOT_EXISTS];
  REWRITE_TAC[IN_ELIM_THM'];
  MESON_TAC[];
  DISCH_TAC;
  CHO 18;
  AND 18;
  WITH 3 (MATCH_MP top_of_metric_unions);
  USE 20 (SYM);
  REWR 7;
  TYPE_THEN `X z` SUBGOAL_TAC;
  UND 7;
  UND 19;
  MESON_TAC[SUBSET;IN];
  DISCH_TAC;
  TYPE_THEN `open_ball (X,d) z (twopow (--: (&:(n +| 1)))) x` SUBGOAL_TAC;
  ASM_MESON_TAC[ball_symm];
  DISCH_TAC;
  ALL_TAC ; (* "cc3"; *)
  REWRITE_TAC[UNIONS;IN_IMAGE;IN_ELIM_THM'];
  REWRITE_TAC[IN];
  LEFT_TAC "x";
  LEFT_TAC "x";
  TYPE_THEN `(z,n+1)` EXISTS_TAC;
  TYPE_THEN `A z (n+1)` EXISTS_TAC;
  GBETA_TAC;
  EXPAND_TAC "S";
  REWRITE_TAC[IN_ELIM_THM'];
  LEFT_TAC "z'";
  TYPE_THEN `z` EXISTS_TAC;
  LEFT_TAC "n'";
  TYPE_THEN `n + 1` EXISTS_TAC;
  REWRITE_TAC[];
  LEFT_TAC "A";
  TYPE_THEN `t` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ALL_TAC ; (* "cc4"; *)
  SUBCONJ_TAC ;
  TYPE_THEN `open_ball (X,d) z (twopow (--: (&:(n +| 1)))) SUBSET (open_ball (X,d) x (twopow (--: (&:n))))`  SUBGOAL_TAC ;
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [(GSYM twopow_double)]));
  IMATCH_MP_TAC  ball_subset_ball;
  ASM_REWRITE_TAC[];
  UND 0;
  MESON_TAC[SUBSET_TRANS];
  DISCH_TAC ;
  TYPEL_THEN [`z`;`n+1`] (fun t -> USE 10 (SPECL t));
  USE 10 (REWRITE_RULE [SUBSET ]);
  IN_OUT_TAC ;
  ALL_TAC ; (* "cc5" *)
  TYPE_THEN `S (z,n +| 1)` SUBGOAL_TAC ;
  EXPAND_TAC "S";
  REWRITE_TAC[IN_ELIM_THM' ];
  TYPE_THEN `z` EXISTS_TAC ;
  TYPE_THEN `n + 1` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `t` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_TAC ;
  REWR 13;
  AND  13;
  TYPE_THEN `x` (USE 25 o SPEC );
  UND 25;
  ASM_REWRITE_TAC[];
  TYPE_THEN `S` ( fun t-> IMATCH_MP_TAC  ( ISPEC t COUNTABLE_IMAGE)) ;
  ASM_REWRITE_TAC[];
  TYPE_THEN `\ (z,n). A z n` EXISTS_TAC;
  REWRITE_TAC[SUBSET_REFL ];
  ]);;

  (* }}} *)

let complete_compact = prove_by_refinement(
  `!(X:A->bool) d . (metric_space(X,d)) /\ (totally_bounded(X,d)) /\
  (complete (X,d)) ==> (compact (top_of_metric(X,d)) X)`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[compact];
  CONJ_TAC ;
  UND 0;
  SIMP_TAC[GSYM   top_of_metric_unions ];
  REWRITE_TAC[SUBSET_REFL];
  GEN_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `(?V'. (V' SUBSET V) /\ (X SUBSET (UNIONS V')) /\ (COUNTABLE V'))` SUBGOAL_TAC ;
  IMATCH_MP_TAC  countable_cover;
  TYPE_THEN `d` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  DISCH_ALL_TAC;
  ALL_TAC; (* ASM_MESON_TAC[]; *)
  ALL_TAC; (* DISCH_THEN (CHOOSE_THEN MP_TAC); *)
  ALL_TAC; (* DISCH_ALL_TAC;  *)
  USE 7 (REWRITE_RULE[COUNTABLE;GE_C;UNIV]);
  IN_OUT_TAC;
  CHO 0;
  TYPE_THEN `B = \i. (IMAGE f { u | (u <=| i )  /\ V' (f u)}) ` ABBREV_TAC ;
  TYPE_THEN `?i . UNIONS (B i ) = X ` ASM_CASES_TAC;
  CHO 9;
  TYPE_THEN `B i ` EXISTS_TAC;
  EXPAND_TAC "B";
  CONJ_TAC;
  REWRITE_TAC[IMAGE;SUBSET ;IN  ];
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  NAME_CONFLICT_TAC;
  UND 2;
  REWRITE_TAC[SUBSET;IN ];
  MESON_TAC[];
  CONJ_TAC ;
  IMATCH_MP_TAC  FINITE_IMAGE;
  IMATCH_MP_TAC  FINITE_SUBSET;
  TYPE_THEN `{u | u <=| i }` EXISTS_TAC;
  REWRITE_TAC[FINITE_NUMSEG_LE;SUBSET;IN ;IN_ELIM_THM' ];
  MESON_TAC[];
  UND 9;
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  EXPAND_TAC "B";
  REWRITE_TAC[SUBSET_REFL ];
  ALL_TAC ; (* "sv1" *)
  LEFT 9 "i";
  TYPE_THEN `UNIONS V' SUBSET X` SUBGOAL_TAC;
  JOIN 2 3;
  USE 2 (MATCH_MP SUBSET_TRANS );
  USE 2 (MATCH_MP UNIONS_UNIONS );
  UND 2;
  ASM_MESON_TAC[top_of_metric_unions ];
  DISCH_TAC ;
  TYPE_THEN `!i. UNIONS (B i) SUBSET X` SUBGOAL_TAC;
  GEN_TAC;
  UND 10;
  EXPAND_TAC "B";
  REWRITE_TAC[SUBSET;IN_UNIONS;IN_IMAGE  ];
  REWRITE_TAC[IN;IN_ELIM_THM'  ];
  MESON_TAC[];
  DISCH_TAC ;
  COPY 11;
  COPY 9;
  JOIN 12 13;
  LEFT 12 "i";
  USE 12 (REWRITE_RULE [GSYM PSUBSET ;PSUBSET_ALT;IN  ]);
  LEFT 12 "a";
  LEFT 12 "a";
  CHO 12;
  ALL_TAC ; (* "sv2" *)
  TYPE_THEN `(?ss. subseq ss /\ converge (X,d) (a o ss))` SUBGOAL_TAC;
  IMATCH_MP_TAC  convergent_subseq ;
  ASM_REWRITE_TAC[sequence];
  REWRITE_TAC[SUBSET;UNIV;IN_IMAGE  ];
  REWRITE_TAC[IN];
  ASM_MESON_TAC[];
  DISCH_TAC;
  CHO 13;
  AND 13;
  COPY 13;
  USE 13 (REWRITE_RULE[converge;IN ]);
  CHO 13;
  AND 13;
  USE 1 (REWRITE_RULE[SUBSET;UNIONS;IN;IN_ELIM_THM' ]);
  TYPE_THEN `x` (USE 1 o SPEC);
  REWR 1;
  CHO 1;
  TYPE_THEN `u` (USE 0 o SPEC);
  REWR 0;
  X_CHO 0 `j:num`;
  TYPE_THEN `(UNIONS (B j)) x` SUBGOAL_TAC;
  EXPAND_TAC "B";
  REWRITE_TAC[UNIONS;IN_IMAGE ];
  REWRITE_TAC[IN;IN_ELIM_THM'  ];
  TYPE_THEN `u` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `j` EXISTS_TAC;
  ASM_MESON_TAC[ARITH_RULE `j <=| j`];
  DISCH_TAC;
  TYPE_THEN `u SUBSET (UNIONS (B j))` SUBGOAL_TAC;
  IMATCH_MP_TAC  sub_union;
  EXPAND_TAC "B";
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM'  ];
  TYPE_THEN `j` EXISTS_TAC;
  ASM_MESON_TAC[ARITH_RULE `j <=| j`];
  DISCH_TAC;
  JOIN 2 3;
  USE 2 (MATCH_MP SUBSET_TRANS);
  ALL_TAC ; (* "sv3" *)
  TYPE_THEN `top_of_metric(X,d) u` SUBGOAL_TAC;
  USE 2 (REWRITE_RULE[SUBSET;IN ]);
  ASM_MESON_TAC[];
  ASM_SIMP_TAC[top_of_metric_nbd];
  REWRITE_TAC[IN ];
  DISCH_ALL_TAC;
  TYPE_THEN `x` (USE 19 o SPEC);
  REWR 1;
  REWR 19;
  CHO 19;
  TYPE_THEN `r` (USE 13 o SPEC);
  CHO 13;
  REWR 13;
  REWR 0;
  TYPE_THEN `n +| (j)` (USE 13 o SPEC);
  USE 13 (REWRITE_RULE[ARITH_RULE `n<=| (n+| a)`]);
  AND 19;
  TYPE_THEN `u ((a o ss) (n +| j) )` SUBGOAL_TAC;
  USE 19 (REWRITE_RULE[SUBSET;open_ball;IN ;IN_ELIM_THM' ]);
  TYPE_THEN `((a o ss) (n +| j))` (USE 19 o SPEC);
  ASM_REWRITE_TAC[];
  UND 19;
  DISCH_THEN IMATCH_MP_TAC  ;
  ASM_REWRITE_TAC[];
  TYPE_THEN `(ss (n +| j))` (USE 12 o SPEC);
  ASM_REWRITE_TAC[o_DEF ];
  DISCH_TAC;
  TYPE_THEN `z = ((a o ss) (n +| j))` ABBREV_TAC;
  TYPE_THEN `UNIONS (B (ss (n+| j))) ((a o ss) (n +| j))` SUBGOAL_TAC;
  EXPAND_TAC "B";
  ASM_REWRITE_TAC[];
  REWRITE_TAC[UNIONS;IN_IMAGE];
  REWRITE_TAC[IN; IN_ELIM_THM'];
  TYPE_THEN `u` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `j` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC  (ARITH_RULE `j <= a /\ a <= ss(a) ==> (j <=| (ss (a)))`);
  ASM_SIMP_TAC[SEQ_SUBLE];
  ARITH_TAC;
  REWRITE_TAC[o_DEF];
  TYPE_THEN `ss(n +| j)` (USE 12 o SPEC);
  UND 12;
  MESON_TAC[];
  ]);;
  (* }}} *)

let uniformly_continuous = euclid_def
  `uniformly_continuous (f:A->B) ((X:A->bool),dX) ((Y:B->bool),dY) <=>
  (!epsilon. ?delta. (&.0 < epsilon) ==> (&.0 <. delta) /\
    (!x y. (X x) /\ (X y) /\
         (dX x y < delta) ==> (dY (f x) (f y) < epsilon)))`;;

(* NB. It is not part of the hypothesis on metric_continuous
   that the IMAGE of f on X is contained in Y.  Hence the
   extra hypothesis.  *)

let compact_uniformly_continuous = prove_by_refinement(
  `!f X dX Y dY. metric_continuous f (X,dX) (Y,dY) /\ (metric_space(X,dX))
    /\ (metric_space(Y,dY)) /\ (compact(top_of_metric(X,dX)) X) /\
    (IMAGE f X SUBSET Y) ==>
    uniformly_continuous (f:A->B) ((X:A->bool),dX) ((Y:B->bool),dY)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[uniformly_continuous;metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  GEN_TAC;
  LEFT 0 "epsilon";
  TYPE_THEN `epsilon/(&.2)` (USE 0 o SPEC);
  LEFT 0 "delta";
  CHO 0;
  TYPE_THEN `cov = IMAGE (\x. open_ball (X,dX) x ((delta x)/(&.2))) X` ABBREV_TAC;
  USE 3 (REWRITE_RULE[compact]);
  UND 3;
  ASM_SIMP_TAC[GSYM top_of_metric_unions;SUBSET_REFL ];
  DISCH_TAC;
  TYPE_THEN `cov` (USE 3 o SPEC);
  CONV_TAC (quant_right_CONV  "delta");
  DISCH_TAC;
  WITH 6 (ONCE_REWRITE_RULE [GSYM REAL_LT_HALF1]);
  REWR 0;
  TYPE_THEN `!x. (&.0 < (delta x)/(&.2))` SUBGOAL_TAC;
  ASM_MESON_TAC[REAL_LT_HALF1];
  DISCH_TAC;
  TYPE_THEN `X SUBSET UNIONS cov /\ cov SUBSET top_of_metric (X,dX)` SUBGOAL_TAC;
  SUBCONJ_TAC;
  REWRITE_TAC[SUBSET;UNIONS;IN;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  TYPE_THEN `open_ball (X,dX) x ((delta x)/(&.2))` EXISTS_TAC;
  CONJ_TAC;
  EXPAND_TAC "cov";
  REWRITE_TAC[IMAGE;IN ;IN_ELIM_THM'  ];
  ASM_MESON_TAC[];
  IMATCH_MP_TAC  (REWRITE_RULE[IN] open_ball_nonempty);
  ASM_REWRITE_TAC[];
  DISCH_TAC ;
  REWRITE_TAC[SUBSET;IN ];
  EXPAND_TAC "cov";
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM' ];
  NAME_CONFLICT_TAC;
  DISCH_ALL_TAC;
  CHO 10;
  AND 10;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[open_ball_open];
  DISCH_TAC;
  REWR 3;
  CHO 3;
  ALL_TAC; (* "cc1"; *)
  AND 3;
  AND 3;
  JOIN 11 10;
  UND 10;
  EXPAND_TAC "cov";
  DISCH_TAC;
(*** Modified by JRH for changed theorem name
  USE 10 (MATCH_MP FINITE_SUBSET_IMAGE);
 ***)
  USE 10 (MATCH_MP FINITE_SUBSET_IMAGE_IMP);
  X_CHO 10 `S:A->bool`;
  TYPE_THEN `ds = IMAGE delta S` ABBREV_TAC ;
  TYPE_THEN `(FINITE ds) /\ ( !x. (ds x) ==> (&.0 <. x) )` SUBGOAL_TAC;
  EXPAND_TAC "ds";
  CONJ_TAC;
  IMATCH_MP_TAC  FINITE_IMAGE ;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM' ];
  NAME_CONFLICT_TAC ;
  DISCH_ALL_TAC;
  CHO 12;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  USE 12 (MATCH_MP min_finite_delta);
  CHO 12;
  TYPE_THEN `delta'/(&.2)` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ALL_TAC ; (* "cc2" *)
  ASM_REWRITE_TAC[REAL_LT_HALF1];
  DISCH_ALL_TAC;
  AND 10;
  AND 10;
  USE 10(  MATCH_MP UNIONS_UNIONS );
  JOIN 3 10;
  USE 3 (MATCH_MP SUBSET_TRANS);
  USE 3 (REWRITE_RULE [SUBSET;IN;UNIONS;IN_ELIM_THM'  ]);
  USE 3 (REWRITE_RULE[IMAGE;IN ;IN_ELIM_THM' ]);
  TYPE_THEN `x` (WITH 3 o SPEC);
  TYPE_THEN `y` (WITH 3 o SPEC);
  KILL 3; (* start of yest *)
  H_MATCH_MP (HYP "18")(HYP "14");
  H_MATCH_MP (HYP "10") (HYP "13");
  CHO 19;
  CHO 3;
  AND 19;
  CHO 20;
  AND 20;
  USE 20 (REWRITE_RULE [open_ball]);
  REWR 19;
  USE 19 (REWRITE_RULE [IN_ELIM_THM']);
  AND 19;
  AND 19;
  TYPE_THEN `dX x' x < delta x'` SUBGOAL_TAC;
  UND 19;
  IMATCH_MP_TAC  (REAL_ARITH `((u <. v) ==> (a< u)==>(a <v))`);
  TYPE_THEN `x'` (USE 8 o SPEC);
  UND 8;
  REWRITE_TAC[REAL_LT_HALF2;REAL_LT_HALF1 ];
  DISCH_TAC;
  ALL_TAC ; (* cc3 *)
  TYPE_THEN `dX x' y < delta x'` SUBGOAL_TAC;
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM REAL_HALF_DOUBLE]));
  IMATCH_MP_TAC  (REAL_ARITH `(dX x' x <. u) /\ (dX x y <. u) /\ (dX x' y <= dX x' x +. dX x y) ==> (dX x' y <. u + u)`);
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 15;
  IMATCH_MP_TAC  (REAL_ARITH `((u <=. v) ==> (a< u)==>(a <v))`);
  IMATCH_MP_TAC  (REAL_ARITH `(u + u) <= (v +. v) ==> (u <= v)`);
  REWRITE_TAC[REAL_HALF_DOUBLE];
  AND 12;
  UND 12;
  DISCH_THEN (MATCH_MP_TAC);
  EXPAND_TAC "ds";
  REWRITE_TAC[IMAGE;IN; IN_ELIM_THM' ];
  UND 21;
  MESON_TAC[];
  IMATCH_MP_TAC  metric_space_triangle;
  TYPE_THEN `X` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM REAL_HALF_DOUBLE]));
  TYPE_THEN `(dY (f x) (f x') <. u0) /\ (dY (f x') (f y) <. u0) /\ (dY (f x) (f y) <= (dY (f x) (f x')) + (dY (f x') (f y))) ==> ((dY (f x) (f y)) < u0 + u0)` (fun t-> (IMATCH_MP_TAC    (REAL_ARITH t)));
  TYPE_THEN `x'` (USE 0 o SPEC);
  AND 0;
  USE 0 (REWRITE_RULE[IN ]);
  TYPE_THEN `y` (WITH  0  o SPEC);
  TYPE_THEN `x` (USE 0 o  SPEC);
  ALL_TAC; (* cc4 *)
  TYPE_THEN `Y (f x) /\ Y (f y) /\ Y (f x')` SUBGOAL_TAC;
  UND 4;
  REWRITE_TAC[SUBSET;IN_IMAGE;  ];
  REWRITE_TAC[IN ];
  UND 13;
  UND 14;
  UND 22;
  MESON_TAC[];
  DISCH_ALL_TAC;
  CONJ_TAC;
  TYPE_THEN `dY (f x) (f x') = dY (f x') (f x)` SUBGOAL_TAC;
  UND 2;
  UND 28;
  UND 30;
  TYPEL_THEN [`Y`;`dY`;`f x`;`f x'`] (fun t-> MP_TAC(ISPECL t metric_space_symm));
  MESON_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  UND 0;
  DISCH_THEN IMATCH_MP_TAC ;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 27;
  DISCH_THEN IMATCH_MP_TAC ;
  ASM_REWRITE_TAC[];
  TYPEL_THEN [`Y`;`dY`;`f x`;`f x'`;`f y`] (fun t-> MP_TAC(ISPECL t metric_space_triangle));
  DISCH_THEN IMATCH_MP_TAC ;
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

(* I'm rather surprised that this lemma did not need the
   hypothesis that U and- V are topologies. *)

let image_compact = prove_by_refinement(
  `!U V (f:A->B) K. (continuous f U V ) /\
      (compact U K) /\ (IMAGE f K SUBSET (UNIONS V))
  ==> (compact V (IMAGE f K))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[compact];
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  TYPE_THEN `cov = IMAGE (\v. preimage (UNIONS U) f v ) V'`  ABBREV_TAC ;
  TYPE_THEN `cov SUBSET U` SUBGOAL_TAC ;
  EXPAND_TAC "cov";
  REWRITE_TAC[SUBSET;IN_IMAGE ];
  NAME_CONFLICT_TAC;
  GEN_TAC;
  DISCH_ALL_TAC;
  CHO 6;
  AND 6;
  ASM_REWRITE_TAC[];
  USE 4 (REWRITE_RULE[SUBSET]);
  TYPE_THEN `x'` (USE 4 o SPEC);
  REWR 4;
  UND 4;
  UND 0;
  REWRITE_TAC[continuous];
  MESON_TAC[];
  TYPE_THEN `K SUBSET UNIONS cov` SUBGOAL_TAC;
  ALL_TAC; (* ic1 *)
  UND 3;
  REWRITE_TAC[SUBSET;IN_IMAGE ];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  LEFT 3 "x'";
  DISCH_ALL_TAC;
  LEFT 3 "x'";
  TYPE_THEN `x` (USE 3 o SPEC);
  TYPE_THEN `f x` (USE 3 o SPEC);
  REWR 3;
  UND 3;
  REWRITE_TAC[UNIONS;IN;IN_ELIM_THM'  ];
  USE 5 (REWRITE_RULE[IMAGE]);
  EXPAND_TAC "cov";
  REWRITE_TAC[IN_ELIM_THM';IN ];
  DISCH_ALL_TAC;
  TYPE_THEN `exists u. V' u /\ u(f x)` SUBGOAL_TAC;
  ASM_MESON_TAC[];
  DISCH_TAC;
  CHO 7;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x");
  TYPE_THEN `u` EXISTS_TAC;
  NAME_CONFLICT_TAC;
  TYPE_THEN `preimage (UNIONS U) f u` EXISTS_TAC;
  ASM_REWRITE_TAC[preimage;IN_ELIM_THM' ;IN ];
  USE 1 (REWRITE_RULE[compact;SUBSET;IN  ]);
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  USE 1 (REWRITE_RULE[compact]);
  AND 1;
  TYPE_THEN `cov` (USE 1 o SPEC);
  REWR 1;
  CHO 1;
  ALL_TAC ; (* ic2 *)
  TYPE_THEN `(?V''. V'' SUBSET V' /\ FINITE V'' /\ (W = IMAGE (\v. preimage (UNIONS U) f v) V''))` SUBGOAL_TAC;
  IMATCH_MP_TAC  finite_subset ;
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  CHO 9;
  TYPE_THEN `V''` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[SUBSET;IN_IMAGE];
  REWRITE_TAC[IN;UNIONS;IN_ELIM_THM' ];
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x'");
  CONV_TAC (quant_left_CONV "x'");
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  AND 1;
  AND 1;
  USE 1 (REWRITE_RULE[SUBSET;UNIONS;IN;IN_ELIM_THM'  ]);
  TYPE_THEN `x'` (USE 1 o SPEC);
  REWR 1;
  CHO 1;
  AND 1;
  USE 14 (REWRITE_RULE[IMAGE;IN ;IN_ELIM_THM' ]);
  TYPE_THEN `u':B->bool` (X_CHO 14);
  TYPE_THEN `u'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  UND 1;
  ASM_REWRITE_TAC[preimage;IN;IN_ELIM_THM' ];
  MESON_TAC [];
  ]);;
  (* }}} *)

let metric_bounded = euclid_def
  `metric_bounded (X,d) <=>
     ?(x:A) r. X SUBSET (open_ball(X,d) x r)`;;

let euclid_ball_cube = prove_by_refinement(
  `!n x r. ?N. (open_ball(euclid n,d_euclid) x r) SUBSET
      {x | euclid n x /\ (!i. abs (x i) <= &N)}`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:6806:4:euclid_ball_cube:0", {miz|!(n:num) (x:num->real) (r:real).
    ?(N:num).
        (euclid'open_ball:((num->real)->bool)#((num->real)->(num->real)->real)->(num->real)->real->(num->real)->bool)
        ((euclid'euclid:num->(num->real)->bool) (n:num),
         (euclid'd_euclid:(num->real)->(num->real)->real))
        (x:num->real)
        (r:real) SUBSET
        {(x:num->real) | (euclid'euclid:num->(num->real)->bool) (n:num)
                         (x:num->real) /\
                         (!(i:num).
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((x:num->real) (i:num)))
                              ((real_of_num:num->real)(N:num)))} [1]
proof
  !(x:num->real) (r:real) (n:num).
      ?(N:num).
          (euclid'open_ball:((num->real)->bool)#((num->real)->(num->real)->real)->(num->real)->real->(num->real)->bool)
          ((euclid'euclid:num->(num->real)->bool) (n:num),
           (euclid'd_euclid:(num->real)->(num->real)->real))
          (x:num->real)
          (r:real) SUBSET
          {(x:num->real) | (euclid'euclid:num->(num->real)->bool)
                           (n:num)
                           (x:num->real) /\
                           (!(i:num).
                                (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((x:num->real) (i:num)))
                                ((real_of_num:num->real)(N:num)))} [2]
  proof
    let x be num->real;
    let r be real;
    let n be num;
    (!(x:real).
         ?(n:num).
             (real_le:real->real->bool) (x:real)
             ((real_of_num:num->real)(n:num)))
    ==> (?(N:num).
             !(x':num->real).
                 (euclid'euclid:num->(num->real)->bool) (n:num)
                 (x:num->real) /\
                 (euclid'euclid:num->(num->real)->bool) (n:num)
                 (x':num->real) /\
                 (real_lt:real->real->bool)
                 ((euclid'd_euclid:(num->real)->(num->real)->real)
                  (x:num->real)
                 (x':num->real))
                 (r:real)
                 ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                     (x':num->real) /\
                     (!(i:num).
                          (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((x':num->real) (i:num)))
                          ((real_of_num:num->real)(N:num)))) [3]
    proof
      assume !(x:real).
                 ?(n:num).
                     (real_le:real->real->bool) (x:real)
                     ((real_of_num:num->real)(n:num)) [4];
      (?(n:num).
           (real_le:real->real->bool)
           ((real_add:real->real->real)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             (x:num->real)
            (\(i:num). (real_of_num:num->real)0))
           (r:real))
           ((real_of_num:num->real)(n:num)))
      ==> (?(N:num).
               !(x':num->real).
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   (x:num->real) /\
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   (x':num->real) /\
                   (real_lt:real->real->bool)
                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                    (x:num->real)
                   (x':num->real))
                   (r:real)
                   ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                       (x':num->real) /\
                       (!(i:num).
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((x':num->real) (i:num)))
                            ((real_of_num:num->real)(N:num)))) [5]
      proof
        assume ?(n:num).
                   (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((euclid'd_euclid:(num->real)->(num->real)->real)
                     (x:num->real)
                    (\(i:num). (real_of_num:num->real)0))
                   (r:real))
                   ((real_of_num:num->real)(n:num)) [6];
        !(N:num).
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((euclid'd_euclid:(num->real)->(num->real)->real)
              (x:num->real)
             (\(i:num). (real_of_num:num->real)0))
            (r:real))
            ((real_of_num:num->real)(N:num))
            ==> (?(N:num).
                     !(x':num->real).
                         (euclid'euclid:num->(num->real)->bool) (n:num)
                         (x:num->real) /\
                         (euclid'euclid:num->(num->real)->bool) (n:num)
                         (x':num->real) /\
                         (real_lt:real->real->bool)
                         ((euclid'd_euclid:(num->real)->(num->real)->real)
                          (x:num->real)
                         (x':num->real))
                         (r:real)
                         ==> (euclid'euclid:num->(num->real)->bool)
                             (n:num)
                             (x':num->real) /\
                             (!(i:num).
                                  (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)))) [7]
        proof
          let N be num;
          assume (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                   (x:num->real)
                  (\(i:num). (real_of_num:num->real)0))
                 (r:real))
                 ((real_of_num:num->real)(N:num)) [8];
          !(x':num->real).
              (euclid'euclid:num->(num->real)->bool) (n:num)
              (x:num->real)
              ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x':num->real)
              ==> (real_lt:real->real->bool)
                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                   (x:num->real)
                  (x':num->real))
                  (r:real)
              ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x':num->real) /\
                  (!(i:num).
                       (real_le:real->real->bool)
                       ((real_abs:real->real) ((x':num->real) (i:num)))
                       ((real_of_num:num->real)(N:num))) [9]
          proof
            let x' be num->real;
            assume (euclid'euclid:num->(num->real)->bool) (n:num)
                   (x:num->real) [10];
            assume (euclid'euclid:num->(num->real)->bool) (n:num)
                   (x':num->real) [11];
            assume (real_lt:real->real->bool)
                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                    (x:num->real)
                   (x':num->real))
                   (r:real) [12];
            !(i:num).
                (real_le:real->real->bool)
                ((real_abs:real->real) ((x':num->real) (i:num)))
                ((real_of_num:num->real)(N:num)) [13]
            proof
              let i be num;
              (!(n:num) (x:num->real) (y:num->real) 
                   (i:num).
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   (x:num->real) /\
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   (y:num->real)
                   ==> (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((x:num->real) (i:num))
                       ((y:num->real) (i:num))))
                       ((euclid'd_euclid:(num->real)->(num->real)->real)
                        (x:num->real)
                       (y:num->real)))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real) ((x':num->real) (i:num)))
                  ((real_of_num:num->real)(N:num)) [14]
              proof
                assume !(n:num) (x:num->real) (y:num->real) 
                           (i:num).
                           (euclid'euclid:num->(num->real)->bool)
                           (n:num)
                           (x:num->real) /\
                           (euclid'euclid:num->(num->real)->bool)
                           (n:num)
                           (y:num->real)
                           ==> (real_le:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((x:num->real) (i:num))
                               ((y:num->real) (i:num))))
                               ((euclid'd_euclid:(num->real)->(num->real)->real)
                                (x:num->real)
                               (y:num->real)) [15];
                ((euclid'euclid:num->(num->real)->bool) (n:num)
                 (x':num->real) /\
                 (euclid'euclid:num->(num->real)->bool) (n:num)
                 (\(i:num). (real_of_num:num->real)0)
                 ==> (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      ((x':num->real) (i:num))
                     ((\(i:num). (real_of_num:num->real)0) (i:num))))
                     ((euclid'd_euclid:(num->real)->(num->real)->real)
                      (x':num->real)
                     (\(i:num). (real_of_num:num->real)0)))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) ((x':num->real) (i:num)))
                    ((real_of_num:num->real)(N:num)) [16]
                proof
                  assume (euclid'euclid:num->(num->real)->bool) (n:num)
                         (x':num->real) /\
                         (euclid'euclid:num->(num->real)->bool) (n:num)
                         (\(i:num). (real_of_num:num->real)0)
                         ==> (real_le:real->real->bool)
                             ((real_abs:real->real)
                             ((real_sub:real->real->real)
                              ((x':num->real) (i:num))
                             ((\(i:num). (real_of_num:num->real)0)
                             (i:num))))
                             ((euclid'd_euclid:(num->real)->(num->real)->real)
                              (x':num->real)
                             (\(i:num). (real_of_num:num->real)0)) [17];
                  ((euclid'euclid:num->(num->real)->bool) (n:num)
                   (x':num->real) /\
                   (euclid'euclid:num->(num->real)->bool) (n:num)
                   (\(i:num). (real_of_num:num->real)0)
                   ==> (real_le:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((x':num->real) (i:num))
                       ((real_of_num:num->real)0)))
                       ((euclid'd_euclid:(num->real)->(num->real)->real)
                        (x':num->real)
                       (\(i:num). (real_of_num:num->real)0)))
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real) ((x':num->real) (i:num)))
                      ((real_of_num:num->real)(N:num)) [18]
                  proof
                    assume (euclid'euclid:num->(num->real)->bool)
                           (n:num)
                           (x':num->real) /\
                           (euclid'euclid:num->(num->real)->bool)
                           (n:num)
                           (\(i:num). (real_of_num:num->real)0)
                           ==> (real_le:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real)
                                ((x':num->real) (i:num))
                               ((real_of_num:num->real)0)))
                               ((euclid'd_euclid:(num->real)->(num->real)->real)
                                (x':num->real)
                               (\(i:num). (real_of_num:num->real)0)) [19];
                    ((euclid'euclid:num->(num->real)->bool) (n:num)
                     (x':num->real) /\
                     (euclid'euclid:num->(num->real)->bool) (n:num)
                     (\(i:num). (real_of_num:num->real)0)
                     ==> (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((x':num->real) (i:num)))
                         ((euclid'd_euclid:(num->real)->(num->real)->real)
                          (x':num->real)
                         (\(i:num). (real_of_num:num->real)0)))
                    ==> (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((x':num->real) (i:num)))
                        ((real_of_num:num->real)(N:num)) [20]
                    proof
                      assume (euclid'euclid:num->(num->real)->bool)
                             (n:num)
                             (x':num->real) /\
                             (euclid'euclid:num->(num->real)->bool)
                             (n:num)
                             (\(i:num). (real_of_num:num->real)0)
                             ==> (real_le:real->real->bool)
                                 ((real_abs:real->real)
                                 ((x':num->real) (i:num)))
                                 ((euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x':num->real)
                                 (\(i:num). (real_of_num:num->real)0)) [21];
                      (euclid'euclid:num->(num->real)->bool) (n:num)
                      (\(i:num). (real_of_num:num->real)0) [22]
                        by MIZ3_HOL_CONTEXT ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"] (REWRITE_TAC [euclid]),8,12,11,10,21;
                      (euclid'euclid:num->(num->real)->bool) (n:num)
                      (\(i:num). (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((x':num->real) (i:num)))
                          ((real_of_num:num->real)(N:num)) [23]
                      proof
                        assume (euclid'euclid:num->(num->real)->bool)
                               (n:num)
                               (\(i:num). (real_of_num:num->real)0) [24];
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((x':num->real) (i:num)))
                        ((euclid'd_euclid:(num->real)->(num->real)->real)
                         (x':num->real)
                        (\(i:num). (real_of_num:num->real)0))
                        ==> (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((x':num->real) (i:num)))
                            ((real_of_num:num->real)(N:num)) [25]
                        proof
                          assume (real_le:real->real->bool)
                                 ((real_abs:real->real)
                                 ((x':num->real) (i:num)))
                                 ((euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x':num->real)
                                 (\(i:num). (real_of_num:num->real)0)) [26];
                          (!(n:num).
                               (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                               ((euclid'euclid:num->(num->real)->bool)
                                (n:num),
                                (euclid'd_euclid:(num->real)->(num->real)->real)))
                          ==> (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((x':num->real) (i:num)))
                              ((real_of_num:num->real)(N:num)) [27]
                          proof
                            assume !(n:num).
                                       (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                                       ((euclid'euclid:num->(num->real)->bool)
                                        (n:num),
                                        (euclid'd_euclid:(num->real)->(num->real)->real)) [28];
                            (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                            ((euclid'euclid:num->(num->real)->bool)
                             (n:num),
                             (euclid'd_euclid:(num->real)->(num->real)->real))
                            ==> (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((x':num->real) (i:num)))
                                ((real_of_num:num->real)(N:num)) [29]
                            proof
                              assume (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                                     ((euclid'euclid:num->(num->real)->bool)
                                      (n:num),
                                      (euclid'd_euclid:(num->real)->(num->real)->real)) [30];
                              (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                              ((euclid'euclid:num->(num->real)->bool)
                               (n:num),
                               (euclid'd_euclid:(num->real)->(num->real)->real)) /\
                              (euclid'euclid:num->(num->real)->bool)
                              (n:num)
                              (x':num->real) /\
                              (euclid'euclid:num->(num->real)->bool)
                              (n:num)
                              (x:num->real) /\
                              (euclid'euclid:num->(num->real)->bool)
                              (n:num)
                              (\(i:num). (real_of_num:num->real)0) [31]
                                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] (ASM_REWRITE_TAC []),8,12,11,10,24,26,30;
                              ?(X:(num->real)->bool).
                                  (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                                  ((X:(num->real)->bool),
                                   (euclid'd_euclid:(num->real)->(num->real)->real)) /\
                                  (X:(num->real)->bool) (x':num->real) /\
                                  (X:(num->real)->bool) (x:num->real) /\
                                  (X:(num->real)->bool)
                                  (\(i:num). (real_of_num:num->real)0) [32]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (TYPE_THEN (parse_term "euclid n") EXISTS_TAC),8,12,11,10,24,26,30,31;
                              (real_le:real->real->bool)
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x':num->real)
                              (\(i:num). (real_of_num:num->real)0))
                              ((real_add:real->real->real)
                               ((euclid'd_euclid:(num->real)->(num->real)->real)
                                (x':num->real)
                               (x:num->real))
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x:num->real)
                              (\(i:num). (real_of_num:num->real)0))) [33]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (IMATCH_MP_TAC metric_space_triangle),8,12,11,10,24,26,30,32;
                              (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                              ((euclid'euclid:num->(num->real)->bool)
                               (n:num),
                               (euclid'd_euclid:(num->real)->(num->real)->real)) /\
                              (euclid'euclid:num->(num->real)->bool)
                              (n:num)
                              (x':num->real) /\
                              (euclid'euclid:num->(num->real)->bool)
                              (n:num)
                              (x:num->real) [34]
                                by MIZ3_HOL_CONTEXT ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] (ASM_REWRITE_TAC []),8,12,11,10,24,26,30;
                              ?(X:(num->real)->bool).
                                  (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
                                  ((X:(num->real)->bool),
                                   (euclid'd_euclid:(num->real)->(num->real)->real)) /\
                                  (X:(num->real)->bool) (x':num->real) /\
                                  (X:(num->real)->bool) (x:num->real) [35]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (TYPE_THEN (parse_term "euclid n") EXISTS_TAC),8,12,11,10,24,26,30,34;
                              (euclid'd_euclid:(num->real)->(num->real)->real)
                              (x':num->real)
                              (x:num->real) =
                              (euclid'd_euclid:(num->real)->(num->real)->real)
                              (x:num->real)
                              (x':num->real) [36]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (IMATCH_MP_TAC metric_space_symm),8,12,11,10,24,26,30,35;
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((x':num->real) (i:num)))
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x':num->real)
                              (\(i:num). (real_of_num:num->real)0))
                              ==> (real_lt:real->real->bool)
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x:num->real)
                                  (x':num->real))
                                  (r:real)
                              ==> (real_le:real->real->bool)
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x:num->real)
                                   (\(i:num). (real_of_num:num->real)0))
                                  (r:real))
                                  ((real_of_num:num->real)(N:num))
                              ==> (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x':num->real)
                                  (x:num->real) =
                                  (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x:num->real)
                                  (x':num->real)
                              ==> (real_le:real->real->bool)
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x':num->real)
                                  (\(i:num). (real_of_num:num->real)0))
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x':num->real)
                                   (x:num->real))
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x:num->real)
                                  (\(i:num). (real_of_num:num->real)0)))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)) [37]
                                by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-5"; "Z-6"] (REAL_ARITH_TAC),11,10,24,30;
                              (real_lt:real->real->bool)
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x:num->real)
                              (x':num->real))
                              (r:real)
                              ==> (real_le:real->real->bool)
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x:num->real)
                                   (\(i:num). (real_of_num:num->real)0))
                                  (r:real))
                                  ((real_of_num:num->real)(N:num))
                              ==> (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x':num->real)
                                  (x:num->real) =
                                  (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x:num->real)
                                  (x':num->real)
                              ==> (real_le:real->real->bool)
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x':num->real)
                                  (\(i:num). (real_of_num:num->real)0))
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x':num->real)
                                   (x:num->real))
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x:num->real)
                                  (\(i:num). (real_of_num:num->real)0)))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)) [38]
                                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (UND 4),11,10,24,26,30,37;
                              (real_le:real->real->bool)
                              ((real_add:real->real->real)
                               ((euclid'd_euclid:(num->real)->(num->real)->real)
                                (x:num->real)
                               (\(i:num). (real_of_num:num->real)0))
                              (r:real))
                              ((real_of_num:num->real)(N:num))
                              ==> (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x':num->real)
                                  (x:num->real) =
                                  (euclid'd_euclid:(num->real)->(num->real)->real)
                                  (x:num->real)
                                  (x':num->real)
                              ==> (real_le:real->real->bool)
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x':num->real)
                                  (\(i:num). (real_of_num:num->real)0))
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x':num->real)
                                   (x:num->real))
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x:num->real)
                                  (\(i:num). (real_of_num:num->real)0)))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)) [39]
                                by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (UND 3),12,11,10,24,26,30,38;
                              (euclid'd_euclid:(num->real)->(num->real)->real)
                              (x':num->real)
                              (x:num->real) =
                              (euclid'd_euclid:(num->real)->(num->real)->real)
                              (x:num->real)
                              (x':num->real)
                              ==> (real_le:real->real->bool)
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x':num->real)
                                  (\(i:num). (real_of_num:num->real)0))
                                  ((real_add:real->real->real)
                                   ((euclid'd_euclid:(num->real)->(num->real)->real)
                                    (x':num->real)
                                   (x:num->real))
                                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                                   (x:num->real)
                                  (\(i:num). (real_of_num:num->real)0)))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)) [40]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (UND 0),8,12,11,10,24,26,30,39;
                              (real_le:real->real->bool)
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x':num->real)
                              (\(i:num). (real_of_num:num->real)0))
                              ((real_add:real->real->real)
                               ((euclid'd_euclid:(num->real)->(num->real)->real)
                                (x':num->real)
                               (x:num->real))
                              ((euclid'd_euclid:(num->real)->(num->real)->real)
                               (x:num->real)
                              (\(i:num). (real_of_num:num->real)0)))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((x':num->real) (i:num)))
                                  ((real_of_num:num->real)(N:num)) [41]
                                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 2 (TYPE_THEN (parse_term "d_euclid x' x = d_euclid x x'") SUBGOAL_TAC),8,12,11,10,24,26,30,36,40;
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((x':num->real) (i:num)))
                              ((real_of_num:num->real)(N:num)) [42] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 2 (TYPE_THEN
  (parse_term
     "d_euclid x' (\\i. &.0) <=. d_euclid x' x + d_euclid x (\\i. &0)")
  SUBGOAL_TAC),8,12,11,10,24,26,30,33,41;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,24,26,30,42;
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((x':num->real) (i:num)))
                            ((real_of_num:num->real)(N:num)) [43]
                              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; "Z-6"] 1 (TYPE_THEN (parse_term "n") ((o) (USE 6) SPEC)),8,12,11,10,24,26,28,29;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,24,26,28,43;
                          (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((x':num->real) (i:num)))
                          ((real_of_num:num->real)(N:num)) [44]
                            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; "Z-4"] 1 (ASSUME_TAC metric_euclid),8,12,11,10,24,26,27;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,24,26,44;
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((x':num->real) (i:num)))
                        ((real_of_num:num->real)(N:num)) [45]
                          by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"; "Z-5"] 1 (REWR 4),8,12,11,10,21,24,25;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,21,24,45;
                      (real_le:real->real->bool)
                      ((real_abs:real->real) ((x':num->real) (i:num)))
                      ((real_of_num:num->real)(N:num)) [46]
                        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"] 2 (TYPE_THEN (parse_term "euclid n (\\i. &.0)") SUBGOAL_TAC),8,12,11,10,21,22,23;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,21,46;
                    (real_le:real->real->bool)
                    ((real_abs:real->real) ((x':num->real) (i:num)))
                    ((real_of_num:num->real)(N:num)) [47]
                      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"] 1 (USE 4 (CONV_RULE REDUCE_CONV)),8,12,11,10,19,20;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,19,47;
                  (real_le:real->real->bool)
                  ((real_abs:real->real) ((x':num->real) (i:num)))
                  ((real_of_num:num->real)(N:num)) [48]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"] 1 (USE 4 BETA_RULE)),8,12,11,10,17,18;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC)),8,12,11,10,17,48;
                (real_le:real->real->bool)
                ((real_abs:real->real) ((x':num->real) (i:num)))
                ((real_of_num:num->real)(N:num)) [49] by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; "Z-4"] 1 (TYPEL_THEN
  [parse_term "n";
  parse_term "x'";
  parse_term "(\\(i :num). &.0)";
  parse_term "i"] ((o) (USE 4) SPECL)),8,12,11,10,15,16;
              qed
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"; ""] 1 (!EVERY_STEP_TAC),8,12,11,10,15,49;
              (real_le:real->real->bool)
              ((real_abs:real->real) ((x':num->real) (i:num)))
              ((real_of_num:num->real)(N:num)) [50]
                by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (ASSUME_TAC proj_contraction),8,12,11,10,14;
            qed
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (!EVERY_STEP_TAC),8,12,11,10,50;
            (euclid'euclid:num->(num->real)->bool) (n:num)
            (x':num->real) /\
            (!(i:num).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) ((x':num->real) (i:num)))
                 ((real_of_num:num->real)(N:num))) [51]
              by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (ASM_REWRITE_TAC []),8,12,11,10,13;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; "Z-3"; "Z-2"; "Z-1"] 1 (!EVERY_STEP_TAC),8,12,11,10,51;
          !(x':num->real).
              (euclid'euclid:num->(num->real)->bool) (n:num)
              (x:num->real) /\
              (euclid'euclid:num->(num->real)->bool) (n:num)
              (x':num->real) /\
              (real_lt:real->real->bool)
              ((euclid'd_euclid:(num->real)->(num->real)->real)
               (x:num->real)
              (x':num->real))
              (r:real)
              ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x':num->real) /\
                  (!(i:num).
                       (real_le:real->real->bool)
                       ((real_abs:real->real) ((x':num->real) (i:num)))
                       ((real_of_num:num->real)(N:num))) [52]
            by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_ALL_TAC),8,9;
          ?(N:num).
              !(x':num->real).
                  (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x:num->real) /\
                  (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x':num->real) /\
                  (real_lt:real->real->bool)
                  ((euclid'd_euclid:(num->real)->(num->real)->real)
                   (x:num->real)
                  (x':num->real))
                  (r:real)
                  ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                      (x':num->real) /\
                      (!(i:num).
                           (real_le:real->real->bool)
                           ((real_abs:real->real)
                           ((x':num->real) (i:num)))
                           ((real_of_num:num->real)(N:num))) [53]
            by MIZ3_HOL_BRANCHES ["Z-0"] 1 (TYPE_THEN (parse_term "N") EXISTS_TAC),8,52;
        qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),8,53;
        ?(N:num).
            !(x':num->real).
                (euclid'euclid:num->(num->real)->bool) (n:num)
                (x:num->real) /\
                (euclid'euclid:num->(num->real)->bool) (n:num)
                (x':num->real) /\
                (real_lt:real->real->bool)
                ((euclid'd_euclid:(num->real)->(num->real)->real)
                 (x:num->real)
                (x':num->real))
                (r:real)
                ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                    (x':num->real) /\
                    (!(i:num).
                         (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((x':num->real) (i:num)))
                         ((real_of_num:num->real)(N:num))) [54]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (X_CHO 0 (parse_term "N:num")),6,7;
      qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),6,54;
      ?(N:num).
          !(x':num->real).
              (euclid'euclid:num->(num->real)->bool) (n:num)
              (x:num->real) /\
              (euclid'euclid:num->(num->real)->bool) (n:num)
              (x':num->real) /\
              (real_lt:real->real->bool)
              ((euclid'd_euclid:(num->real)->(num->real)->real)
               (x:num->real)
              (x':num->real))
              (r:real)
              ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                  (x':num->real) /\
                  (!(i:num).
                       (real_le:real->real->bool)
                       ((real_abs:real->real) ((x':num->real) (i:num)))
                       ((real_of_num:num->real)(N:num))) [55]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (TYPE_THEN (parse_term " (d_euclid x (\\i. &.0) +. r)") ((o) (USE 0) SPEC)),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),4,55;
    ?(N:num).
        !(x':num->real).
            (euclid'euclid:num->(num->real)->bool) (n:num)
            (x:num->real) /\
            (euclid'euclid:num->(num->real)->bool) (n:num)
            (x':num->real) /\
            (real_lt:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             (x:num->real)
            (x':num->real))
            (r:real)
            ==> (euclid'euclid:num->(num->real)->bool) (n:num)
                (x':num->real) /\
                (!(i:num).
                     (real_le:real->real->bool)
                     ((real_abs:real->real) ((x':num->real) (i:num)))
                     ((real_of_num:num->real)(N:num))) [56]
      by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC REAL_ARCH_SIMPLE),3;
    ?(N:num).
        (euclid'open_ball:((num->real)->bool)#((num->real)->(num->real)->real)->(num->real)->real->(num->real)->bool)
        ((euclid'euclid:num->(num->real)->bool) (n:num),
         (euclid'd_euclid:(num->real)->(num->real)->real))
        (x:num->real)
        (r:real) SUBSET
        {(x:num->real) | (euclid'euclid:num->(num->real)->bool) (n:num)
                         (x:num->real) /\
                         (!(i:num).
                              (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((x:num->real) (i:num)))
                              ((real_of_num:num->real)(N:num)))} [57]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN; IN_ELIM_THM'; open_ball]),56;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),57;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let totally_bounded_euclid = prove_by_refinement(
  `!X n. (metric_bounded (X,d_euclid) /\
    (X SUBSET (euclid n))) ==>
   (totally_bounded (X,d_euclid))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[metric_bounded];
  DISCH_ALL_TAC;
  IMATCH_MP_TAC  totally_bounded_subset;
  CHO 0;
  CHO 0;
  ASSUME_TAC euclid_ball_cube;
  TYPEL_THEN [`n`;`x`;`r`] (USE 2 o SPECL);
  CHO 2;
  ASSUME_TAC open_ball_subspace;
  TYPEL_THEN [`euclid n`;`X`;`d_euclid`;`x`;`r`] (USE 3 o ISPECL);
  REWR 3;
  JOIN 0 3;
  USE 0 (MATCH_MP SUBSET_TRANS);
  JOIN 0 2;
  USE 0 (MATCH_MP SUBSET_TRANS);
  TYPE_THEN `{x | euclid n x /\ (!i. abs (x i) <= &N)}` EXISTS_TAC;
  ASM_REWRITE_TAC[totally_bounded_cube ];
  IMATCH_MP_TAC  metric_subspace;
  TYPE_THEN `euclid n` EXISTS_TAC;
  REWRITE_TAC[metric_euclid];
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM' ];
  MESON_TAC[];
  ]);;
  (* }}} *)

(* topology  is not needed as an assumption here!  *)
let induced_compact = prove_by_refinement(
  `!U (K:A->bool). (K SUBSET (UNIONS U)) ==>
     (compact U K <=> (compact (induced_top U K) K))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[compact];
  EQ_TAC;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[induced_top_support;SUBSET_INTER;SUBSET_REFL  ];
  DISCH_ALL_TAC;
  USE 3 (REWRITE_RULE[induced_top;SUBSET;IN_IMAGE  ]);
  LEFT 3 "x'";
  LEFT 3 "x'";
  X_CHO 3 `u:(A->bool)->(A->bool)`;
  TYPE_THEN `IMAGE u V` (USE 1 o SPEC);
  TYPE_THEN `K SUBSET UNIONS (IMAGE u V) /\ IMAGE u V SUBSET U` SUBGOAL_TAC;
  REWRITE_TAC[IMAGE;SUBSET;IN_UNIONS;IN_ELIM_THM'  ];
  CONJ_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  USE 2 (REWRITE_RULE[SUBSET;IN_UNIONS ]);
  USE 2 (REWRITE_RULE[IN ]);
  TYPE_THEN `x` (USE 2 o SPEC);
  REWR 2;
  X_CHO 2 `v:A->bool`;
  NAME_CONFLICT_TAC;
  CONV_TAC (quant_left_CONV "x");
  CONV_TAC (quant_left_CONV "x");
  TYPE_THEN `v` EXISTS_TAC;
  TYPE_THEN `u v` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `v` (USE 3 o SPEC);
  USE 3 (REWRITE_RULE[IN]);
  REWR 3;
  ASSUME_TAC INTER_SUBSET;
  USE 5 (CONJUNCT1);
  TYPEL_THEN [`u v`;`K`] (USE 5 o ISPECL);
  ASM_MESON_TAC[SUBSET;IN];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN ];
  ASM_MESON_TAC[IN];
  DISCH_TAC;
  REWR 1;
  CHO 1;
  AND 1;
  AND 1;
  JOIN 6 5;
(*** Modified by JRH for changed theorem name
  USE 5 (MATCH_MP FINITE_SUBSET_IMAGE);
 ***)
  USE 5 (MATCH_MP FINITE_SUBSET_IMAGE_IMP);
  X_CHO 5 `W':(A->bool)->bool`;
  TYPE_THEN `W'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `K SUBSET UNIONS (IMAGE u W')` SUBGOAL_TAC;
  ASM_MESON_TAC[UNIONS_UNIONS ;SUBSET_TRANS];
  REWRITE_TAC[SUBSET;IN_UNIONS;IN_IMAGE; ];
  NAME_CONFLICT_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `x` (USE 6 o SPEC);
  REWR 6;
  CHO 6;
  AND 6;
  CHO 8;
  AND 5;
  AND 5;
  USE 10 (REWRITE_RULE[SUBSET;IN ]);
  TYPE_THEN `x'` (USE 10 o SPEC);
  REWR 10;
  USE 3 (REWRITE_RULE[IN]);
  TYPE_THEN `x'` (USE 3 o SPEC);
  REWR 3;
  TYPE_THEN `x'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ASM ONCE_REWRITE_TAC[];
  REWRITE_TAC[INTER;IN;IN_ELIM_THM' ];
  ASM_MESON_TAC[];
  ALL_TAC ; (* dd1*)
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN  `VK = IMAGE (\b. (b INTER K)) V` ABBREV_TAC ;
  TYPE_THEN `VK` (USE 2 o SPEC);
  TYPE_THEN `K SUBSET UNIONS VK /\ VK SUBSET induced_top U K` SUBGOAL_TAC;
  CONJ_TAC;
  EXPAND_TAC "VK";
  REWRITE_TAC[INTER_THM;GSYM UNIONS_INTER ];
  ASM_REWRITE_TAC[SUBSET_INTER;SUBSET_REFL  ]; (* end of branch *)
  REWRITE_TAC[induced_top];
  EXPAND_TAC "VK";
  REWRITE_TAC[INTER_THM ];
  IMATCH_MP_TAC  IMAGE_SUBSET;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  REWR 2;
  X_CHO 2 `WK:(A->bool)->bool`;
  TYPEL_THEN [`V`;`(INTER) K`;`WK`] (fun t-> MP_TAC (ISPECL t finite_subset ));
  ASM_REWRITE_TAC[];
  AND 2;
  UND 8;
  EXPAND_TAC "VK";
  REWRITE_TAC[INTER_THM];
  DISCH_ALL_TAC;
  REWR 8;
  CHO 8;
  TYPE_THEN `C` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  REWR 2;
  AND 2;
  USE 2 (REWRITE_RULE[GSYM UNIONS_INTER]);
  UND 2;
  TYPE_THEN `R = UNIONS C` ABBREV_TAC;
  SET_TAC[];
  ]);;

  (* }}} *)

let compact_euclid = prove_by_refinement(
  `!X n. (X SUBSET euclid n) ==>
        (compact (top_of_metric(euclid n,d_euclid)) X <=>
        (closed_ (top_of_metric(euclid n,d_euclid)) X /\
        (metric_bounded(X,d_euclid))))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:6997:4:compact_euclid:0", {miz|forall X n.
    X SUBSET euclid n
    ==> (compact (top_of_metric (euclid n,d_euclid)) X <=>
         closed_ (top_of_metric (euclid n,d_euclid)) X /\
         metric_bounded (X,d_euclid))
proof
  let X be (num->real)->bool;
  let n be num;
  assume X SUBSET euclid n [hyp];
  top_of_metric (X,d_euclid) =
  induced_top (top_of_metric (euclid n,d_euclid)) X [first]
  proof
    X SUBSET euclid n /\ metric_space (euclid n,d_euclid) [sufficient] by ASM_REWRITE_TAC [metric_euclid], hyp;
  qed by IMATCH_MP_TAC (GSYM top_of_metric_induced), hyp, sufficient;
  top_of_metric (X,d_euclid) =
  induced_top (top_of_metric (euclid n,d_euclid)) X
  ==> (compact (top_of_metric (euclid n,d_euclid)) X <=>
       closed_ (top_of_metric (euclid n,d_euclid)) X /\
       metric_bounded (X,d_euclid)) [second]
  proof
    assume top_of_metric (X,d_euclid) =
    induced_top (top_of_metric (euclid n,d_euclid)) X [hyp2];
    metric_space (X,d_euclid) [first2] by ASM_MESON_TAC [metric_euclid; metric_subspace], hyp, hyp2;
    metric_space (X,d_euclid)
    ==> (compact (top_of_metric (euclid n,d_euclid)) X <=>
         closed_ (top_of_metric (euclid n,d_euclid)) X /\
         metric_bounded (X,d_euclid)) [second2]
    proof
      assume metric_space (X,d_euclid) [hyp3];
      compact (top_of_metric (euclid n,d_euclid)) X
      ==> closed_ (top_of_metric (euclid n,d_euclid)) X /\
          metric_bounded (X,d_euclid) [forward]
      proof
        assume compact (top_of_metric (euclid n,d_euclid)) X [hyp4];
        thus closed_ (top_of_metric (euclid n,d_euclid)) X
        proof
          topology_ (top_of_metric (euclid n,d_euclid)) /\
          hausdorff (top_of_metric (euclid n,d_euclid)) /\
          compact (top_of_metric (euclid n,d_euclid)) X [sufficient7] by SIMP_TAC [metric_euclid; metric_hausdorff; top_of_metric_top], hyp, hyp2, hyp3, hyp4, hyp4;
        qed by IMATCH_MP_TAC compact_closed, hyp, hyp2, hyp3, hyp4, sufficient7;
        thus metric_bounded (X,d_euclid)
        proof
          compact (induced_top (top_of_metric (euclid n,d_euclid)) X) X [sufficient6] by ASM_MESON_TAC [induced_compact; top_of_metric_unions; metric_euclid], hyp, hyp2, hyp3, hyp4;
          metric_space (X,d_euclid) /\ compact (top_of_metric (X,d_euclid)) X [sufficient5] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient6;
          totally_bounded (X,d_euclid) [sufficient4] by IMATCH_MP_TAC compact_totally_bounded, hyp, hyp2, hyp3, hyp4, sufficient5;
          metric_space (X,d_euclid) /\ totally_bounded (X,d_euclid) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient4;
          exists x r. X SUBSET open_ball (X,d_euclid) x r [sufficient2] by IMATCH_MP_TAC totally_bounded_bounded, hyp, hyp2, hyp3, hyp4, sufficient3;
        qed by REWRITE_TAC [metric_bounded], sufficient2;
      end;
      closed_ (top_of_metric (euclid n,d_euclid)) X /\
      metric_bounded (X,d_euclid)
      ==> compact (top_of_metric (euclid n,d_euclid)) X [backward]
      proof
        assume closed_ (top_of_metric (euclid n,d_euclid)) X /\
        metric_bounded (X,d_euclid) [hyp5];
        X SUBSET UNIONS (top_of_metric (euclid n,d_euclid)) [first3] by ASM_MESON_TAC [top_of_metric_unions; metric_euclid], hyp, hyp2, hyp3, hyp5;
        X SUBSET UNIONS (top_of_metric (euclid n,d_euclid))
        ==> compact (top_of_metric (euclid n,d_euclid)) X [second3]
        proof
          X SUBSET UNIONS (top_of_metric (euclid n,d_euclid))
          ==> compact (induced_top (top_of_metric (euclid n,d_euclid)) X) X [sufficient8]
          proof
            forall n. metric_space (euclid n,d_euclid) [fact] by MATCH_ACCEPT_TAC, metric_euclid;
            assume X SUBSET UNIONS (top_of_metric (euclid n,d_euclid)) [hyp6];
            induced_top (top_of_metric (euclid n,d_euclid)) X =
            top_of_metric (X,d_euclid) [first4]
            proof
              X SUBSET euclid n /\ metric_space (euclid n,d_euclid) [sufficient9] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp5, fact, hyp6;
            qed by IMATCH_MP_TAC top_of_metric_induced, hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient9;
            induced_top (top_of_metric (euclid n,d_euclid)) X =
            top_of_metric (X,d_euclid)
            ==> compact (induced_top (top_of_metric (euclid n,d_euclid)) X) X [second4]
            proof
              totally_bounded (X,d_euclid) /\ complete (X,d_euclid) [sufficient12]
              proof
                thus totally_bounded (X,d_euclid) by ASM_MESON_TAC [totally_bounded_euclid], hyp, hyp2, hyp3, hyp5, fact, hyp6;
                thus complete (X,d_euclid)
                proof
                  closed_ (top_of_metric (euclid n,d_euclid)) X /\ X SUBSET euclid n [sufficient14] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp5, fact, hyp6;
                  exists n.
                      closed_ (top_of_metric (euclid n,d_euclid)) X /\ X SUBSET euclid n [sufficient13] by TYPE_THEN `n` EXISTS_TAC, hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient14;
                qed by IMATCH_MP_TAC complete_closed, hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient13;
              end;
              metric_space (X,d_euclid) /\
              totally_bounded (X,d_euclid) /\
              complete (X,d_euclid) [sufficient11] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient12;
              compact (top_of_metric (X,d_euclid)) X [sufficient10] by IMATCH_MP_TAC complete_compact, hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient11;
            qed by DISCH_THEN REWRT_TAC, hyp, hyp2, hyp3, hyp5, fact, hyp6, sufficient10;
          qed by TYPE_THEN
            `induced_top (top_of_metric(euclid n,d_euclid)) X = top_of_metric(X,d_euclid)`
            SUBGOAL_TAC, hyp, hyp2, hyp3, hyp5, fact, hyp6, first4, second4;
        qed by ASM_SIMP_TAC [induced_compact], hyp, hyp2, hyp3, hyp5, sufficient8;
      qed by TYPE_THEN
        `X SUBSET (UNIONS (top_of_metric (euclid n,d_euclid)))`
        SUBGOAL_TAC, hyp, hyp2, hyp3, hyp5, first3, second3;
    qed by EQ_TAC, forward, backward;
  qed by TYPE_THEN `metric_space (X,d_euclid)` SUBGOAL_TAC, hyp, hyp2, first2, second2;
qed by TYPE_THEN
  `top_of_metric (X,d_euclid) = induced_top (top_of_metric(euclid n,d_euclid)) X`
  SUBGOAL_TAC, hyp, first, second;
|miz}))]);;
  (* }}} *)


let neg_continuous = prove_by_refinement(
  `!n. metric_continuous (euclid_neg) (euclid n,d_euclid) (euclid n,d_euclid)`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  RIGHT_TAC "delta";
  DISCH_TAC;
  TYPE_THEN `epsilon` EXISTS_TAC;
  ASM_REWRITE_TAC[IN ];
  DISCH_ALL_TAC;
  REWRITE_TAC[d_euclid];
  REWRITE_TAC[euclid_neg_sum];
  REWRITE_TAC[norm_neg];
  REWRITE_TAC[GSYM d_euclid];
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)

let continuous_comp = prove_by_refinement(
  `!(f:A->B) (g:B->C) U V W.
      continuous f U V /\ continuous g V W /\
      (IMAGE f (UNIONS U) SUBSET (UNIONS V)) ==>
     continuous (g o f) U W`,
  (* {{{ proof *)

  [
  REWRITE_TAC[continuous;IN;preimage];
  DISCH_ALL_TAC;
  X_GEN_TAC `w :C->bool`;
  DISCH_TAC;
  TYPE_THEN `w ` (USE  1 o SPEC);
  REWR 1;
  TYPE_THEN `{x | UNIONS V x /\ w (g x)}` (USE 0 o SPEC);
  REWR 0;
  USE 0 (REWRITE_RULE[IN_ELIM_THM' ]);
  REWRITE_TAC[o_DEF ];
  TYPE_THEN `U {x | UNIONS U x /\ UNIONS V (f x) /\ w (g (f x))} = U {x | UNIONS U x /\ w (g (f x))}` SUBGOAL_TAC;
  AP_TERM_TAC;
  IMATCH_MP_TAC  EQ_EXT;
  DISCH_ALL_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  IMATCH_MP_TAC  (TAUT `(a ==> b) ==> ((a /\ b /\ c) <=> (a /\ c ))`);
  TYPE_THEN  `UU = UNIONS U ` ABBREV_TAC;
  TYPE_THEN `VV = UNIONS V` ABBREV_TAC ;
  USE 2 (REWRITE_RULE[SUBSET;IN_IMAGE ]);
  ASM_MESON_TAC[IN];
  DISCH_THEN (fun  t-> (USE 0 ( REWRITE_RULE[t])));
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)


let compact_max = prove_by_refinement(
  `!(f:A->(num->real)) U K.
       (continuous f U (top_of_metric(euclid 1,d_euclid))) /\
       (IMAGE f K SUBSET (euclid 1)) /\
        (compact U K) /\ ~(K=EMPTY)==>
     (?x. K x /\ (!y. (K y) ==> (f y 0 <= f x 0)))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  COPY 2;
  COPY 1;
  TYPE_THEN `euclid 1 = UNIONS (top_of_metric (euclid 1,d_euclid))` SUBGOAL_TAC;
  MESON_TAC[top_of_metric_unions;metric_euclid];
  DISCH_THEN (fun t-> USE 5 (ONCE_REWRITE_RULE[t]));
  JOIN 4 5;
  COPY 0;
  JOIN 0 4;
  WITH  0 (MATCH_MP image_compact);
  UND 4;
  ASM_SIMP_TAC[compact_euclid];
  DISCH_ALL_TAC;
  TYPE_THEN `P = (IMAGE (coord 0) (IMAGE f K))` ABBREV_TAC ;
  TYPE_THEN `(?s. !y. (?x. P x /\ y <. x) <=> y <. s)` SUBGOAL_TAC;
  IMATCH_MP_TAC  REAL_SUP_EXISTS;
  CONJ_TAC;
  USE 3 (REWRITE_RULE[EMPTY_EXISTS;IN ]);
  CHO 3;
  TYPE_THEN `f u 0` EXISTS_TAC;
  EXPAND_TAC "P";
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM';coord ];
  NAME_CONFLICT_TAC;
  LEFT_TAC "x'";
  LEFT_TAC "x'";
  TYPE_THEN `u` EXISTS_TAC;
  ASM_MESON_TAC[];
  USE 6 (REWRITE_RULE[metric_bounded;open_ball;SUBSET;IN_IMAGE  ]);
  X_CHO 6 `x0:num->real`;
  X_CHO 6 `r:real`;
  USE 6 (REWRITE_RULE[IN;IN_ELIM_THM' ]);
  EXPAND_TAC "P";
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM';coord];
  NAME_CONFLICT_TAC;
  TYPE_THEN `x0 0 +. r` EXISTS_TAC;
  DISCH_ALL_TAC;
  X_CHO 8 `fx:num->real`;
  AND 8;
  ASM_REWRITE_TAC[];
  KILL 8;
  X_CHO 9 `x:A`;
  LEFT 6 "x";
  LEFT 6 "x";
  TYPE_THEN `x` (USE 6 o SPEC);
  TYPE_THEN `fx` (USE 6 o SPEC);
  REWR 6;
  TYPE_THEN `(d_euclid x0 (f x) = abs (x0 0 - (f x 0)))` SUBGOAL_TAC;
  IMATCH_MP_TAC  euclid1_abs;
  USE 1 (REWRITE_RULE[SUBSET;IN ]);
  ASM_MESON_TAC[];
  AND 6;
  AND 6;
  DISCH_TAC;
  REWR 6;
  UND 6;
  REAL_ARITH_TAC;
  DISCH_TAC;
  ALL_TAC ; (* cc1 *)
  TYPE_THEN `(!u. (P u) ==> (u <=. sup P)) /\ (P (sup P))` SUBGOAL_TAC;
  REWRITE_TAC[sup];
  SELECT_TAC;
  CHO 8;
  ASM_REWRITE_TAC[];
  DISCH_TAC;
  TYPE_THEN `s = t` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC;
  USE 10 (MATCH_MP  (REAL_ARITH `~(s=t) ==> (s<. t) \/ (t <. s)`));
  TYPE_THEN `s ` (WITH 9 o SPEC);
  TYPE_THEN `t` (WITH 9 o SPEC);
  ASM_MESON_TAC[REAL_ARITH `~(x <. x)`];
  DISCH_TAC;
  REWR 8;
  SUBCONJ_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `t` (USE 8 o SPEC);
  UND 8;
  REWRITE_TAC[REAL_ARITH `~(x <. x)`];
  LEFT_TAC "x";
  LEFT_TAC "x";
  TYPE_THEN `u` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  PROOF_BY_CONTR_TAC;
  TYPE_THEN `~ (IMAGE f K) (t *# (dirac_delta 0))` SUBGOAL_TAC;
  PROOF_BY_CONTR_TAC;
  REWR 13;
  UND 12;
  EXPAND_TAC "P";
  ONCE_REWRITE_TAC[IMAGE];
  ONCE_REWRITE_TAC[IMAGE];
  ONCE_REWRITE_TAC[IMAGE];
  REWRITE_TAC[IN_ELIM_THM';IN];
  TYPE_THEN `t *# (dirac_delta 0)` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ALL_TAC ; (* cc2 *)
  REWRITE_TAC[coord_dirac];
  DISCH_TAC;
  USE 4 (MATCH_MP closed_open);
  ASSUME_TAC (SPEC `1` metric_euclid);
  WITH 14 (MATCH_MP top_of_metric_unions);
  WITH 15 (GSYM);
  REWR 4;
  TYPE_THEN `z = t *# dirac_delta 0`  ABBREV_TAC ;
  TYPE_THEN `(euclid 1 DIFF (IMAGE f K)) z` SUBGOAL_TAC ;
  REWRITE_TAC[REWRITE_RULE[IN] IN_DIFF];
  ASM_REWRITE_TAC[];
  EXPAND_TAC "z";
  REWRITE_TAC[euclid;euclid_scale;dirac_delta];
  DISCH_ALL_TAC;
  ASSUME_TAC (ARITH_RULE `1 <=| m ==> (~(0=m))`);
  REWR 19;
  ASM_REWRITE_TAC[];
  REDUCE_TAC;
  REWRITE_TAC[];
  UND 16;
  DISCH_THEN (fun t-> ONCE_REWRITE_TAC [GSYM t]);
  UND 4;
  REWRITE_TAC[open_DEF];
    ASM_SIMP_TAC[top_of_metric_nbd];
  DISCH_ALL_TAC;
  IN_OUT_TAC ;
  TYPE_THEN `z` (USE  0 o SPEC);
  KILL 12;
  KILL 13;
  KILL 9;
  UND 14;
  UND 3;
  REWRITE_TAC[];
  DISCH_THEN (fun t-> ONCE_REWRITE_TAC[GSYM t]);
  DISCH_ALL_TAC;
  REWR 0;
  CHO 0;
  AND 0;
  USE 0 (REWRITE_RULE[SUBSET;IN; open_ball;IN_ELIM_THM' ]);
  COPY 0;
  TYPE_THEN `(t- (r/(&.2)))*# (dirac_delta 0)` (USE 0 o SPEC);
  TYPE_THEN `euclid 1 z /\ euclid 1 ((t - r / &2) *# dirac_delta 0) /\ d_euclid z ((t - r / &2) *# dirac_delta 0) < r` SUBGOAL_TAC;
  EXPAND_TAC "z";
  SUBCONJ_TAC;
  REWRITE_TAC[euclid;dirac_delta;euclid_scale];
  GEN_TAC;
  SIMP_TAC [ (ARITH_RULE `1 <=| m ==> (~(0=m))`)];
  REWRITE_TAC[REAL_ARITH `t*(&.0) = (&.0)`];
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  REWRITE_TAC[euclid;dirac_delta;euclid_scale];
  GEN_TAC;
  SIMP_TAC [ (ARITH_RULE `1 <=| m ==> (~(0=m))`)];
  REWRITE_TAC[REAL_ARITH `t*(&.0) = (&.0)`];
  ALL_TAC ; (* cc3 *)
  UND 13 ;
  SIMP_TAC[euclid1_abs];
  DISCH_ALL_TAC;
  REWRITE_TAC[euclid_minus ; euclid_scale;dirac_delta ];
  REDUCE_TAC ;
  REWRITE_TAC[REAL_ARITH `t - (t - (r/(&.2))) = r/(&.2)`];
  WITH  9 (ONCE_REWRITE_RULE[GSYM REAL_LT_HALF1]);
  WITH 19 (MATCH_MP (REAL_ARITH `&.0 < x ==> (&.0 <= x)`));
  WITH 20 (REWRITE_RULE[GSYM REAL_ABS_REFL]);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_LT_HALF2];
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> (USE 0 (REWRITE_RULE[t])));
  ALL_TAC ; (* cc4 *)
  TYPE_THEN `t - (r/(&.2)) ` (USE 10 o SPEC);
  TYPE_THEN `t - r / &2 < t` SUBGOAL_TAC;
  IMATCH_MP_TAC  (REAL_ARITH `&.0 < x ==> (t - x < t)`);
  WITH  9 (ONCE_REWRITE_RULE[GSYM REAL_LT_HALF1]);
  ASM_REWRITE_TAC[];
  DISCH_TAC ;
  REWR 10;
  X_CHO 10 `u:real`;
  TYPE_THEN `u` (USE 7 o SPEC);
  REWR 7;
  TYPE_THEN `(euclid 1 DIFF IMAGE f K) (u *# (dirac_delta 0))` SUBGOAL_TAC ;
  UND 12;
  DISCH_THEN (IMATCH_MP_TAC  );
  EXPAND_TAC "z";
  SUBCONJ_TAC;
  REWRITE_TAC[euclid;euclid_scale;dirac_delta];
  REWRITE_TAC[ (ARITH_RULE `1 <=| m <=> (~(0=m))`)];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  REWRITE_TAC[euclid;euclid_scale;dirac_delta];
  REWRITE_TAC[ (ARITH_RULE `1 <=| m <=> (~(0=m))`)];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  ASM_SIMP_TAC[euclid1_abs];
  EXPAND_TAC "z";
  REWRITE_TAC[dirac_delta;euclid_scale;euclid_minus];
  REDUCE_TAC;
  AND 10;
  REWRITE_TAC[GSYM ABS_BETWEEN];
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 7;
  UND 9;
  REAL_ARITH_TAC;
  UND 10;
  IMATCH_MP_TAC  (REAL_ARITH `y <. x ==> ((t - y <. u) ==> (t <. u + x))`);
  REWRITE_TAC[REAL_LT_HALF2];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REWRITE_RULE[IN] IN_DIFF];
  IMATCH_MP_TAC  (TAUT `B ==> (~(A /\ ~B))`);
  AND 10;
  UND 14;
  EXPAND_TAC "P";
  TYPE_THEN  `B = IMAGE f K` ABBREV_TAC ;
  ALL_TAC ; (* cc5 *)
  REWRITE_TAC[IMAGE;coord;IN;IN_ELIM_THM' ];
  DISCH_TAC;
  CHO 19;
  AND 19;
  ASM_REWRITE_TAC[];
  USE 17 (REWRITE_RULE[SUBSET;IN]);
  TYPE_THEN `x` (USE 17 o SPEC);
  REWR 17;
  USE 17 (REWRITE_RULE[euclid1_dirac]);
  ASM_MESON_TAC[];
  ASM_MESON_TAC[];
  TYPE_THEN `t = sup P` ABBREV_TAC;
  DISCH_ALL_TAC;
  UND 11;
  EXPAND_TAC "P";
  REWRITE_TAC[];
  ONCE_REWRITE_TAC[IMAGE];
  REWRITE_TAC[IN_IMAGE;IN_ELIM_THM';IN ];
  NAME_CONFLICT_TAC;
  DISCH_ALL_TAC;
  CHO 11;
  AND 11;
  CHO 12;
  REWR 11;
  TYPE_THEN `x'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  UND 10;
  EXPAND_TAC "P";
  REWRITE_TAC[];
  ONCE_REWRITE_TAC[IMAGE];
  REWRITE_TAC[IN_IMAGE;IN_ELIM_THM' ];
  REWRITE_TAC[IN];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[coord];
  NAME_CONFLICT_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `f y 0` (USE 10 o SPEC);
  UND 10;
  DISCH_THEN IMATCH_MP_TAC  ;
  LEFT_TAC "x'";
  LEFT_TAC "x'";
  ASM_MESON_TAC[];
  (* finish *)
  ]);;

  (* }}} *)

(* ------------------------------------------------------------------ *)
(* homeomorphisms *)
(* ------------------------------------------------------------------ *)

let homeomorphism = euclid_def `homeomorphism (f:A->B) U V <=>
  (BIJ f (UNIONS U) (UNIONS V) ) /\ (continuous f U V) /\
  (!A. (U A) ==> (V (IMAGE f A)))`;;

let INV_homeomorphism  = prove_by_refinement(
  `!f U V. homeomorphism (f:A-> B) U V ==>
    (continuous (INV f (UNIONS U) (UNIONS V)) V U)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[continuous;IN;preimage];
  REWRITE_TAC[homeomorphism];
  DISCH_ALL_TAC;
  X_GEN_TAC `u:A->bool`;
  DISCH_ALL_TAC;
  TYPE_THEN `{ x | UNIONS V x /\ u (INV f (UNIONS U) (UNIONS V) x)} = IMAGE f u` SUBGOAL_TAC;
  IMATCH_MP_TAC  EQ_EXT ;
  X_GEN_TAC `t:B`;
  REWRITE_TAC[IN_ELIM_THM';IMAGE ;IN ];
  EQ_TAC ;
  DISCH_ALL_TAC;
  TYPE_THEN `(INV f (UNIONS U) (UNIONS V) t)` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[INVERSE_DEF;IN;BIJ ];
  DISCH_ALL_TAC;
  CHO 4;
  SUBCONJ_TAC;
  USE 0 (REWRITE_RULE[BIJ;INJ]);
  IN_OUT_TAC ;
  ASM_REWRITE_TAC[];
  AND 4;
  AND 5;
  TYPE_THEN `x` (USE 6 o SPEC);
  UND 6;
  DISCH_THEN (IMATCH_MP_TAC );
  REWRITE_TAC[UNIONS;IN;IN_ELIM_THM' ];
  ASM_MESON_TAC[];
  DISCH_TAC ;
  TYPE_THEN `INV f (UNIONS U) (UNIONS V) t = x` SUBGOAL_TAC;
  (* stop here this is an example that ASM_MESON_TAC should catch *)
  (* ASM_MESON_TAC[INVERSE_XY;IN ;UNIONS ]; *)
  TYPE_THEN `(UNIONS U x)` SUBGOAL_TAC;
  REWRITE_TAC[UNIONS;IN_ELIM_THM';IN   ];
  ASM_MESON_TAC[];
  ASM_MESON_TAC[INVERSE_XY;IN ];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  UND 2;
  DISCH_THEN IMATCH_MP_TAC ;
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

let bicont_homeomorphism = prove_by_refinement(
  `!f U V. (BIJ (f:A->B) (UNIONS U) (UNIONS V)) /\ (continuous f U V) /\
    (continuous (INV  f (UNIONS U) (UNIONS V)) V U) ==>
     (homeomorphism f U V)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[homeomorphism];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  UND 2;
  REWRITE_TAC[continuous;IN;preimage ];
  DISCH_ALL_TAC;
  TYPE_THEN `A` (USE 2 o SPEC);
  REWR 2;
  TYPE_THEN `{x | UNIONS V x /\ A (INV f (UNIONS U) (UNIONS V) x)}= (IMAGE f A) ` SUBGOAL_TAC;
  IMATCH_MP_TAC  EQ_EXT ;
  X_GEN_TAC `t:B`;
  REWRITE_TAC[IN_ELIM_THM';IMAGE ;IN ];
  EQ_TAC ;
  DISCH_ALL_TAC;
  TYPE_THEN `(INV f (UNIONS U) (UNIONS V) t)` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[INVERSE_DEF;IN;BIJ ];
  DISCH_ALL_TAC;
  CHO 4;
  SUBCONJ_TAC;
  USE 0 (REWRITE_RULE[BIJ;INJ]);
  IN_OUT_TAC ;
  ASM_REWRITE_TAC[];
  AND 4;
  AND 5;
  TYPE_THEN `x` (USE 6 o SPEC);
  UND 6;
  DISCH_THEN (IMATCH_MP_TAC );
  REWRITE_TAC[UNIONS;IN;IN_ELIM_THM' ];
  ASM_MESON_TAC[];
  DISCH_TAC ;
  TYPE_THEN `INV f (UNIONS U) (UNIONS V) t = x` SUBGOAL_TAC;
  TYPE_THEN `(UNIONS U x)` SUBGOAL_TAC;
  REWRITE_TAC[UNIONS;IN_ELIM_THM';IN   ];
  ASM_MESON_TAC[];
  ASM_MESON_TAC[INVERSE_XY;IN ];
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

let open_and_closed = prove_by_refinement(
  `!(f:A->B) U V. (topology_ U) /\ (topology_ V) /\
     (BIJ f (UNIONS U) (UNIONS V)) ==>
     ((!A. (U A ==> V (IMAGE f A))) <=>
    (!B. (closed_ U B) ==> (closed_ V (IMAGE f B))))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  REWRITE_TAC[closed];
  EQ_TAC;
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  UND 4;
  UND 2;
  (* should have worked:
    ASM_MESON_TAC[SUBSET;IN;BIJ;INJ;IMAGE;IN_ELIM_THM'  ];
    bug found?  *)
  REWRITE_TAC[BIJ;IN;INJ;SUBSET;IMAGE;IN_ELIM_THM'  ];
  DISCH_ALL_TAC;
  NAME_CONFLICT_TAC;
  TYPE_THEN `y:B`  X_GEN_TAC;
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  REWRITE_TAC[open_DEF];
  USE 5 (REWRITE_RULE[open_DEF]);
  TYPE_THEN `UNIONS U DIFF B` (USE 3 o SPEC);
  REWR 3;
  TYPE_THEN `IMAGE f (UNIONS U DIFF B) = (UNIONS V DIFF IMAGE f B)` SUBGOAL_TAC;
  ASM_MESON_TAC[DIFF_SURJ];
  ASM_MESON_TAC[];
  REWRITE_TAC[open_DEF];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `UNIONS U DIFF A` (USE 3 o SPEC);
  TYPE_THEN `UNIONS U DIFF A SUBSET UNIONS U /\ U (UNIONS U DIFF (UNIONS U DIFF A))` SUBGOAL_TAC;
  ASM_SIMP_TAC[sub_union ; DIFF_DIFF2 ];
  ASM_REWRITE_TAC[SUBSET_DIFF];
  DISCH_TAC ;
  REWR 3;
  TYPE_THEN `UNIONS V DIFF IMAGE f (UNIONS U DIFF A) = IMAGE f A` SUBGOAL_TAC;
  ASM_MESON_TAC[DIFF_SURJ; sub_union; DIFF_DIFF2];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)

let hausdorff_homeomorphsim = prove_by_refinement(
  `!f U V. (BIJ (f:A->B) (UNIONS U) (UNIONS V)) /\ (continuous f U V) /\
    (compact U (UNIONS U)) /\ (hausdorff V) /\ (topology_ U) /\
    (topology_ V) ==> (homeomorphism f U V)`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[homeomorphism];
  ASM_SIMP_TAC[open_and_closed];
  DISCH_ALL_TAC;
  TYPEL_THEN [`U`;`UNIONS U`;`B`] (fun t-> ASSUME_TAC (SPECL t closed_compact));
  REWR 7;
  WITH 6 (REWRITE_RULE[closed]);
  REWR 7;
  IMATCH_MP_TAC  compact_closed ;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC image_compact;
  TYPE_THEN `U` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  AND 8;
  USE 0 (REWRITE_RULE[BIJ;INJ;IN ]);
  AND 0;
  AND 10;
  REWRITE_TAC[SUBSET;IN_IMAGE];
  REWRITE_TAC[IN];
  USE 9 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)


(* ------------------------------------------------------------------ *)
(* the metric and topology on the real numbers *)
(* ------------------------------------------------------------------ *)

let d_real = euclid_def `d_real x y = ||. (x -. y)`;;

(*
let real_topology = euclid_def
     `real_topology = top_of_metric (UNIV,d_real)`;;
*)

let metric_real = prove_by_refinement(
  `metric_space (UNIV,d_real)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:7573:4:metric_real:0", {miz|metric_space ((:real),d_real)
proof
  forall x y z.
      &0 <= abs (x - y) /\
      (&0 = abs (x - y) <=> x = y) /\
      abs (x - y) = abs (y - x) /\
      abs (x - z) <= abs (x - y) + abs (y - z) [sufficient] by REAL_ARITH_TAC;
qed by REWRITE_TAC [metric_space; UNIV; d_real], sufficient;
|miz}))]);;
  (* }}} *)

let continuous_euclid1 = prove_by_refinement(
  `!i  n. continuous (coord i)
    (top_of_metric (euclid n,d_euclid))
    (top_of_metric (UNIV,d_real))`,
  (* {{{ proof *)

  [
  TYPE_THEN `!i  n . IMAGE (coord i) (euclid n) SUBSET (UNIV) /\ metric_space (euclid n,d_euclid) /\ metric_space (UNIV,d_real)` SUBGOAL_TAC;
  REP_GEN_TAC;
  REWRITE_TAC[UNIV ;SUBSET;IN];
  REWRITE_TAC[metric_euclid;metric_real;GSYM UNIV];
  DISCH_TAC;
  DISCH_ALL_TAC;
  TYPEL_THEN [`i`;`n`] (USE 0 o SPECL);
  USE 0 (IMATCH_MP metric_continuous_continuous);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  RIGHT_TAC "delta";
  DISCH_ALL_TAC;
  REWRITE_TAC[d_real;IN;coord];
  TYPE_THEN `epsilon` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  GEN_TAC;
  DISCH_ALL_TAC;
  UND 4;
  IMATCH_MP_TAC  (REAL_ARITH  `(a <=. b) ==> ((b <. e) ==> (a <. e))`);
  ASM_MESON_TAC[proj_contraction];
  ]);;

  (* }}} *)


let interval_closed_ball = prove_by_refinement(
   `!a b . ? x r. (a <=. b) ==>
   ({x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} =
    (closed_ball(euclid 1,d_euclid)) x r)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:7615:4:interval_closed_ball:0", {miz|!a b. (exists x r.
    a <= b
    ==> {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} =
        closed_ball (euclid 1,d_euclid) x r)
proof
  let a b be real;
  take (a + b) / &2 *# dirac_delta 0;
  take (b - a) / &2;
  assume a <= b [hyp];
  forall x.
      euclid 1 x /\ a <= x 0 /\ x 0 <= b <=>
      euclid 1 ((a + b) / &2 *# dirac_delta 0) /\
      euclid 1 x /\
      d_euclid ((a + b) / &2 *# dirac_delta 0) x <= (b - a) / &2 [sufficient2]
  proof
    let x be num->real;
    euclid 1 x
    ==> (a <= x 0 /\ x 0 <= b <=>
         euclid 1 ((a + b) / &2 *# dirac_delta 0) /\
         d_euclid ((a + b) / &2 *# dirac_delta 0) x <= (b - a) / &2) [sufficient3]
    proof
      assume euclid 1 x [hyp2];
      now [sufficient4]
        let z be num->real;
        assume (a + b) / &2 *# dirac_delta 0 = z [hyp3];
        thus a <= x 0 /\ x 0 <= b <=> euclid 1 z /\ d_euclid z x <= (b - a) / &2
        proof
          euclid 1 z [first]
          proof
            euclid 1 ((a + b) / &2 *# dirac_delta 0) [sufficient5] by MESON_TAC [euclid_dirac], hyp, hyp2, hyp3;
          qed by EXPAND_TAC "z", hyp, hyp2, hyp3, sufficient5;
          euclid 1 z
          ==> (a <= x 0 /\ x 0 <= b <=>
               euclid 1 z /\ d_euclid z x <= (b - a) / &2) [second]
          proof
            assume euclid 1 z [hyp4];
            now [sufficient9]
              let t be real;
              assume x 0 = t [hyp5];
              thus a <= t /\ t <= b <=>
              abs (((a + b) / &2 *# dirac_delta 0) 0 - t) <= (b - a) / &2
              proof
                (a <= t <=> (a + b) / &2 - (b - a) / &2 <= t) /\
                (t <= b <=> t <= (a + b) / &2 + (b - a) / &2) [sufficient14]
                proof
                  thus a <= t <=> (a + b) / &2 - (b - a) / &2 <= t
                  proof
                    (a + b) / &2 - (b - a) / &2 = a [first3]
                    proof
                      a * &2 * inv (&2) = a [sufficient18] by REDUCE_TAC, hyp, hyp2, hyp3, hyp4, hyp5;
                      (a + b) * inv (&2) - (b - a) * inv (&2) = a [sufficient17] by REWRITE_TAC [REAL_ARITH `(a+b)*C - (b-a)*C  = a*(&.2*C) `], sufficient18;
                    qed by REWRITE_TAC [real_div], sufficient17;
                    (a + b) / &2 - (b - a) / &2 = a
                    ==> (a <= t <=> (a + b) / &2 - (b - a) / &2 <= t) [second3] by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp, hyp2, hyp3, hyp4, hyp5;
                  qed by TYPE_THEN `(a + b) / &2 - (b - a) / &2 = a` SUBGOAL_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first3, second3;
                  thus t <= b <=> t <= (a + b) / &2 + (b - a) / &2
                  proof
                    (a + b) / &2 + (b - a) / &2 = b [first2]
                    proof
                      b * &2 * inv (&2) = b [sufficient16] by REDUCE_TAC, hyp, hyp2, hyp3, hyp4, hyp5;
                      (a + b) * inv (&2) + (b - a) * inv (&2) = b [sufficient15] by REWRITE_TAC [REAL_ARITH `(a+b) * C + (b - a) * C = b *(&.2*C)`], sufficient16;
                    qed by REWRITE_TAC [real_div], sufficient15;
                    (a + b) / &2 + (b - a) / &2 = b
                    ==> (t <= b <=> t <= (a + b) / &2 + (b - a) / &2) [second2] by DISCH_THEN (fun t -> REWRITE_TAC [t]), hyp, hyp2, hyp3, hyp4, hyp5;
                  qed by TYPE_THEN `(a+ b) /(&.2) + (b - a)/(&.2) = b` SUBGOAL_TAC, hyp, hyp2, hyp3, hyp4, hyp5, first2, second2;
                end;
                (a <= t <=> (a + b) / &2 <= t + (b - a) / &2) /\
                (t <= b <=> t - (b - a) / &2 <= (a + b) / &2) [sufficient13] by ONCE_REWRITE_TAC
                  [REAL_ARITH
                     `((x <=. u + v) <=> (x - v <=. u)) /\ ((x - u <= v) <=> (x <=. v + u))`], sufficient14;
                a <= t /\ t <= b <=>
                t - (b - a) / &2 <= (a + b) / &2 /\ (a + b) / &2 <= t + (b - a) / &2 [sufficient12] by IMATCH_MP_TAC
                  (TAUT `((a = d) /\ (b = C))    ==> ((a /\ b) <=> (C /\ d))`), hyp, hyp2, hyp3, hyp4, hyp5, sufficient13;
                a <= t /\ t <= b <=> abs ((a + b) / &2 - t) <= (b - a) / &2 [sufficient11] by REWRITE_TAC [GSYM INTERVAL_ABS], sufficient12;
                a <= t /\ t <= b <=> abs ((a + b) / &2 * &1 - t) <= (b - a) / &2 [sufficient10] by REDUCE_TAC, hyp, hyp2, hyp3, hyp4, hyp5, sufficient11;
              qed by REWRITE_TAC [dirac_delta; euclid_scale], sufficient10;
            end;
            a <= x 0 /\ x 0 <= b <=>
            abs (((a + b) / &2 *# dirac_delta 0) 0 - x 0) <= (b - a) / &2 [sufficient8] by TYPE_THEN `t = x 0` ABBREV_TAC, hyp, hyp2, hyp3, hyp4, sufficient9;
            a <= x 0 /\ x 0 <= b <=> abs (z 0 - x 0) <= (b - a) / &2 [sufficient7] by EXPAND_TAC "z", hyp, hyp2, hyp3, hyp4, sufficient8;
            a <= x 0 /\ x 0 <= b <=> d_euclid z x <= (b - a) / &2 [sufficient6] by ASM_SIMP_TAC [euclid1_abs], hyp, hyp2, hyp3, hyp4, sufficient7;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient6;
        qed by TYPE_THEN `euclid 1 z` SUBGOAL_TAC, hyp, hyp2, hyp3, first, second;
      end;
    qed by TYPE_THEN `z = ((a + b) / &2 *# dirac_delta 0)` ABBREV_TAC, hyp, hyp2, sufficient4;
  qed by IMATCH_MP_TAC
    (TAUT
       `(a ==> (b <=> d /\ c))  ==> (a /\ b <=> d /\ a /\ c)`), hyp, sufficient3;
  forall x.
      {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} x <=>
      closed_ball (euclid 1,d_euclid) ((a + b) / &2 *# dirac_delta 0)
      ((b - a) / &2)
      x [sufficient] by REWRITE_TAC [closed_ball; IN_ELIM_THM'], sufficient2;
qed by IMATCH_MP_TAC EQ_EXT, hyp, sufficient;
|miz}))]);;
  (* }}} *)

let interval_euclid1_closed = prove_by_refinement(
  `!a b. closed_ (top_of_metric (euclid 1,d_euclid))
 {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b}`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  ASM_CASES_TAC `a <=. b`;
  ASSUME_TAC interval_closed_ball;
  TYPEL_THEN [`a`;`b`] (USE 1 o SPECL);
  (CHO 1);
  CHO 1;
  REWR 1;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC closed_ball_closed;
  REWRITE_TAC[metric_euclid];
  TYPE_THEN `{x | euclid 1 x /\ a <= x 0 /\ x 0 <= b}= EMPTY ` SUBGOAL_TAC ;
  REWRITE_TAC[EQ_EMPTY;IN_ELIM_THM' ];
  GEN_TAC;
  TYPE_THEN `t = x 0 ` ABBREV_TAC;
  KILL 1;
  IMATCH_MP_TAC  (TAUT `~(b /\ C) ==> ~( a /\ b/\ C)`);
  UND 0;
  REAL_ARITH_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  IMATCH_MP_TAC  empty_closed;
  IMATCH_MP_TAC  top_of_metric_top  ;
  REWRITE_TAC[metric_euclid];
  ]);;
  (* }}} *)

let interval_euclid1_bounded = prove_by_refinement(
  `!a b. metric_bounded
    ({x | euclid 1 x /\ a <= x 0 /\ x 0 <= b},d_euclid)`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[metric_bounded];
  ASSUME_TAC interval_closed_ball;
  TYPEL_THEN [`a`;`b`] (USE 0 o SPECL);
  CHO 0;
  CHO 0;
  ASM_CASES_TAC `a <=. b`;
  REWR 0;
  ASM_REWRITE_TAC[];
  TYPE_THEN `x` EXISTS_TAC;
  TYPE_THEN `r + (&.1) ` EXISTS_TAC;
  REWRITE_TAC[open_ball;SUBSET;IN ;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 2;
  REWRITE_TAC[closed_ball;IN_ELIM_THM' ];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 4;
  ASM_SIMP_TAC[euclid1_abs ];
  TYPE_THEN  `t = x 0` ABBREV_TAC;
  TYPE_THEN `s = x' 0` ABBREV_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `&.0 <=. r` SUBGOAL_TAC;
  UND 6;
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  REDUCE_TAC;
  ASM_REWRITE_TAC[];
  UND 6;
  UND 7;
  REAL_ARITH_TAC ;
  TYPE_THEN `{x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} = EMPTY` SUBGOAL_TAC;
  REWRITE_TAC[EQ_EMPTY;IN_ELIM_THM' ];
  GEN_TAC;
  TYPE_THEN `t = x 0 ` ABBREV_TAC;
  KILL 2;
  IMATCH_MP_TAC  (TAUT `~(b /\ C) ==> ~( a /\ b/\ C)`);
  UND 1;
  REAL_ARITH_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  REWRITE_TAC[EMPTY_SUBSET];
  ]);;
  (* }}} *)

let interval_euclid1_compact = prove_by_refinement(
  `!a b. compact (top_of_metric(euclid 1,d_euclid))
    {x | (euclid 1 x) /\ (a <=. (x 0)) /\ (x 0 <= b)}`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:7738:4:interval_euclid1_compact:0", {miz|forall a b.
    compact (top_of_metric (euclid 1,d_euclid))
    {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b}
proof
  let a b be real;
  {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET euclid 1 [first]
  proof
    forall x. euclid 1 x /\ a <= x 0 /\ x 0 <= b ==> euclid 1 x [sufficient] by MESON_TAC [];
  qed by REWRITE_TAC [SUBSET; IN; IN_ELIM_THM'], sufficient;
  {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET euclid 1
  ==> compact (top_of_metric (euclid 1,d_euclid))
      {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} [second]
  proof
    assume {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET euclid 1 [hyp];
    closed_ (top_of_metric (euclid 1,d_euclid))
    {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} /\
    metric_bounded ({x | euclid 1 x /\ a <= x 0 /\ x 0 <= b},d_euclid) [sufficient2]
    proof
      thus closed_ (top_of_metric (euclid 1,d_euclid))
      {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} by MATCH_ACCEPT_TAC interval_euclid1_closed, hyp;
      thus metric_bounded ({x | euclid 1 x /\ a <= x 0 /\ x 0 <= b},d_euclid) by MATCH_ACCEPT_TAC interval_euclid1_bounded, hyp;
    end;
  qed by ASM_SIMP_TAC [compact_euclid], hyp, sufficient2;
qed by TYPE_THEN
  `{x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET (euclid 1)`
  SUBGOAL_TAC, first, second;
|miz}))]);;
  (* }}} *)

let interval_image = prove_by_refinement(
  `!a b. {x | a <=. x /\ (x <= b)} =
    IMAGE (coord 0) {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b}`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:7755:4:interval_image:0", {miz|!(a:real) (b:real).
    {(x:real) | (real_le:real->real->bool) (a:real) (x:real) /\
                (real_le:real->real->bool) (x:real) (b:real)} =
    (IMAGE:((num->real)->real)->((num->real)->bool)->real->bool)
    ((euclid'coord:num->(num->real)->real) 0)
    {(x:num->real) | (euclid'euclid:num->(num->real)->bool) 1
                     (x:num->real) /\
                     (real_le:real->real->bool) (a:real)
                     ((x:num->real) 0) /\
                     (real_le:real->real->bool) ((x:num->real) 0)
                     (b:real)} [1]
proof
  let a b be real;
  !(x:real).
      ((real_le:real->real->bool) (a:real) (x:real) /\
       (real_le:real->real->bool) (x:real) (b:real)) =
      (?(x':num->real).
           ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
            (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
            (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
           (x:real) =
           (euclid'coord:num->(num->real)->real) 0 (x':num->real)) [2]
  proof
    let x be real;
    (real_le:real->real->bool) (a:real) (x:real)
    ==> (real_le:real->real->bool) (x:real) (b:real)
    ==> (?(x':num->real).
             ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
              (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
              (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
             (x:real) =
             (euclid'coord:num->(num->real)->real) 0 (x':num->real)) [3]
    proof
      assume (real_le:real->real->bool) (a:real) (x:real) [4];
      assume (real_le:real->real->bool) (x:real) (b:real) [5];
      (real_le:real->real->bool) (a:real) (x:real) /\
      (real_le:real->real->bool) (x:real) (b:real) [6]
        by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"] (ASM_REWRITE_TAC []),5,4;
      ((euclid'euclid:num->(num->real)->bool) 1
       ((euclid'euclid_scale:real->(num->real)->num->real) (x:real)
       ((dirac_delta:num->num->real) 0)) /\
       (real_le:real->real->bool) (a:real)
       ((euclid'euclid_scale:real->(num->real)->num->real) (x:real)
        ((dirac_delta:num->num->real) 0)
       0) /\
       (real_le:real->real->bool)
       ((euclid'euclid_scale:real->(num->real)->num->real) (x:real)
        ((dirac_delta:num->num->real) 0)
       0)
       (b:real)) /\
      (x:real) =
      (euclid'coord:num->(num->real)->real) 0
      ((euclid'euclid_scale:real->(num->real)->num->real) (x:real)
      ((dirac_delta:num->num->real) 0)) [7]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (REWRITE_TAC [coord_dirac; euclid_dirac; dirac_0]),5,4,6;
      ?(x':num->real).
          ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
           (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
           (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
          (x:real) =
          (euclid'coord:num->(num->real)->real) 0 (x':num->real) [8]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (TYPE_THEN (parse_term "x *# (dirac_delta 0)") EXISTS_TAC),5,4,7;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,8;
    (real_le:real->real->bool) (a:real) (x:real) /\
    (real_le:real->real->bool) (x:real) (b:real)
    ==> (?(x':num->real).
             ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
              (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
              (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
             (x:real) =
             (euclid'coord:num->(num->real)->real) 0 (x':num->real)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
    (?(x':num->real).
         ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
          (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
          (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
         (x:real) =
         (euclid'coord:num->(num->real)->real) 0 (x':num->real))
    ==> (real_le:real->real->bool) (a:real) (x:real) /\
        (real_le:real->real->bool) (x:real) (b:real) [10]
    proof
      assume ?(x':num->real).
                 ((euclid'euclid:num->(num->real)->bool) 1
                  (x':num->real) /\
                  (real_le:real->real->bool) (a:real)
                  ((x':num->real) 0) /\
                  (real_le:real->real->bool) ((x':num->real) 0)
                  (b:real)) /\
                 (x:real) =
                 (euclid'coord:num->(num->real)->real) 0 (x':num->real) [11];
      !(x':num->real).
          ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
           (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
           (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
          (x:real) =
          (euclid'coord:num->(num->real)->real) 0 (x':num->real)
          ==> (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real) [12]
      proof
        let x' be num->real;
        assume ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
                (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
                (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
               (x:real) =
               (euclid'coord:num->(num->real)->real) 0 (x':num->real) [13];
        ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
         (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
         (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
        (x:real) = (x':num->real) 0
        ==> (real_le:real->real->bool) (a:real) (x:real) /\
            (real_le:real->real->bool) (x:real) (b:real) [14]
        proof
          assume ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
                 (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
                 (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
                 (x:real) = (x':num->real) 0 [15];
          (real_le:real->real->bool) (a:real) (x:real) /\
          (real_le:real->real->bool) (x:real) (b:real) [16]
            by MIZ3_HOL_CONTEXT ["Z-0"] (ASM_REWRITE_TAC []),15;
        qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),15,16;
        (real_le:real->real->bool) (a:real) (x:real) /\
        (real_le:real->real->bool) (x:real) (b:real) [17]
          by MIZ3_HOL_BRANCHES ["Z-0"] 1 (USE 0 (REWRITE_RULE [coord])),13,14;
      qed by MIZ3_HOL_BRANCHES [""] 1 (!EVERY_STEP_TAC),13,17;
      (real_le:real->real->bool) (a:real) (x:real) /\
      (real_le:real->real->bool) (x:real) (b:real) [18]
        by MIZ3_HOL_BRANCHES ["Z-0"] 1 (CHO 0),11,12;
    qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),11,18;
    ((real_le:real->real->bool) (a:real) (x:real) /\
     (real_le:real->real->bool) (x:real) (b:real)) =
    (?(x':num->real).
         ((euclid'euclid:num->(num->real)->bool) 1 (x':num->real) /\
          (real_le:real->real->bool) (a:real) ((x':num->real) 0) /\
          (real_le:real->real->bool) ((x':num->real) 0) (b:real)) /\
         (x:real) =
         (euclid'coord:num->(num->real)->real) 0 (x':num->real)) [19]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),19;
  !(x:real).
      {(x:real) | (real_le:real->real->bool) (a:real) (x:real) /\
                  (real_le:real->real->bool) (x:real) (b:real)}
      (x:real) =
      (IMAGE:((num->real)->real)->((num->real)->bool)->real->bool)
      ((euclid'coord:num->(num->real)->real) 0)
      {(x:num->real) | (euclid'euclid:num->(num->real)->bool) 1
                       (x:num->real) /\
                       (real_le:real->real->bool) (a:real)
                       ((x:num->real) 0) /\
                       (real_le:real->real->bool) ((x:num->real) 0)
                       (b:real)}
      (x:real) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM'; IMAGE]),2;
  {(x:real) | (real_le:real->real->bool) (a:real) (x:real) /\
              (real_le:real->real->bool) (x:real) (b:real)} =
  (IMAGE:((num->real)->real)->((num->real)->bool)->real->bool)
  ((euclid'coord:num->(num->real)->real) 0)
  {(x:num->real) | (euclid'euclid:num->(num->real)->bool) 1
                   (x:num->real) /\
                   (real_le:real->real->bool) (a:real)
                   ((x:num->real) 0) /\
                   (real_le:real->real->bool) ((x:num->real) 0)
                   (b:real)} [21]
    by MIZ3_HOL_BRANCHES [] 1 (IMATCH_MP_TAC EQ_EXT),20;
qed by MIZ3_HOL_BRANCHES [] 1 (!EVERY_STEP_TAC),21;
|miz}))]);;

  (* }}} *)

let interval_compact = prove_by_refinement(
  `!a b. compact (top_of_metric (UNIV,d_real))
        {x | a <=. x /\ (x <=. b)} `,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:7778:4:interval_compact:0", {miz|!a b. (compact (top_of_metric ((:real),d_real)) {x | a <= x /\ x <= b})
proof
  let a b be real;
  exists U.
      continuous (coord 0) U (top_of_metric ((:real),d_real)) /\
      compact U {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} /\
      IMAGE (coord 0) {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET
      UNIONS (top_of_metric ((:real),d_real)) [sufficient2]
  proof
    take top_of_metric (euclid 1,d_euclid);
    IMAGE (coord 0) {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET (:real) [sufficient4] by REWRITE_TAC [UNIV; SUBSET; IN];
    IMAGE (coord 0) {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b} SUBSET
    UNIONS (top_of_metric ((:real),d_real)) [sufficient3] by SIMP_TAC [GSYM top_of_metric_unions; metric_real], sufficient4;
  qed by REWRITE_TAC [continuous_euclid1; interval_euclid1_compact], sufficient3;
  compact (top_of_metric ((:real),d_real))
  (IMAGE (coord 0) {x | euclid 1 x /\ a <= x 0 /\ x 0 <= b}) [sufficient] by IMATCH_MP_TAC image_compact, sufficient2;
qed by REWRITE_TAC [interval_image], sufficient;
|miz}))]);;
  (* }}} *)

let half_open = prove_by_refinement(
  `!a. top_of_metric(UNIV,d_real ) { x | x <. a}`,
  (* {{{ proof *)
  [
  GEN_TAC;
  ASSUME_TAC open_nbd ;
  TYPEL_THEN [`top_of_metric (UNIV,d_real)`;` {x | x < a}`] (USE 0 o ISPECL);
  USE 0 (SIMP_RULE[top_of_metric_top;metric_real ]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  TYPE_THEN `open_ball (UNIV,d_real) x (a - x)` EXISTS_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  DISCH_ALL_TAC;
  CONJ_TAC;
  REWRITE_TAC[open_ball;d_real ;IN;IN_ELIM_THM';UNIV ;SUBSET ];
  GEN_TAC ;
  UND 1;
  REAL_ARITH_TAC;
  CONJ_TAC;
  IMATCH_MP_TAC  (REWRITE_RULE[IN] open_ball_nonempty);
  REWRITE_TAC[metric_real; UNIV ];
  UND 1;
  REAL_ARITH_TAC;
  IMATCH_MP_TAC  open_ball_open;
  REWRITE_TAC[metric_real];
  ]);;
  (* }}} *)

let half_open_above = prove_by_refinement(
  `!a. top_of_metric(UNIV,d_real ) { x | a <. x}`,
  (* {{{ proof *)
  [
  GEN_TAC;
  ASSUME_TAC open_nbd ;
  TYPEL_THEN [`top_of_metric (UNIV,d_real)`;` {x | a <. x}`] (USE 0 o ISPECL);
  USE 0 (SIMP_RULE[top_of_metric_top;metric_real ]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  TYPE_THEN `open_ball (UNIV,d_real) x (x -. a)` EXISTS_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  DISCH_ALL_TAC;
  CONJ_TAC;
  REWRITE_TAC[open_ball;d_real ;IN;IN_ELIM_THM';UNIV ;SUBSET ];
  GEN_TAC ;
  UND 1;
  REAL_ARITH_TAC;
  CONJ_TAC;
  IMATCH_MP_TAC  (REWRITE_RULE[IN] open_ball_nonempty);
  REWRITE_TAC[metric_real; UNIV ];
  UND 1;
  REAL_ARITH_TAC;
  IMATCH_MP_TAC  open_ball_open;
  REWRITE_TAC[metric_real];
  ]);;
  (* }}} *)

let joinf = euclid_def `joinf (f:real -> A)  g a =
  (\ x . (if (x <. a) then (f x) else (g x)))`;;

let joinf_cont = prove_by_refinement(
  `!U a  (f:real -> A) g.
   (continuous f (top_of_metric(UNIV,d_real)) U) /\
   (continuous g (top_of_metric(UNIV,d_real)) U) /\
   (f a = (g a)) ==>
   ( (continuous (joinf f g a) (top_of_metric(UNIV,d_real)) U))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[continuous];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  REWRITE_TAC[IN ];
  ASSUME_TAC open_nbd;
  TYPEL_THEN [`top_of_metric (UNIV,d_real)`;`(preimage (UNIONS (top_of_metric (UNIV,d_real))) (joinf f g a) v)`] (USE 4 o ISPECL);
  USE 4 (SIMP_RULE [top_of_metric_top;metric_real  ]);
  ASM_REWRITE_TAC[];
  GEN_TAC;
  REWRITE_TAC[subset_preimage];
  RIGHT_TAC "B";
  DISCH_TAC;
  SIMP_TAC[GSYM top_of_metric_unions; metric_real];
  REWRITE_TAC[SUBSET_UNIV];
  MP_TAC (REAL_ARITH `(x = a) \/ (x <. a) \/ (a <. x)`);
  REP_CASES_TAC;
  TYPE_THEN `B = (preimage (UNIONS (top_of_metric (UNIV,d_real))) f  v) INTER (preimage (UNIONS (top_of_metric (UNIV,d_real)))  g v)` ABBREV_TAC ;
  TYPE_THEN `B` EXISTS_TAC;
  CONJ_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;IN  ];
  GEN_TAC;
  LEFT_TAC "x";
  GEN_TAC ;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 9;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;IN_ELIM_THM';IN  ];
  REWRITE_TAC[REWRITE_RULE[IN] in_preimage;joinf ];
  COND_CASES_TAC;
  MESON_TAC[];
  MESON_TAC[];
  CONJ_TAC ;
  ASM_REWRITE_TAC[];
  UND 5;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;IN;IN_ELIM_THM'];
  REWRITE_TAC[REWRITE_RULE[IN] in_preimage];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[joinf];
  REWRITE_TAC[REAL_ARITH `~(a<. a)`];
  ASSUME_TAC top_of_metric_top;
  TYPEL_THEN [`UNIV:real -> bool`;`d_real `] (USE 8 o ISPECL);
  USE 8 (REWRITE_RULE[metric_real ]);
  USE 8 (REWRITE_RULE[topology]);
  EXPAND_TAC "B";
  KILL 7;
  TYPE_THEN `v` (USE 0 o SPEC);
  TYPE_THEN `v` (USE 1 o SPEC);
  ASM_MESON_TAC[IN ];
  (* 2nd case x < a *)
  TYPE_THEN `B = { x | x <. a } INTER (preimage (UNIONS (top_of_metric (UNIV,d_real))) f v)` ABBREV_TAC ;
  TYPE_THEN `B` EXISTS_TAC;
  CONJ_TAC;
  ASM_REWRITE_TAC[SUBSET;IN_IMAGE ; IN;joinf ];
  GEN_TAC ;
  LEFT_TAC "x";
  GEN_TAC ;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 9;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER ;IN ;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  USE 10 (REWRITE_RULE[REWRITE_RULE[IN] in_preimage]);
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 5;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;IN;IN_ELIM_THM'];
  REWRITE_TAC[REWRITE_RULE[IN] in_preimage];
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 8;
  REWRITE_TAC[joinf];
  ASM_REWRITE_TAC[];
  ASSUME_TAC top_of_metric_top;
  TYPEL_THEN [`UNIV:real -> bool`;`d_real `] (USE 8 o ISPECL);
  USE 8 (REWRITE_RULE[metric_real ]);
  USE 8 (REWRITE_RULE[topology]);
  TYPE_THEN `v` (USE 0 o SPEC);
  TYPE_THEN `v` (USE 1 o SPEC);
  EXPAND_TAC "B";
  KILL 7;
  KILL 5;
  KILL 4;
  KILL 1;
  KILL 6;
  TYPEL_THEN [`{x | x < a}`;`preimage (UNIONS (top_of_metric (UNIV,d_real))) f v`] (USE 8 o ISPECL);
  RIGHT 1 "V";
  RIGHT 1 "V";
  AND 1;
  AND 1;
  REWR 0;
  USE 0 (REWRITE_RULE[IN]);
  REWR 5;
  USE 5 (REWRITE_RULE[half_open]);
  ASM_REWRITE_TAC[];
  (* case 3 a < x *)
  TYPE_THEN `B = { x | a <. x } INTER (preimage (UNIONS (top_of_metric (UNIV,d_real))) g v)` ABBREV_TAC ;
  TYPE_THEN `B` EXISTS_TAC;
  CONJ_TAC;
  ASM_REWRITE_TAC[SUBSET;IN_IMAGE ; IN;joinf ];
  GEN_TAC ;
  LEFT_TAC "x";
  GEN_TAC ;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 9;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER ;IN ;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  USE 10 (REWRITE_RULE[REWRITE_RULE[IN] in_preimage]);
  ASM_REWRITE_TAC[];
  USE 9 (MATCH_MP (REAL_ARITH `a < x'' ==> (~(x'' <. a))`));
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  UND 5;
  EXPAND_TAC "B";
  REWRITE_TAC[INTER;IN;IN_ELIM_THM'];
  REWRITE_TAC[REWRITE_RULE[IN] in_preimage];
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  UND 8;
  REWRITE_TAC[joinf];
  USE 6 (MATCH_MP (REAL_ARITH `a < x'' ==> (~(x'' <. a))`));
  ASM_REWRITE_TAC[];
  ASSUME_TAC top_of_metric_top;
  TYPEL_THEN [`UNIV:real -> bool`;`d_real `] (USE 8 o ISPECL);
  USE 8 (REWRITE_RULE[metric_real ]);
  USE 8 (REWRITE_RULE[topology]);
  TYPE_THEN `v` (USE 0 o SPEC);
  TYPE_THEN `v` (USE 1 o SPEC);
  EXPAND_TAC "B";
  KILL 7;
  KILL 5;
  KILL 4;
  KILL 0;
  KILL 6;
  TYPEL_THEN [`{x | a < x}`;`preimage (UNIONS (top_of_metric (UNIV,d_real))) g v`] (USE 8 o ISPECL);
  RIGHT 0 "V";
  RIGHT 0 "V";
  AND 0;
  AND 0;
  REWR 1;
  USE 1 (REWRITE_RULE[IN]);
  REWR 5;
  USE 5 (REWRITE_RULE[half_open_above]);
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)

let neg_cont = prove_by_refinement(
  `continuous ( --.)
     (top_of_metric(UNIV,d_real)) (top_of_metric(UNIV,d_real))  `,
  (* {{{ proof *)
  [
  TYPE_THEN `IMAGE ( --. ) (UNIV) SUBSET (UNIV)` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN;UNION;UNIV ];
  DISCH_TAC;
  ASM_SIMP_TAC[metric_continuous_continuous;metric_real ];
  REWRITE_TAC[metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  TYPE_THEN `epsilon` EXISTS_TAC;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[UNIV;IN;d_real  ];
  REAL_ARITH_TAC;
  ]);;
  (* }}} *)

let add_cont = prove_by_refinement(
  `!u. (continuous ( (+.) u))
      (top_of_metric(UNIV,d_real)) (top_of_metric(UNIV,d_real))  `,
  (* {{{ proof *)

  [
  GEN_TAC;
  TYPE_THEN `IMAGE ( (+.) u ) (UNIV) SUBSET (UNIV)` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN;UNION;UNIV ];
  DISCH_TAC;
  ASM_SIMP_TAC[metric_continuous_continuous;metric_real ];
  REWRITE_TAC[metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  TYPE_THEN `epsilon` EXISTS_TAC;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[UNIV;IN;d_real  ];
  REAL_ARITH_TAC;
  ]);;

  (* }}} *)

let continuous_scale = prove_by_refinement(
  `!x n. (euclid n x) ==>
     (continuous (\t. (t *# x)) (top_of_metric(UNIV,d_real))
     (top_of_metric(euclid n,d_euclid)))`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  ASSUME_TAC metric_euclid;
  ASSUME_TAC metric_real ;
  TYPE_THEN `IMAGE (\t. (t *# x)) (UNIV) SUBSET (euclid n)` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;IN_ELIM_THM'];
  REWRITE_TAC[Q_ELIM_THM'';IN ; UNIV ];
  ASM_MESON_TAC[euclid_scale_closure];
  ASM_SIMP_TAC[metric_continuous_continuous];
  DISCH_TAC;
  REWRITE_TAC[metric_continuous;metric_continuous_pt];
  DISCH_ALL_TAC;
  REWRITE_TAC[IN;UNIV];
  TYPE_THEN `euclidean x` SUBGOAL_TAC;
  ASM_MESON_TAC[euclidean];
  ASM_SIMP_TAC[norm_scale;d_real];
  DISCH_TAC;
  TYPE_THEN `norm x <=. &.1`  ASM_CASES_TAC ;
  TYPE_THEN `epsilon` EXISTS_TAC;
  DISCH_ALL_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  MP_TAC (SPEC `x' -. y` REAL_ABS_POS);
  DISCH_TAC ;
  USE 5 (MATCH_MP (SPEC `x' -. y` REAL_PROP_LE_LABS));
  USE 5 (CONV_RULE REDUCE_CONV);
  UND 5;
  UND 7;
  REAL_ARITH_TAC ;
  TYPE_THEN `epsilon / norm x` EXISTS_TAC;
  DISCH_ALL_TAC;
  CONJ_TAC;
  IMATCH_MP_TAC  REAL_LT_DIV;
  ASM_REWRITE_TAC[];
  UND 5;
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  ASM_MESON_TAC[REAL_ARITH `~(x <= &.1) ==> (&.0 <. x)`;REAL_LT_RDIV_EQ];
  ]);;

  (* }}} *)

let continuous_lin_combo = prove_by_refinement(
  `! x y n. (euclid n x) /\ (euclid n y) ==>
    (continuous (\t. (t *# x + (&.1 - t) *# y))
     (top_of_metric(UNIV,d_real))
     (top_of_metric(euclid n,d_euclid)))`,
  (* {{{ proof *)

  let comp_elim_tac = (  IMATCH_MP_TAC  continuous_comp THEN
  TYPE_THEN `(top_of_metric (UNIV,d_real))` EXISTS_TAC THEN
  ASM_SIMP_TAC[add_cont;neg_cont;continuous_scale] THEN
  REWRITE_TAC[SUBSET;IN_IMAGE;Q_ELIM_THM''] THEN
  SIMP_TAC[GSYM top_of_metric_unions ;metric_real;IN_UNIV ] ) in
  [
  DISCH_ALL_TAC;
  IMATCH_MP_TAC  continuous_sum;
  ASM_SIMP_TAC[metric_real;metric_euclid;top_of_metric_top;continuous_scale;SUBSET ;IN_IMAGE;Q_ELIM_THM'' ];
  ASM_SIMP_TAC[IN;euclid_scale_closure;continuous_scale];
  TYPE_THEN `(\t . (&. 1 - t) *# y) = (\t. t *# y) o ((--.) o ((+.) (--. (&.1))))` SUBGOAL_TAC;
  IMATCH_MP_TAC  EQ_EXT;
  REWRITE_TAC[o_DEF;REAL_ARITH `--.(--. u +. v) = (u -. v)`];
  DISCH_THEN (fun t-> REWRITE_TAC [t]);
  REPEAT comp_elim_tac;
  ]);;

  (* }}} *)


(* ------------------------------------------------------------------ *)
(* Connected Sets  *)
(* ------------------------------------------------------------------ *)

let connected = euclid_def `connected U (Z:A->bool) <=>
   (Z SUBSET (UNIONS U)) /\
   (!A B. (U A) /\ (U B) /\ (A INTER B = EMPTY ) /\
    (Z SUBSET (A UNION B)) ==> ((Z SUBSET A) \/ (Z SUBSET B)))`;;

let connected_unions = prove_by_refinement(
  `!U (Z1:A->bool) Z2. (connected U Z1) /\ (connected U Z2) /\
    ~(Z1 INTER Z2 = EMPTY) ==> (connected U (Z1 UNION Z2))`,
  (* {{{ proof *)
  [
  REWRITE_TAC[connected];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  SUBCONJ_TAC;
  REWRITE_TAC[UNION;SUBSET;IN;IN_ELIM_THM'   ];
  ASM_MESON_TAC[SUBSET ;IN];
  DISCH_TAC ;
  DISCH_ALL_TAC;
  TYPEL_THEN [`A`;`B`] (USE 1 o SPECL);
  REWR 1;
  TYPEL_THEN [`A`;`B`] (USE 3 o SPECL);
  REWR 3;
  WITH 9 (REWRITE_RULE[union_subset]);
  REWR 1;
  REWR 3;
  IMATCH_MP_TAC (TAUT  `(~b ==> a)   ==> (a \/ b)`);
  DISCH_ALL_TAC;
  USE 11 (REWRITE_RULE[union_subset]);
  (* start a case *)
  USE 4 (REWRITE_RULE[EMPTY_EXISTS]);
  CHO 4;
  USE 4 (REWRITE_RULE[IN;INTER;IN_ELIM_THM'  ]);
  REWRITE_TAC[union_subset];
  TYPE_THEN `~((Z1 SUBSET A) /\ (Z2 SUBSET B))` SUBGOAL_TAC;
  DISCH_ALL_TAC;
  USE 8 (REWRITE_RULE[EQ_EMPTY]);
  USE 8 (REWRITE_RULE[INTER;IN;IN_ELIM_THM' ]);
  ASM_MESON_TAC[SUBSET;IN];
  TYPE_THEN `~((Z2 SUBSET A) /\ (Z1 SUBSET B))` SUBGOAL_TAC;
  DISCH_ALL_TAC;
  USE 8 (REWRITE_RULE[EQ_EMPTY]);
  USE 8 (REWRITE_RULE[INTER;IN;IN_ELIM_THM' ]);
  ASM_MESON_TAC[SUBSET;IN];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)

let component_DEF = euclid_def `component U (x:A) y <=>
  (?Z. (connected U Z) /\ (Z x) /\ (Z y))`;;

let connected_sing = prove_by_refinement(
  `!U (x:A). (UNIONS U x) ==> (connected U {x})`,
  (* {{{ proof *)
  [
  REWRITE_TAC[connected];
  DISCH_ALL_TAC;
  CONJ_TAC;
  REWRITE_TAC[SUBSET;IN_SING ];
  ASM_MESON_TAC[IN];
  DISCH_ALL_TAC;
  UND 4;
  SET_TAC[];
  ]);;
  (* }}} *)

let component_refl = prove_by_refinement(
  `!U x. (UNIONS U x) ==> (component U x (x:A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:8199:4:component_refl:0", {miz|!(U:(A->bool)->bool) x. (UNIONS U x ==> component U x x)
proof
  forall (U :(A->bool)->bool) x.
      UNIONS (U :(A->bool)->bool) x
      ==> (exists Z. connected (U :(A->bool)->bool) Z /\ Z x) [sufficient] by ASM_MESON_TAC [IN_SING; IN; connected_sing];
qed by REWRITE_TAC [component_DEF], sufficient;
|miz}))]);;
  (* }}} *)

let component_symm = prove_by_refinement(
  `!U x y.  (component U x y) ==>
   (component U (y:A) x)`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:8208:4:component_symm:0", {miz|!(U:(A->bool)->bool) x y. (component U x y ==> component U y x) by MESON_TAC [component_DEF];
|miz}))]);;
  (* }}} *)

let component_trans = prove_by_refinement(
  `!U (x:A) y z. (component U x y) /\ (component U y z) ==>
   (component U x z)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[component_DEF];
  DISCH_ALL_TAC;
  CHO 0;
  CHO 1;
  TYPE_THEN `connected U (Z UNION Z')` SUBGOAL_TAC;
  IMATCH_MP_TAC connected_unions;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[EMPTY_EXISTS ];
  REWRITE_TAC[IN;INTER;IN_ELIM_THM' ];
  TYPE_THEN `y` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  TYPE_THEN `Z UNION Z'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[UNION;IN;IN_ELIM_THM' ];
  ASM_REWRITE_TAC[];
  ]);;
  (* }}} *)

(* based on the Bolzano lemma *)

let connect_real = prove_by_refinement(
  `!a b. connected (top_of_metric (UNIV,d_real))
    {x | a <=. x /\ x <=. b }`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[connected];
  ASSUME_TAC metric_real;
  ASM_SIMP_TAC[GSYM top_of_metric_unions];
  SUBCONJ_TAC;
  REWRITE_TAC[UNIV;SUBSET;IN ];
  DISCH_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `\ (u ,v ). ( u <. a) \/ (b <. v) \/ ({x | u <=. x /\ x <=. v } SUBSET A) \/ ({x | u <=. x /\ x <=. v } SUBSET B)` (fun t-> ASSUME_TAC (SPEC t BOLZANO_LEMMA ));
  UND 6;
  GBETA_TAC ;
  IMATCH_MP_TAC  (TAUT `((b ==> c ) /\ a ) ==> ((a ==> b) ==> c  )`);
  CONJ_TAC;
  DISCH_ALL_TAC;
  TYPEL_THEN [`a`;`b`] ((USE 6 o SPECL));
  USE 6 (REWRITE_RULE[ARITH_RULE `~(a <. a)`]);
  ASM_CASES_TAC `a <=. b`;
  REWR 6;
  TYPE_THEN `{x | a <=. x /\ x <=. b} = EMPTY ` SUBGOAL_TAC;
  IMATCH_MP_TAC  EQ_EXT;
  REWRITE_TAC[IN_ELIM_THM';EMPTY];
  GEN_TAC;
  UND 7;
  REAL_ARITH_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  REWRITE_TAC[EMPTY_SUBSET];
  CONJ_TAC;
  DISCH_ALL_TAC;
  UND 8;
  UND 9;
  (* c1 *)
  USE 4 (REWRITE_RULE[EQ_EMPTY;INTER;IN;IN_ELIM_THM' ]);
  TYPE_THEN `b'` (USE 4 o SPEC);
  TYPE_THEN `{x | a' <=. x /\ x <=. b' } b'` SUBGOAL_TAC;
  ASM_REWRITE_TAC[IN_ELIM_THM'];
  REAL_ARITH_TAC;
  DISCH_TAC;
  TYPE_THEN `{x | b' <=. x /\ x <=. c  } b'` SUBGOAL_TAC;
  ASM_REWRITE_TAC[IN_ELIM_THM'];
  REAL_ARITH_TAC;
  DISCH_TAC;
  TYPE_THEN `{x | a' <=. x /\ x <=. b' } UNION {x | b' <=. x /\ x <= c  } = { x | a' <=. x /\ x <=. c }` SUBGOAL_TAC;
  REWRITE_TAC[UNION;IN;IN_ELIM_THM'];
  IMATCH_MP_TAC  EQ_EXT ;
  GEN_TAC;
  REWRITE_TAC[IN_ELIM_THM'];
  UND 6;
  UND 7;
  REAL_ARITH_TAC;
  DISCH_TAC;
  (* cr 1*)
  REPEAT (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)) THEN ASM_REWRITE_TAC[] THEN (TRY (GEN_MESON_TAC 0 7 1[REAL_ARITH `(b < b' /\ b' <=. c ==> b <. c ) /\ (a' <=. b' /\ b' <. a ==> a' <. a)`]));
  IMATCH_MP_TAC  (TAUT `c  ==> (a \/ b \/ c \/ d)`);
  UND 10;
  DISCH_THEN (fun t-> REWRITE_TAC [GSYM t]);
  ASM_REWRITE_TAC[union_subset];
  (* ASM_MESON_TAC[SUBSET;IN]; should have worked *)
  PROOF_BY_CONTR_TAC;
  UND 11;
  UND 12;
  UND 9;
  UND 8;
  UND 4;
  REWRITE_TAC[SUBSET;IN];
  TYPE_THEN `R ={x | a' <=. x /\ x <=. b'}` ABBREV_TAC;
  TYPE_THEN `S = {x | b' <=. x /\ x <=. c}` ABBREV_TAC;
  MESON_TAC[]; (* ok now it works *)
  PROOF_BY_CONTR_TAC;
  UND 11;
  UND 12;
  UND 9;
  UND 8;
  UND 4;
  REWRITE_TAC[SUBSET;IN];
  TYPE_THEN `R ={x | a' <=. x /\ x <=. b'}` ABBREV_TAC;
  TYPE_THEN `S = {x | b' <=. x /\ x <=. c}` ABBREV_TAC;
  MESON_TAC[]; (* ok now it works *)
  IMATCH_MP_TAC  (TAUT `d  ==> (a \/ b \/ c \/ d)`);
  UND 10;
  DISCH_THEN (fun t-> REWRITE_TAC [GSYM t]);
  ASM_REWRITE_TAC[union_subset];
  (* cr 2*)
  DISCH_ALL_TAC;
  ASM_CASES_TAC `x <. a`;
  TYPE_THEN `&.1` EXISTS_TAC;
  REDUCE_TAC;
  DISCH_ALL_TAC;
  DISJ1_TAC ;
  UND 7;
  UND 6;
  REAL_ARITH_TAC;
  ASM_CASES_TAC `b <. x`;
  TYPE_THEN `&.1` EXISTS_TAC;
  REDUCE_TAC;
  DISCH_ALL_TAC;
  DISJ2_TAC;
  DISJ1_TAC;
  UND 9;
  UND 7;
  REAL_ARITH_TAC;
  TYPE_THEN ` (A UNION B) x` SUBGOAL_TAC;
  USE 5 (REWRITE_RULE[SUBSET;IN]);
  UND 5;
  DISCH_THEN (IMATCH_MP_TAC );
   REWRITE_TAC[IN_ELIM_THM'];
  UND 7;
  UND 6;
  REAL_ARITH_TAC;
  DISCH_TAC;
  (* cr3 *)
  TYPEL_THEN [`UNIV:real -> bool`;`d_real`] (fun t-> (ASSUME_TAC (ISPECL t open_ball_nbd)));  (* --//-- *)
  USE 8 (REWRITE_RULE[REWRITE_RULE[IN] IN_UNION]);
  TYPE_THEN `A x` ASM_CASES_TAC; (*   *)
  TYPE_THEN `A` (USE 9 o SPEC);
  TYPE_THEN `x` (USE 9 o SPEC);  (* --//-- *)
  CHO 9;
  REWR 9;
  USE 9 (REWRITE_RULE[open_ball;d_real;UNIV ]);
  TYPE_THEN `e` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  IMATCH_MP_TAC  (TAUT `C ==> (a \/ b \/ C\/ d)`);
  AND 9;
  UND 9;
  TYPE_THEN `{x | a' <=. x /\ x <=. b'} SUBSET {y | abs (x - y) <. e}` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM'];
  GEN_TAC;
  UND 11;
  UND 12;
  UND 13;
  REAL_ARITH_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM' ];
  MESON_TAC[];
  REWR 8;
  TYPE_THEN `B` (USE 9 o SPEC);
  TYPE_THEN `x` (USE 9 o SPEC);  (* --//-- *)
  CHO 9;
  REWR 9;
  USE 9 (REWRITE_RULE[open_ball;d_real;UNIV ]);
  TYPE_THEN `e` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  IMATCH_MP_TAC  (TAUT `d ==> (a \/ b \/ C\/ d)`);
  AND 9;
  UND 9;
  TYPE_THEN `{x | a' <=. x /\ x <=. b'} SUBSET {y | abs (x - y) <. e}` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM'];
  GEN_TAC;
  UND 11;
  UND 12;
  UND 13;
  REAL_ARITH_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM' ];
  MESON_TAC[];
  ]);;
  (* }}} *)

let connect_image = prove_by_refinement(
  `!f U V Z. (continuous (f:A->B) U V) /\
    (IMAGE f Z SUBSET (UNIONS V)) /\ (connected U Z) ==>
    (connected V (IMAGE f Z))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:8405:4:connect_image:0", {miz|!(f:A->B) (U:(A->bool)->bool) (V:(B->bool)->bool) 
    (Z:A->bool).
    (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
    (f:A->B)
    (U:(A->bool)->bool)
    (V:(B->bool)->bool) /\
    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) /\
    (euclid'connected:((A->bool)->bool)->(A->bool)->bool)
    (U:(A->bool)->bool)
    (Z:A->bool)
    ==> (euclid'connected:((B->bool)->bool)->(B->bool)->bool)
        (V:(B->bool)->bool)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool)) [1]
proof
  !(U:(A->bool)->bool) (V:(B->bool)->bool) 
      (f:A->B) (Z:A->bool).
      (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
      (f:A->B)
      (U:(A->bool)->bool)
      (V:(B->bool)->bool)
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool)
      ==> (Z:A->bool) SUBSET
          (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool)
      ==> (!(A:A->bool) (B:A->bool).
               (U:(A->bool)->bool) (A:A->bool) /\
               (U:(A->bool)->bool) (B:A->bool) /\
               (A:A->bool) INTER (B:A->bool) = {} /\
               (Z:A->bool) SUBSET (A:A->bool) UNION (B:A->bool)
               ==> (Z:A->bool) SUBSET (A:A->bool) \/
                   (Z:A->bool) SUBSET (B:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) /\
          (!(A:B->bool) (B:B->bool).
               (V:(B->bool)->bool) (A:B->bool) /\
               (V:(B->bool)->bool) (B:B->bool) /\
               (A:B->bool) INTER (B:B->bool) = {} /\
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
               (A:B->bool) UNION (B:B->bool)
               ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (Z:A->bool) SUBSET
                   (A:B->bool) \/
                   (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (Z:A->bool) SUBSET
                   (B:B->bool)) [2]
  proof
    let U be (A->bool)->bool;
    let V be (B->bool)->bool;
    let f be A->B;
    let Z be A->bool;
    assume (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
           (f:A->B)
           (U:(A->bool)->bool)
           (V:(B->bool)->bool) [3];
    assume (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
           (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) [4];
    assume (Z:A->bool) SUBSET
           (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) [5];
    assume !(A:A->bool) (B:A->bool).
               (U:(A->bool)->bool) (A:A->bool) /\
               (U:(A->bool)->bool) (B:A->bool) /\
               (A:A->bool) INTER (B:A->bool) = {} /\
               (Z:A->bool) SUBSET (A:A->bool) UNION (B:A->bool)
               ==> (Z:A->bool) SUBSET (A:A->bool) \/
                   (Z:A->bool) SUBSET (B:A->bool) [6];
    !(A:B->bool) (B:B->bool).
        (V:(B->bool)->bool) (A:B->bool)
        ==> (V:(B->bool)->bool) (B:B->bool)
        ==> (A:B->bool) INTER (B:B->bool) = {}
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (A:B->bool) UNION (B:B->bool)
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (A:B->bool) \/
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (B:B->bool) [7]
    proof
      let A B be B->bool;
      assume (V:(B->bool)->bool) (A:B->bool) [8];
      assume (V:(B->bool)->bool) (B:B->bool) [9];
      assume (A:B->bool) INTER (B:B->bool) = {} [10];
      assume (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
             (A:B->bool) UNION (B:B->bool) [11];
      (!(v:B->bool).
           (V:(B->bool)->bool) (v:B->bool)
           ==> (U:(A->bool)->bool)
               ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (U:(A->bool)->bool))
                (f:A->B)
               (v:B->bool)))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (A:B->bool) \/
          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (B:B->bool) [12]
      proof
        assume !(v:B->bool).
                   (V:(B->bool)->bool) (v:B->bool)
                   ==> (U:(A->bool)->bool)
                       ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                        ((UNIONS:((A->bool)->bool)->A->bool)
                        (U:(A->bool)->bool))
                        (f:A->B)
                       (v:B->bool)) [13];
        ((V:(B->bool)->bool) (A:B->bool)
         ==> (U:(A->bool)->bool)
             ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
              ((UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool))
              (f:A->B)
             (A:B->bool)))
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (A:B->bool) \/
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (B:B->bool) [14]
        proof
          assume (V:(B->bool)->bool) (A:B->bool)
                 ==> (U:(A->bool)->bool)
                     ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      (U:(A->bool)->bool))
                      (f:A->B)
                     (A:B->bool)) [15];
          ((V:(B->bool)->bool) (B:B->bool)
           ==> (U:(A->bool)->bool)
               ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (U:(A->bool)->bool))
                (f:A->B)
               (B:B->bool)))
          ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
              (A:B->bool) \/
              (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
              (B:B->bool) [16]
          proof
            assume (V:(B->bool)->bool) (B:B->bool)
                   ==> (U:(A->bool)->bool)
                       ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                        ((UNIONS:((A->bool)->bool)->A->bool)
                        (U:(A->bool)->bool))
                        (f:A->B)
                       (B:B->bool)) [17];
            (!(B:A->bool).
                 (U:(A->bool)->bool)
                 ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                 (A:B->bool)) /\
                 (U:(A->bool)->bool) (B:A->bool) /\
                 (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 (U:(A->bool)->bool))
                 (f:A->B)
                 (A:B->bool) INTER
                 (B:A->bool) =
                 {} /\
                 (Z:A->bool) SUBSET
                 (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                 ((UNIONS:((A->bool)->bool)->A->bool)
                 (U:(A->bool)->bool))
                 (f:A->B)
                 (A:B->bool) UNION
                 (B:A->bool)
                 ==> (Z:A->bool) SUBSET
                     (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     ((UNIONS:((A->bool)->bool)->A->bool)
                     (U:(A->bool)->bool))
                     (f:A->B)
                     (A:B->bool) \/
                     (Z:A->bool) SUBSET (B:A->bool))
            ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
                (A:B->bool) \/
                (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
                (B:B->bool) [18]
            proof
              assume !(B:A->bool).
                         (U:(A->bool)->bool)
                         ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          (U:(A->bool)->bool))
                          (f:A->B)
                         (A:B->bool)) /\
                         (U:(A->bool)->bool) (B:A->bool) /\
                         (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                         ((UNIONS:((A->bool)->bool)->A->bool)
                         (U:(A->bool)->bool))
                         (f:A->B)
                         (A:B->bool) INTER
                         (B:A->bool) =
                         {} /\
                         (Z:A->bool) SUBSET
                         (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                         ((UNIONS:((A->bool)->bool)->A->bool)
                         (U:(A->bool)->bool))
                         (f:A->B)
                         (A:B->bool) UNION
                         (B:A->bool)
                         ==> (Z:A->bool) SUBSET
                             (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                             ((UNIONS:((A->bool)->bool)->A->bool)
                             (U:(A->bool)->bool))
                             (f:A->B)
                             (A:B->bool) \/
                             (Z:A->bool) SUBSET (B:A->bool) [19];
              ((U:(A->bool)->bool)
               ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (U:(A->bool)->bool))
                (f:A->B)
               (A:B->bool)) /\
               (U:(A->bool)->bool)
               ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                ((UNIONS:((A->bool)->bool)->A->bool)
                (U:(A->bool)->bool))
                (f:A->B)
               (B:B->bool)) /\
               (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
               (A:B->bool) INTER
               (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
               (B:B->bool) =
               {} /\
               (Z:A->bool) SUBSET
               (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
               (A:B->bool) UNION
               (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
               ((UNIONS:((A->bool)->bool)->A->bool)
               (U:(A->bool)->bool))
               (f:A->B)
               (B:B->bool)
               ==> (Z:A->bool) SUBSET
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (A:B->bool) \/
                   (Z:A->bool) SUBSET
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (B:B->bool))
              ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (Z:A->bool) SUBSET
                  (A:B->bool) \/
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (Z:A->bool) SUBSET
                  (B:B->bool) [20]
              proof
                assume (U:(A->bool)->bool)
                       ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                        ((UNIONS:((A->bool)->bool)->A->bool)
                        (U:(A->bool)->bool))
                        (f:A->B)
                       (A:B->bool)) /\
                       (U:(A->bool)->bool)
                       ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                        ((UNIONS:((A->bool)->bool)->A->bool)
                        (U:(A->bool)->bool))
                        (f:A->B)
                       (B:B->bool)) /\
                       (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                       (A:B->bool) INTER
                       (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                       (B:B->bool) =
                       {} /\
                       (Z:A->bool) SUBSET
                       (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                       (A:B->bool) UNION
                       (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool))
                       (f:A->B)
                       (B:B->bool)
                       ==> (Z:A->bool) SUBSET
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (A:B->bool) \/
                           (Z:A->bool) SUBSET
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (B:B->bool) [21];
                (!(f:A->B) (X:A->bool).
                     (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     (X:A->bool)
                     (f:A->B)
                     (A:B->bool) INTER
                     (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                     (X:A->bool)
                     (f:A->B)
                     (B:B->bool) =
                     {})
                ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                    (Z:A->bool) SUBSET
                    (A:B->bool) \/
                    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                    (Z:A->bool) SUBSET
                    (B:B->bool) [22]
                proof
                  assume !(f:A->B) (X:A->bool).
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           (X:A->bool)
                           (f:A->B)
                           (A:B->bool) INTER
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           (X:A->bool)
                           (f:A->B)
                           (B:B->bool) =
                           {} [23];
                  (Z:A->bool) SUBSET
                  (UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool) /\
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (Z:A->bool) SUBSET
                  (A:B->bool) UNION (B:B->bool) [24]
                    by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"; "Z-6"] (ASM_REWRITE_TAC []),5,4,11,9,8,15,17,21,23;
                  (Z:A->bool) SUBSET
                  (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                  (A:B->bool) UNION
                  (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                  (B:B->bool) [25]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"; "Z-6"] 1 (REWRITE_TAC [preimage_union]),5,4,11,9,8,15,17,21,23,24;
                  ((U:(A->bool)->bool)
                   ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool))
                    (f:A->B)
                   (A:B->bool)) /\
                   (U:(A->bool)->bool)
                   ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool))
                    (f:A->B)
                   (B:B->bool)) /\
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (A:B->bool) INTER
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (B:B->bool) =
                   {} /\
                   (Z:A->bool) SUBSET
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (A:B->bool) UNION
                   (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                   ((UNIONS:((A->bool)->bool)->A->bool)
                   (U:(A->bool)->bool))
                   (f:A->B)
                   (B:B->bool)
                   ==> (Z:A->bool) SUBSET
                       (UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool) /\
                       (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (Z:A->bool) SUBSET
                       (A:B->bool) \/
                       (Z:A->bool) SUBSET
                       (UNIONS:((A->bool)->bool)->A->bool)
                       (U:(A->bool)->bool) /\
                       (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                       (Z:A->bool) SUBSET
                       (B:B->bool))
                  ==> (Z:A->bool) SUBSET
                      (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      (U:(A->bool)->bool))
                      (f:A->B)
                      (A:B->bool) UNION
                      (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      (U:(A->bool)->bool))
                      (f:A->B)
                      (B:B->bool)
                  ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (Z:A->bool) SUBSET
                      (A:B->bool) \/
                      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (Z:A->bool) SUBSET
                      (B:B->bool) [26]
                  proof
                    assume (U:(A->bool)->bool)
                           ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                            ((UNIONS:((A->bool)->bool)->A->bool)
                            (U:(A->bool)->bool))
                            (f:A->B)
                           (A:B->bool)) /\
                           (U:(A->bool)->bool)
                           ((preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                            ((UNIONS:((A->bool)->bool)->A->bool)
                            (U:(A->bool)->bool))
                            (f:A->B)
                           (B:B->bool)) /\
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (A:B->bool) INTER
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (B:B->bool) =
                           {} /\
                           (Z:A->bool) SUBSET
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (A:B->bool) UNION
                           (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           (U:(A->bool)->bool))
                           (f:A->B)
                           (B:B->bool)
                           ==> (Z:A->bool) SUBSET
                               (UNIONS:((A->bool)->bool)->A->bool)
                               (U:(A->bool)->bool) /\
                               (IMAGE:(A->B)->(A->bool)->B->bool)
                               (f:A->B)
                               (Z:A->bool) SUBSET
                               (A:B->bool) \/
                               (Z:A->bool) SUBSET
                               (UNIONS:((A->bool)->bool)->A->bool)
                               (U:(A->bool)->bool) /\
                               (IMAGE:(A->B)->(A->bool)->B->bool)
                               (f:A->B)
                               (Z:A->bool) SUBSET
                               (B:B->bool) [27];
                    (Z:A->bool) SUBSET
                    (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool))
                    (f:A->B)
                    (A:B->bool) UNION
                    (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    (U:(A->bool)->bool))
                    (f:A->B)
                    (B:B->bool)
                    ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (Z:A->bool) SUBSET
                        (A:B->bool) \/
                        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                        (Z:A->bool) SUBSET
                        (B:B->bool) [28]
                      by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-6"; "Z-3"] (ASM_MESON_TAC []),5,4,11,9,8,15,17,23,27;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-6"; ""] 1 (!EVERY_STEP_TAC),5,4,11,9,8,15,17,23,27,28;
                  (Z:A->bool) SUBSET
                  (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                  (A:B->bool) UNION
                  (preimage:(A->bool)->(A->B)->(B->bool)->A->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  (U:(A->bool)->bool))
                  (f:A->B)
                  (B:B->bool)
                  ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (Z:A->bool) SUBSET
                      (A:B->bool) \/
                      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                      (Z:A->bool) SUBSET
                      (B:B->bool) [29]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"; "Z-6"] 1 (USE 3 (REWRITE_RULE [subset_preimage])),5,4,11,9,8,15,17,21,23,26;
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (Z:A->bool) SUBSET
                  (A:B->bool) \/
                  (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                  (Z:A->bool) SUBSET
                  (B:B->bool) [30] by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"; "Z-6"] 2 (TYPE_THEN
  (parse_term
     "Z SUBSET preimage (UNIONS U) f A UNION preimage (UNIONS U) f B")
  SUBGOAL_TAC),5,4,11,9,8,15,17,21,23,25,29;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),5,4,11,9,8,15,17,21,23,30;
                (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
                (A:B->bool) \/
                (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
                (B:B->bool) [31]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"] 1 (USE 6 (MATCH_MP preimage_disjoint)),5,4,11,10,9,8,15,17,21,22;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,11,10,9,8,15,17,21,31;
              (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
              (A:B->bool) \/
              (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
              (B:B->bool) [32]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; "Z-3"] 1 (TYPE_THEN (parse_term "(preimage (UNIONS U) f B)") ((o) (USE 3) SPEC)),5,4,11,10,9,8,15,17,19,20;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,11,10,9,8,15,17,19,32;
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (A:B->bool) \/
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (B:B->bool) [33]
              by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; "Z-0"] 1 (TYPE_THEN (parse_term "(preimage (UNIONS U) f A)") ((o) (USE 3) SPEC)),6,5,4,11,10,9,8,15,17,18;
          qed
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-8"; ""] 1 (!EVERY_STEP_TAC),6,5,4,11,10,9,8,15,17,33;
          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (A:B->bool) \/
          (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (B:B->bool) [34]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-0"; "Z-8"] 1 (TYPE_THEN (parse_term "B") ((o) (USE 0) SPEC)),6,5,4,11,10,9,8,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),6,5,4,11,10,9,8,13,15,34;
        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
        (A:B->bool) \/
        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
        (B:B->bool) [35]
          by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-0"] 1 (TYPE_THEN (parse_term "A") ((o) (WITH 0) SPEC)),6,5,4,11,10,9,8,13,14;
      qed
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; ""] 1 (!EVERY_STEP_TAC),6,5,4,11,10,9,8,13,35;
      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
      (A:B->bool) \/
      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
      (B:B->bool) [36]
        by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-4"] 1 (USE 0 (REWRITE_RULE [continuous; IN])),6,5,4,3,11,10,9,8,12;
    qed
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-4"] 1 (!EVERY_STEP_TAC),6,5,4,3,11,10,9,8,36;
    !(A:B->bool) (B:B->bool).
        (V:(B->bool)->bool) (A:B->bool) /\
        (V:(B->bool)->bool) (B:B->bool) /\
        (A:B->bool) INTER (B:B->bool) = {} /\
        (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
        (A:B->bool) UNION (B:B->bool)
        ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (A:B->bool) \/
            (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
            (B:B->bool) [37]
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (DISCH_ALL_TAC),6,5,4,3,7;
    (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
    (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) /\
    (!(A:B->bool) (B:B->bool).
         (V:(B->bool)->bool) (A:B->bool) /\
         (V:(B->bool)->bool) (B:B->bool) /\
         (A:B->bool) INTER (B:B->bool) = {} /\
         (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
         (A:B->bool) UNION (B:B->bool)
         ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
             (A:B->bool) \/
             (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
             (B:B->bool)) [38]
      by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASM_REWRITE_TAC []),6,5,4,3,37;
  qed
    by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),6,5,4,3,38;
  !(f:A->B) (U:(A->bool)->bool) (V:(B->bool)->bool) 
      (Z:A->bool).
      (euclid'continuous:(A->B)->((A->bool)->bool)->((B->bool)->bool)->bool)
      (f:A->B)
      (U:(A->bool)->bool)
      (V:(B->bool)->bool) /\
      (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
      (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) /\
      (Z:A->bool) SUBSET
      (UNIONS:((A->bool)->bool)->A->bool) (U:(A->bool)->bool) /\
      (!(A:A->bool) (B:A->bool).
           (U:(A->bool)->bool) (A:A->bool) /\
           (U:(A->bool)->bool) (B:A->bool) /\
           (A:A->bool) INTER (B:A->bool) = {} /\
           (Z:A->bool) SUBSET (A:A->bool) UNION (B:A->bool)
           ==> (Z:A->bool) SUBSET (A:A->bool) \/
               (Z:A->bool) SUBSET (B:A->bool))
      ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
          (UNIONS:((B->bool)->bool)->B->bool) (V:(B->bool)->bool) /\
          (!(A:B->bool) (B:B->bool).
               (V:(B->bool)->bool) (A:B->bool) /\
               (V:(B->bool)->bool) (B:B->bool) /\
               (A:B->bool) INTER (B:B->bool) = {} /\
               (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (Z:A->bool) SUBSET
               (A:B->bool) UNION (B:B->bool)
               ==> (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (Z:A->bool) SUBSET
                   (A:B->bool) \/
                   (IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B)
                   (Z:A->bool) SUBSET
                   (B:B->bool)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [connected]),39;
|miz}))]);;

  (* }}} *)

let path = euclid_def `path U x y <=>
  (?f a b. (continuous f (top_of_metric(UNIV,d_real )) U ) /\
    (f a = (x:A)) /\ (f b = y))`;;

(**** Old proof modified by JRH to avoid use of GSPEC

let const_continuous = prove_by_refinement(
  `!U V y. (topology_ U)  ==>
    (continuous (\ (x:A). (y:B)) U V)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[continuous];
  DISCH_ALL_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  REWRITE_TAC[preimage;IN ];
  TYPE_THEN `v y` ASM_CASES_TAC ;
  ASM_REWRITE_TAC[IN_ELIM_THM;GSPEC  ];
  USE 0 (MATCH_MP top_univ);
  TYPE_THEN`t = UNIONS U`  ABBREV_TAC;
  UND 0;
  REWRITE_TAC[ETA_AX];
  ASM_REWRITE_TAC[GSPEC ];
  USE 0 (MATCH_MP open_EMPTY);
  USE 0 (REWRITE_RULE[open_DEF ;EMPTY]);
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

****)

let const_continuous = prove_by_refinement(
  `!U V y. (topology_ U)  ==>
    (continuous (\ (x:A). (y:B)) U V)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[continuous];
  DISCH_ALL_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  REWRITE_TAC[preimage;IN ];
  TYPE_THEN `v y` ASM_CASES_TAC ;
  ASM_REWRITE_TAC[IN_ELIM_THM];
  USE 0 (MATCH_MP top_univ);
  TYPE_THEN`t = UNIONS U`  ABBREV_TAC;
  UND 0;
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`);
  AP_TERM_TAC;
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN];
  USE 0 (MATCH_MP open_EMPTY);
  USE 0 (REWRITE_RULE[open_DEF ;EMPTY]);
  ASM_REWRITE_TAC[];
  SUBGOAL_THEN `{x:A | F} = \x. F` SUBST1_TAC;
  REWRITE_TAC[EXTENSION; IN; IN_ELIM_THM];
  ASM_REWRITE_TAC[]
  ]);;
  (* }}} *)

let path_component = euclid_def `path_component U x y <=>
  (?f a b. (continuous f (top_of_metric(UNIV,d_real )) U ) /\ (a <. b) /\
    (f a = (x:A)) /\ (f b = y) /\
    (IMAGE f { t | a <=. t /\ t <=. b } SUBSET (UNIONS U)))`;;

let path_refl = prove_by_refinement(
  `!U x.  (UNIONS U x) ==> (path_component U x (x:A))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  ASSUME_TAC (top_of_metric_top );
  TYPEL_THEN [`UNIV:real ->bool`;`d_real`] (USE 1 o ISPECL);
  USE 1 (REWRITE_RULE[metric_real ]);
  USE 1 (MATCH_MP const_continuous);
  REWRITE_TAC[path_component];
  TYPE_THEN `(\ (t:real). x)` EXISTS_TAC;
  ASM_REWRITE_TAC[IMAGE;IN;];
  TYPE_THEN `&.0` EXISTS_TAC;
  TYPE_THEN `&.1` EXISTS_TAC;
  CONJ_TAC;
  REAL_ARITH_TAC;
  REWRITE_TAC[SUBSET;IN;IN_ELIM_THM'];
  ASM_MESON_TAC[];
  ]);;
  (* }}} *)


let path_symm = prove_by_refinement(
`!U x y . (path_component U x (y:A)) ==> (path_component U y (x:A))`,
  (* {{{ proof *)

  [
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  (CHO 0);
  (CHO 0);
  (CHO 0);
  TYPE_THEN `f o (--.)` EXISTS_TAC;
  TYPE_THEN `--. b` EXISTS_TAC;
  TYPE_THEN `--. a` EXISTS_TAC;
  CONJ_TAC;
  IMATCH_MP_TAC  continuous_comp;
  TYPE_THEN `(top_of_metric (UNIV,d_real))` EXISTS_TAC;
  REWRITE_TAC[neg_cont];
  SIMP_TAC[top_of_metric_top;  metric_real;  metric_euclidean;  metric_euclid;  metric_hausdorff;  GSYM top_of_metric_unions;  open_ball_open;];
  ASM_REWRITE_TAC[];
  REWRITE_TAC[UNIV;IN;SUBSET  ];
  CONJ_TAC ;
  AND 0;
  AND 0;
  UND 2;
  REAL_ARITH_TAC ;
  REWRITE_TAC[o_DEF ;];
  REDUCE_TAC ;
  ASM_REWRITE_TAC[];
  UND 0;
  REWRITE_TAC[IMAGE;IN;SUBSET;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  DISCH_ALL_TAC;
  CHO 5;
  USE 4 (CONV_RULE NAME_CONFLICT_CONV );
  TYPE_THEN `x'` (USE 4 o SPEC);
  UND 4;
  DISCH_THEN IMATCH_MP_TAC ;
  NAME_CONFLICT_TAC;
  TYPE_THEN `--. x''` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  UND 5;
  REAL_ARITH_TAC ;
  ]);;

  (* }}} *)

let path_symm_eq = prove_by_refinement(
`!U x y . (path_component U x (y:A)) <=> (path_component U y (x:A))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:8563:4:path_symm_eq:0", {miz|!(U:(A->bool)->bool) x y. (path_component U x y <=> path_component U y x) by MESON_TAC [path_symm];
|miz}))]);;
  (* }}} *)


let path_trans = prove_by_refinement(
  `!U x y (z:A). (path_component U x y) /\ (path_component U y z) ==>
  (path_component U x z)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  CHO 0;
  CHO 0;
  CHO 0;
  CHO 1;
  CHO 1;
  CHO 1;
  TYPE_THEN `joinf f (f' o ((+.) (a' -. b))) b` EXISTS_TAC;
  TYPE_THEN `a` EXISTS_TAC;
  TYPE_THEN `b' +. (b - a')` EXISTS_TAC;
  CONJ_TAC; (* start of continuity *)
  IMATCH_MP_TAC  joinf_cont;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  IMATCH_MP_TAC  continuous_comp;
  TYPE_THEN `(top_of_metric (UNIV,d_real))` EXISTS_TAC;
  ASM_REWRITE_TAC [top_of_metric_top;  metric_real;  metric_euclidean;  metric_euclid;  metric_hausdorff;  GSYM top_of_metric_unions;  open_ball_open;];
  REWRITE_TAC[add_cont];
  ASM_SIMP_TAC [top_of_metric_top;  metric_real;  metric_euclidean;  metric_euclid;  metric_hausdorff;  GSYM top_of_metric_unions;  open_ball_open;];
  REWRITE_TAC[SUBSET;UNIV;IN;IN_ELIM_THM'];
  REWRITE_TAC[o_DEF];
  REDUCE_TAC;
  ASM_REWRITE_TAC[]; (* end of continuity *)
  CONJ_TAC; (* start real ineq *)
  AND 1;
  AND 1;
  AND 0;
  AND 0;
  UND 5;
  UND 3;
  REAL_ARITH_TAC; (* end of real ineq *)
  CONJ_TAC;
  REWRITE_TAC[joinf;o_DEF];
  ASM_REWRITE_TAC[]; (* end of JOIN statement *)
  CONJ_TAC; (* next JOIN statement *)
  REWRITE_TAC[joinf;o_DEF];
  TYPE_THEN `~(b' +. b -. a' <. b)` SUBGOAL_TAC;
  TYPE_THEN `(a' <. b') /\ (a <. b)` SUBGOAL_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  TYPE_THEN ` a' -. b +. b' +. b -. a' = b'` SUBGOAL_TAC;
  REAL_ARITH_TAC ;
    DISCH_THEN (fun t-> REWRITE_TAC[t]);
  ASM_REWRITE_TAC[]; (* end of next joinf *)
  TYPE_THEN `(a <=. b) /\ (b <=. (b' + b - a'))` SUBGOAL_TAC; (* subreal *)
  TYPE_THEN `(a' <. b') /\ (a <. b)` SUBGOAL_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_TAC; (* end of subreal *)
  USE 2 (MATCH_MP union_closed_interval);
  UND 2;
  DISCH_THEN (fun t-> REWRITE_TAC[GSYM t]);
  REWRITE_TAC[IMAGE_UNION;union_subset];
  CONJ_TAC; (* start of FIRST interval *)
  TYPE_THEN `IMAGE (joinf f (f' o (+.) (a' -. b)) b) {t | a <=. t /\ t <. b} = IMAGE f {t | a <=. t /\ t <. b}` SUBGOAL_TAC;
  REWRITE_TAC[joinf;IMAGE;IN_IMAGE ];
  IMATCH_MP_TAC  EQ_EXT;
  X_GEN_TAC `t:A`;
  REWRITE_TAC[IN_ELIM_THM'];
  EQ_TAC;
  DISCH_ALL_TAC;
  CHO 2;
  UND 2;
  DISCH_ALL_TAC;
  REWR 4;
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  CHO 2;
  UND 2;
  DISCH_ALL_TAC;
 TYPE_THEN `x'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  DISCH_THEN (fun t-> REWRITE_TAC[t]); (* FIRST interval still *)
  TYPE_THEN `IMAGE f {t | a <=. t /\ t <. b} SUBSET IMAGE f {t | a <=. t /\ t <=. b} ` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE ;IN_ELIM_THM'];
  GEN_TAC;
  DISCH_THEN (CHOOSE_THEN MP_TAC);
  MESON_TAC[REAL_ARITH `a <. b ==> a<=. b`];
  KILL 1;
  UND 0;
  DISCH_ALL_TAC;
  JOIN 0 5;
  USE 0 (MATCH_MP SUBSET_TRANS );
  ASM_REWRITE_TAC[]; (* end of FIRST interval *)
  (* lc 1*)
  TYPE_THEN `IMAGE (joinf f (f' o (+.) (a' -. b)) b) {t | b <=. t /\ t <=. b' + b -. a'}  = IMAGE f' {t | a' <=. t /\ t <=. b'}` SUBGOAL_TAC;
  REWRITE_TAC[joinf;IMAGE;IN_IMAGE ];
  IMATCH_MP_TAC  EQ_EXT;
  REWRITE_TAC[IN_ELIM_THM'];
  NAME_CONFLICT_TAC ;
  X_GEN_TAC `t:A`;
  EQ_TAC;
  DISCH_ALL_TAC;
  CHO 2;
  UND 2;
  DISCH_ALL_TAC;
  TYPE_THEN `~(x' <. b)` SUBGOAL_TAC;
  UND 2;
  REAL_ARITH_TAC ;
  DISCH_TAC ;
  REWR 4;
  USE 4 (REWRITE_RULE[o_DEF]);
  TYPE_THEN `a' -. b +. x'` EXISTS_TAC; (* * *)
  ASM_REWRITE_TAC[];
  TYPE_THEN `(a' <. b') /\ (a <. b) /\ (b <=. x') /\ (x' <=. b' +. b -. a')` SUBGOAL_TAC;
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  CHO 2;
  UND 2;
  DISCH_ALL_TAC;
  TYPE_THEN `x' +. b -. a'` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  SUBCONJ_TAC;
  UND 2;
  UND 3;
  REAL_ARITH_TAC;
  DISCH_ALL_TAC;
  TYPE_THEN `~(x' +. b -. a' <. b)` SUBGOAL_TAC;
  UND 5;
  REAL_ARITH_TAC ;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  REWRITE_TAC[o_DEF];
  AP_TERM_TAC;
  REAL_ARITH_TAC ;
  DISCH_THEN (fun t -> REWRITE_TAC [t]);
  ASM_REWRITE_TAC[];
  ]);;

  (* }}} *)

let loc_path_conn = euclid_def `loc_path_conn U <=>
  !A x. (U A) /\ (A (x:A)) ==>
       (U (path_component (induced_top U A) x))`;;


let path_eq_conn = prove_by_refinement(
  `!U (x:A). (loc_path_conn U) /\ (topology_ U) ==>
    (path_component U x = component U x)`,
  (* {{{ proof *)

  [
  DISCH_ALL_TAC;
  MATCH_MP_TAC EQ_EXT;
  X_GEN_TAC `y:A`;
  EQ_TAC ;
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  CHO 2;
  CHO 2;
  CHO 2;
  UND 2 THEN DISCH_ALL_TAC;
  REWRITE_TAC[component_DEF];
  TYPE_THEN `IMAGE f {t | a <= t /\ t <= b}` EXISTS_TAC;
  CONJ_TAC;
  IMATCH_MP_TAC  connect_image ;
  NAME_CONFLICT_TAC;
  TYPE_THEN `(top_of_metric (UNIV,d_real))` EXISTS_TAC ;
  ASM_REWRITE_TAC[connect_real ];
  REWRITE_TAC[IMAGE;IN;IN_ELIM_THM' ];
  CONJ_TAC;
  TYPE_THEN `a` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  UND 3;
  REAL_ARITH_TAC ;
  TYPE_THEN `b` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  UND 3;
  REAL_ARITH_TAC;
  REWRITE_TAC[component_DEF];
  DISCH_ALL_TAC;
  CHO 2;
  UND 2 THEN DISCH_ALL_TAC;
  USE 2 (REWRITE_RULE[connected]);
  UND 2 THEN DISCH_ALL_TAC;
  TYPE_THEN `path_component U x` (USE 5 o SPEC);
  TYPE_THEN `A = path_component U x` ABBREV_TAC;
  TYPE_THEN `B = UNIONS (IMAGE (\z. (path_component U z)) (Z DIFF A))` ABBREV_TAC ;
  TYPE_THEN `B` (USE 5 o SPEC);
  TYPE_THEN `U A /\ U B /\ (A INTER B = {}) /\ Z SUBSET A UNION B` SUBGOAL_TAC;
  WITH  0 (REWRITE_RULE[loc_path_conn]);
  TYPE_THEN `(UNIONS U)` (USE 8 o SPEC);
  TYPE_THEN `x` (USE   8 o SPEC);
  UND 8;
  ASM_SIMP_TAC[induced_top_unions];
  ASM_SIMP_TAC[top_univ];
  TYPE_THEN `UNIONS U x` SUBGOAL_TAC;
  USE 2 (REWRITE_RULE[SUBSET;IN;]);
  ASM_MESON_TAC[];
  DISCH_ALL_TAC;
  REWR 8;
  ASM_REWRITE_TAC[];
  (* dd *)
  CONJ_TAC;
  EXPAND_TAC "B";
  WITH  1 (REWRITE_RULE[topology]);
  TYPEL_THEN [`EMPTY:A->bool`;`EMPTY:A->bool`;`(IMAGE (\z. path_component U z) (Z DIFF A))`] (USE 10 o ISPECL);
  UND 10 THEN DISCH_ALL_TAC;
  UND 12 THEN (DISCH_THEN IMATCH_MP_TAC );
  REWRITE_TAC[SUBSET;IN_IMAGE];
  REWRITE_TAC[IN];
  NAME_CONFLICT_TAC;
  DISCH_ALL_TAC;
  CHO 12;
  ASM_REWRITE_TAC[];
  USE 0 (REWRITE_RULE[loc_path_conn]);
  TYPE_THEN `(UNIONS U)` (USE 0 o SPEC);
  USE 0 (  CONV_RULE NAME_CONFLICT_CONV);
  TYPE_THEN `x''` (USE   0 o SPEC);
  UND 0;
  ASM_SIMP_TAC[induced_top_unions];
  DISCH_THEN MATCH_MP_TAC;
  ASM_SIMP_TAC[top_univ];
  AND 12;
  USE 2 (REWRITE_RULE[SUBSET;IN]);
  USE 0 (REWRITE_RULE[DIFF;IN;IN_ELIM_THM' ]);
  ASM_MESON_TAC[];
  CONJ_TAC;
  REWRITE_TAC[EQ_EMPTY];
  DISCH_ALL_TAC;
  USE 10 (REWRITE_RULE[INTER;IN;IN_ELIM_THM' ]);
  AND 10;
  UND 10;
  EXPAND_TAC "B";
  REWRITE_TAC[UNIONS;IN_IMAGE ;IN_ELIM_THM' ];
  REWRITE_TAC[IN];
  LEFT_TAC "u";
  DISCH_ALL_TAC;
  AND 10;
  CHO 12;
  AND 12;
  REWR 10;
  UND 11;
  EXPAND_TAC "A";
  USE 10 (ONCE_REWRITE_RULE [path_symm_eq]);
  DISCH_TAC;
  JOIN 11 10;
  USE 10 (MATCH_MP path_trans);
  REWR 10;
  UND 10;
  UND 12;
  REWRITE_TAC[DIFF;IN;IN_ELIM_THM'];
  MESON_TAC[];
  REWRITE_TAC[SUBSET;IN;UNION;IN_ELIM_THM'];
  DISCH_ALL_TAC;
  TYPE_THEN `A x'` ASM_CASES_TAC;
  ASM_REWRITE_TAC[];
  DISJ2_TAC ;
  EXPAND_TAC "B";
  REWRITE_TAC[UNIONS;IN_IMAGE;IN_ELIM_THM' ];
  REWRITE_TAC[IN];
  LEFT_TAC "x";
  LEFT_TAC "x";
  TYPE_THEN `x'` EXISTS_TAC;
  TYPE_THEN `path_component U x'` EXISTS_TAC;
  ASM_REWRITE_TAC[DIFF;IN;IN_ELIM_THM' ];
  IMATCH_MP_TAC  path_refl;
  USE 2 (REWRITE_RULE[SUBSET;IN]);
  ASM_MESON_TAC[];
  DISCH_TAC ;
  REWR 5;
  UND 5;
  DISCH_THEN DISJ_CASES_TAC ;
  USE 5 (REWRITE_RULE[SUBSET;IN ;]);
  ASM_MESON_TAC[];
  UND 8 THEN DISCH_ALL_TAC;
  USE 10 (REWRITE_RULE[EQ_EMPTY]);
  TYPE_THEN `x` (USE 10 o SPEC);
  USE 10 (REWRITE_RULE[INTER;IN;IN_ELIM_THM']);
  USE 5 (REWRITE_RULE[SUBSET;IN;IN_ELIM_THM']);
  TYPE_THEN `A x` SUBGOAL_TAC;
  EXPAND_TAC "A";
  IMATCH_MP_TAC  path_refl ;
  USE 2 (REWRITE_RULE[SUBSET;IN;IN_ELIM_THM']);
  ASM_MESON_TAC[];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)


let open_ball_star = prove_by_refinement(
  `!x r y t n. (open_ball(euclid n,d_euclid) x r y) /\
    (&.0 <=. t) /\ (t <=. &.1) ==>
   (open_ball(euclid n,d_euclid) x r ((t *# x + (&.1-t)*#y)))`,
  (* {{{ proof *)

  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:8861:4:open_ball_star:0", {miz|!(x:num->real) (r:real) (y:num->real) (t:real) (n:num).
    (euclid'open_ball:((num->real)->bool)#((num->real)->(num->real)->real)->(num->real)->real->(num->real)->bool)
    ((euclid'euclid:num->(num->real)->bool) (n:num),
     (euclid'd_euclid:(num->real)->(num->real)->real))
    (x:num->real)
    (r:real)
    (y:num->real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (t:real) /\
    (real_le:real->real->bool) (t:real) ((real_of_num:num->real)1)
    ==> (euclid'open_ball:((num->real)->bool)#((num->real)->(num->real)->real)->(num->real)->real->(num->real)->bool)
        ((euclid'euclid:num->(num->real)->bool) (n:num),
         (euclid'd_euclid:(num->real)->(num->real)->real))
        (x:num->real)
        (r:real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (y:num->real))) [1]
proof
  !(n:num) (x:num->real) (y:num->real) (t:real) (r:real).
      (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (y:num->real)
      ==> (real_lt:real->real->bool)
          ((euclid'd_euclid:(num->real)->(num->real)->real)
           (x:num->real)
          (y:num->real))
          (r:real)
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (t:real)
      ==> (real_le:real->real->bool) (t:real)
          ((real_of_num:num->real)1)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) /\
          (euclid'euclid:num->(num->real)->bool) (n:num)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
           (x:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          (y:num->real))) /\
          (real_lt:real->real->bool)
          ((euclid'd_euclid:(num->real)->(num->real)->real)
           (x:num->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
           (x:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          (y:num->real))))
          (r:real) [2]
  proof
    let n be num;
    let x y be num->real;
    let t r be real;
    assume (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) [3];
    assume (euclid'euclid:num->(num->real)->bool) (n:num) (y:num->real) [4];
    assume (real_lt:real->real->bool)
           ((euclid'd_euclid:(num->real)->(num->real)->real)
            (x:num->real)
           (y:num->real))
           (r:real) [5];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (t:real) [6];
    assume (real_le:real->real->bool) (t:real)
           ((real_of_num:num->real)1) [7];
    (!(x:num->real) (y:num->real) (z:num->real).
         (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) /\
         (euclid'euclid:num->(num->real)->bool) (n:num) (y:num->real) /\
         (euclid'euclid:num->(num->real)->bool) (n:num) (z:num->real)
         ==> (euclid'd_euclid:(num->real)->(num->real)->real)
             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
              (z:num->real)
             (x:num->real))
             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
              (z:num->real)
             (y:num->real)) =
             (euclid'd_euclid:(num->real)->(num->real)->real)
             (x:num->real)
             (y:num->real))
    ==> (real_lt:real->real->bool)
        ((euclid'd_euclid:(num->real)->(num->real)->real)
         ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
          (x:num->real))
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (t:real))
         (x:num->real)))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (y:num->real))))
        (r:real) [8]
    proof
      assume !(x:num->real) (y:num->real) (z:num->real).
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (x:num->real) /\
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (y:num->real) /\
               (euclid'euclid:num->(num->real)->bool) (n:num)
               (z:num->real)
               ==> (euclid'd_euclid:(num->real)->(num->real)->real)
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    (z:num->real)
                   (x:num->real))
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    (z:num->real)
                   (y:num->real)) =
                   (euclid'd_euclid:(num->real)->(num->real)->real)
                   (x:num->real)
                   (y:num->real) [9];
      ((euclid'euclid:num->(num->real)->bool) (n:num)
       ((euclid'euclid_scale:real->(num->real)->num->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (t:real))
       (x:num->real)) /\
       (euclid'euclid:num->(num->real)->bool) (n:num)
       ((euclid'euclid_scale:real->(num->real)->num->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (t:real))
       (y:num->real)) /\
       (euclid'euclid:num->(num->real)->bool) (n:num)
       ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
       (x:num->real))
       ==> (euclid'd_euclid:(num->real)->(num->real)->real)
           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (t:real)
            (x:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           (x:num->real)))
           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (t:real)
            (x:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           (y:num->real))) =
           (euclid'd_euclid:(num->real)->(num->real)->real)
           ((euclid'euclid_scale:real->(num->real)->num->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           (x:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           (y:num->real)))
      ==> (real_lt:real->real->bool)
          ((euclid'd_euclid:(num->real)->(num->real)->real)
           ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
            ((euclid'euclid_scale:real->(num->real)->num->real)
             (t:real)
            (x:num->real))
           ((euclid'euclid_scale:real->(num->real)->num->real)
            ((real_sub:real->real->real) ((real_of_num:num->real)1)
            (t:real))
           (x:num->real)))
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
           (x:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          (y:num->real))))
          (r:real) [10]
      proof
        assume (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_scale:real->(num->real)->num->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (t:real))
               (x:num->real)) /\
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_scale:real->(num->real)->num->real)
                ((real_sub:real->real->real) ((real_of_num:num->real)1)
                (t:real))
               (y:num->real)) /\
               (euclid'euclid:num->(num->real)->bool) (n:num)
               ((euclid'euclid_scale:real->(num->real)->num->real)
                (t:real)
               (x:num->real))
               ==> (euclid'd_euclid:(num->real)->(num->real)->real)
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    ((euclid'euclid_scale:real->(num->real)->num->real)
                     (t:real)
                    (x:num->real))
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (t:real))
                   (x:num->real)))
                   ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
                    ((euclid'euclid_scale:real->(num->real)->num->real)
                     (t:real)
                    (x:num->real))
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (t:real))
                   (y:num->real))) =
                   (euclid'd_euclid:(num->real)->(num->real)->real)
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (t:real))
                   (x:num->real))
                   ((euclid'euclid_scale:real->(num->real)->num->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                    (t:real))
                   (y:num->real)) [11];
        (euclid'd_euclid:(num->real)->(num->real)->real)
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (x:num->real)))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (y:num->real))) =
        (euclid'd_euclid:(num->real)->(num->real)->real)
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (y:num->real))
        ==> (real_lt:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (x:num->real))
            ((euclid'euclid_scale:real->(num->real)->num->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (t:real))
            (y:num->real)))
            (r:real) [12] by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC
  [norm_scale_vec;
  REAL_ARITH
    (parse_term "(&.0 <=. t) /\\ (t <=. (&.1)) ==> (||. (&.1 - t) <=. &.1)");
  REAL_ARITH (parse_term "(b <= a) ==> ((a < C) ==> (b < C))");
  GSYM REAL_MUL_LID;
  REAL_LE_RMUL;
  d_euclid_pos]),7,6,5,4,3;
        ((euclid'euclid:num->(num->real)->bool) (n:num)
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (t:real))
         (x:num->real)) /\
         (euclid'euclid:num->(num->real)->bool) (n:num)
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (t:real))
         (y:num->real)) /\
         (euclid'euclid:num->(num->real)->bool) (n:num)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
         ==> (euclid'd_euclid:(num->real)->(num->real)->real)
             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
              ((euclid'euclid_scale:real->(num->real)->num->real)
               (t:real)
              (x:num->real))
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (x:num->real)))
             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
              ((euclid'euclid_scale:real->(num->real)->num->real)
               (t:real)
              (x:num->real))
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (y:num->real))) =
             (euclid'd_euclid:(num->real)->(num->real)->real)
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (x:num->real))
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (y:num->real)))
        ==> (real_lt:real->real->bool)
            ((euclid'd_euclid:(num->real)->(num->real)->real)
             ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
              ((euclid'euclid_scale:real->(num->real)->num->real)
               (t:real)
              (x:num->real))
             ((euclid'euclid_scale:real->(num->real)->num->real)
              ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (t:real))
             (x:num->real)))
            ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
             ((euclid'euclid_scale:real->(num->real)->num->real)
              (t:real)
             (x:num->real))
            ((euclid'euclid_scale:real->(num->real)->num->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
             (t:real))
            (y:num->real))))
            (r:real) [13]
          by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASM_SIMP_TAC [euclid_scale_closure]),7,6,5,4,3,12;
        (real_lt:real->real->bool)
        ((euclid'd_euclid:(num->real)->(num->real)->real)
         ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
          ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
          (x:num->real))
         ((euclid'euclid_scale:real->(num->real)->num->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)1)
          (t:real))
         (x:num->real)))
        ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
         ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
         (x:num->real))
        ((euclid'euclid_scale:real->(num->real)->num->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)1)
         (t:real))
        (y:num->real))))
        (r:real) [14]
          by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"] 1 (UND 5),7,6,5,4,3,11,13;
      qed
        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),7,6,5,4,3,11,14;
      (real_lt:real->real->bool)
      ((euclid'd_euclid:(num->real)->(num->real)->real)
       ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
        ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
        (x:num->real))
       ((euclid'euclid_scale:real->(num->real)->num->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)1)
        (t:real))
       (x:num->real)))
      ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
       ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
       (x:num->real))
      ((euclid'euclid_scale:real->(num->real)->num->real)
       ((real_sub:real->real->real) ((real_of_num:num->real)1)
       (t:real))
      (y:num->real))))
      (r:real) [15] by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-5"] 1 (TYPEL_THEN
  [parse_term "(&.1 - t) *# x";
  parse_term "(&.1 - t)*# y";
  parse_term "t *# x"] ((o) (USE 5) ISPECL)),7,6,5,4,3,9,10;
    qed
      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),7,6,5,4,3,9,15;
    (real_lt:real->real->bool)
    ((euclid'd_euclid:(num->real)->(num->real)->real)
     ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
      ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
      (x:num->real))
     ((euclid'euclid_scale:real->(num->real)->num->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)1) (t:real))
     (x:num->real)))
    ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
     ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
     (x:num->real))
    ((euclid'euclid_scale:real->(num->real)->num->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1) (t:real))
    (y:num->real))))
    (r:real) [16]
      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASSUME_TAC (SPEC (parse_term "n:num") metric_translate_LEFT)),7,6,5,4,3,8;
    (real_lt:real->real->bool)
    ((euclid'd_euclid:(num->real)->(num->real)->real) (x:num->real)
    ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
     ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
     (x:num->real))
    ((euclid'euclid_scale:real->(num->real)->num->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1) (t:real))
    (y:num->real))))
    (r:real) [17]
      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM trivial_lin_combo]),7,6,5,4,3,16;
    (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) /\
    (euclid'euclid:num->(num->real)->bool) (n:num)
    ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
     ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
     (x:num->real))
    ((euclid'euclid_scale:real->(num->real)->num->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1) (t:real))
    (y:num->real))) /\
    (real_lt:real->real->bool)
    ((euclid'd_euclid:(num->real)->(num->real)->real) (x:num->real)
    ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
     ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
     (x:num->real))
    ((euclid'euclid_scale:real->(num->real)->num->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)1) (t:real))
    (y:num->real))))
    (r:real) [18]
      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (ASM_SIMP_TAC [euclid_scale_closure; euclid_add_closure]),7,6,5,4,3,17;
  qed
    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),7,6,5,4,3,18;
  !(x:num->real) (r:real) (y:num->real) (t:real) (n:num).
      ((euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) /\
       (euclid'euclid:num->(num->real)->bool) (n:num) (y:num->real) /\
       (real_lt:real->real->bool)
       ((euclid'd_euclid:(num->real)->(num->real)->real) (x:num->real)
       (y:num->real))
       (r:real)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0) (t:real) /\
      (real_le:real->real->bool) (t:real) ((real_of_num:num->real)1)
      ==> (euclid'euclid:num->(num->real)->bool) (n:num) (x:num->real) /\
          (euclid'euclid:num->(num->real)->bool) (n:num)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
           (x:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          (y:num->real))) /\
          (real_lt:real->real->bool)
          ((euclid'd_euclid:(num->real)->(num->real)->real)
           (x:num->real)
          ((euclid'euclid_plus:(num->real)->(num->real)->num->real)
           ((euclid'euclid_scale:real->(num->real)->num->real) (t:real)
           (x:num->real))
          ((euclid'euclid_scale:real->(num->real)->num->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)1)
           (t:real))
          (y:num->real))))
          (r:real) [19] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [open_ball; IN_ELIM_THM']),19;
|miz}))]);;

  (* }}} *)

let open_ball_path = prove_by_refinement(
  `!x r y n. (open_ball(euclid n,d_euclid) x r y) ==>
    (path_component
      (top_of_metric(open_ball(euclid n,d_euclid) x r,d_euclid)) y x)`,
  (* {{{ proof *)

  [
  REWRITE_TAC[path_component ;];
  DISCH_ALL_TAC;
  TYPE_THEN `(\t. (t *# x + (&.1 - t) *# y))` EXISTS_TAC;
  EXISTS_TAC `&.0`;
  EXISTS_TAC `&.1`;
  REDUCE_TAC;
  TYPE_THEN `top_of_metric (open_ball (euclid n,d_euclid) x r,d_euclid) = (induced_top(top_of_metric(euclid n,d_euclid)) (open_ball (euclid n,d_euclid) x r))` SUBGOAL_TAC;
  ASM_MESON_TAC[open_ball_subset;metric_euclid;top_of_metric_induced ];
  DISCH_TAC ;
  TYPE_THEN `euclid n x /\ euclid n y` SUBGOAL_TAC;
  USE 0 (REWRITE_RULE[open_ball;IN_ELIM_THM' ]);
  ASM_REWRITE_TAC[];
  DISCH_ALL_TAC;
  CONJ_TAC;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC continuous_induced;
  ASM_SIMP_TAC [top_of_metric_top;metric_euclid;open_ball_open];
  IMATCH_MP_TAC  continuous_lin_combo ;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  REWRITE_TAC[euclid_plus;euclid_scale];
  IMATCH_MP_TAC  EQ_EXT THEN BETA_TAC ;
  REDUCE_TAC;
  CONJ_TAC;
  REWRITE_TAC[euclid_plus;euclid_scale];
  IMATCH_MP_TAC  EQ_EXT THEN BETA_TAC ;
  REDUCE_TAC;
  REWRITE_TAC[SUBSET;IN_IMAGE;Q_ELIM_THM'' ];
  REWRITE_TAC[IN;IN_ELIM_THM'];
  TYPE_THEN `(UNIONS (top_of_metric (open_ball (euclid n,d_euclid) x r,d_euclid))) = (open_ball(euclid n,d_euclid) x r)` SUBGOAL_TAC;
  IMATCH_MP_TAC  (GSYM top_of_metric_unions);
  IMATCH_MP_TAC  metric_subspace;
  ASM_MESON_TAC[metric_euclid;open_ball_subset];
  DISCH_THEN (fun t->REWRITE_TAC[t]);
  ASM_MESON_TAC [open_ball_star];
  ]);;

  (* }}} *)

let path_domain = prove_by_refinement(
  `!U x (y:A). path_component U x y <=>
  (?f a b. (continuous f (top_of_metric(UNIV,d_real )) U ) /\ (a <. b) /\
    (f a = (x:A)) /\ (f b = y) /\
    (IMAGE f UNIV SUBSET (UNIONS U)))`,
  (* {{{ proof *)

  [
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  EQ_TAC;
  DISCH_TAC ;
  CHO 0;
  CHO 0;
  CHO 0;
  TYPE_THEN `joinf (\t. (f a)) (joinf f (\t. (f b)) b) a` EXISTS_TAC;
  TYPE_THEN `a` EXISTS_TAC;
  TYPE_THEN `b` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  IMATCH_MP_TAC  joinf_cont;
  ASM_SIMP_TAC[const_continuous;top_of_metric_top;metric_real];
  CONJ_TAC;
  IMATCH_MP_TAC  joinf_cont;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[const_continuous;top_of_metric_top;metric_real];
  REWRITE_TAC[joinf];
  ASM_REWRITE_TAC[];
  CONJ_TAC;
  ASM_REWRITE_TAC[joinf;REAL_ARITH `~(a<a)`];
  CONJ_TAC;
  UND 0;
  DISCH_ALL_TAC;
  USE 1 (MATCH_MP (REAL_ARITH `(a < b) ==> (~(b < a))`));
  ASM_REWRITE_TAC  [joinf;REAL_ARITH `~(b < b)`];
  REWRITE_TAC[SUBSET;IN_IMAGE;Q_ELIM_THM'';joinf   ];
  REWRITE_TAC[IN_UNIV];
  GEN_TAC;
  UND 0;
  DISCH_ALL_TAC;
  USE 4 (REWRITE_RULE[SUBSET;IN_IMAGE;Q_ELIM_THM'';]);
  USE 4 (REWRITE_RULE[IN;IN_ELIM_THM' ]);
  (* cc1 *)
  TYPE_THEN `a` (WITH 4 o SPEC);
  TYPE_THEN `b` (WITH  4 o SPEC);
  TYPE_THEN `x'` (USE 4 o SPEC);
  DISJ_CASES_TAC (REAL_ARITH `x' < a \/ (a <= x')`);
  ASM_REWRITE_TAC[IN];
  ASM_MESON_TAC[REAL_ARITH `(a <=a) /\ ((a < b) ==> (a <= b))`];
  DISJ_CASES_TAC (REAL_ARITH `x' < b \/ (b <= x')`);
  REWR 4;
  USE 7 (MATCH_MP (REAL_ARITH `a <= x' ==> (~(x' < a))`));
  ASM_REWRITE_TAC[IN ];
  ASM_MESON_TAC[REAL_ARITH `x' < b ==> x' <= b`];
  USE 7 (MATCH_MP (REAL_ARITH `a <= x' ==> (~(x' < a))`));
  ASM_REWRITE_TAC[];
  USE 8 (MATCH_MP (REAL_ARITH `b <= x' ==> ~(x' < b)`));
  ASM_REWRITE_TAC[IN];
  ASM_MESON_TAC[REAL_ARITH `b <=b /\ ((a < b) ==> (a <= b))`];
  DISCH_TAC ;
  CHO 0;
  CHO 0;
  CHO 0;
  TYPE_THEN `f` EXISTS_TAC;
  TYPE_THEN `a ` EXISTS_TAC;
  TYPE_THEN `b` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  UND 0;
  REWRITE_TAC[SUBSET;IN_IMAGE ;Q_ELIM_THM''];
  REWRITE_TAC[IN_UNIV];
  REWRITE_TAC[IN;IN_ELIM_THM'];
  ASM_MESON_TAC[];
  ]);;

  (* }}} *)

let path_component_subspace = prove_by_refinement(
  `!X Y d (y:A). ((Y SUBSET X) /\ (metric_space(X,d) /\ (Y y))) ==>
    ((path_component(top_of_metric(Y,d)) y) SUBSET
      (path_component(top_of_metric(X,d)) y))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:9003:4:path_component_subspace:0", {miz|!(X:A->bool) (Y:A->bool) (d:A->A->real) (y:A).
    (Y:A->bool) SUBSET (X:A->bool) /\
    (euclid'metric_space:(A->bool)#(A->A->real)->bool)
    ((X:A->bool),(d:A->A->real)) /\
    (Y:A->bool) (y:A)
    ==> (euclid'path_component:((A->bool)->bool)->A->A->bool)
        ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((Y:A->bool),(d:A->A->real)))
        (y:A) SUBSET
        (euclid'path_component:((A->bool)->bool)->A->A->bool)
        ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
        ((X:A->bool),(d:A->A->real)))
        (y:A) [1]
proof
  !(Y:A->bool) (X:A->bool) (d:A->A->real) (y:A).
      (Y:A->bool) SUBSET (X:A->bool)
      ==> (euclid'metric_space:(A->bool)#(A->A->real)->bool)
          ((X:A->bool),(d:A->A->real))
      ==> (Y:A->bool) (y:A)
      ==> (euclid'path_component:((A->bool)->bool)->A->A->bool)
          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
          ((Y:A->bool),(d:A->A->real)))
          (y:A) SUBSET
          (euclid'path_component:((A->bool)->bool)->A->A->bool)
          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
          ((X:A->bool),(d:A->A->real)))
          (y:A) [2]
  proof
    let Y X be A->bool;
    let d be A->A->real;
    let y be A;
    assume (Y:A->bool) SUBSET (X:A->bool) [3];
    assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
           ((X:A->bool),(d:A->A->real)) [4];
    assume (Y:A->bool) (y:A) [5];
    !(x:A).
        (?(f:real->A) (a:real) (b:real).
             (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
             (f:real->A)
             ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
             ((:real),(euclid'd_real:real->real->real)))
             ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
             ((Y:A->bool),(d:A->A->real))) /\
             (real_lt:real->real->bool) (a:real) (b:real) /\
             (f:real->A) (a:real) = (y:A) /\
             (f:real->A) (b:real) = (x:A) /\
             (!(x:A).
                  (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                  (:real)
                  (x:A)
                  ==> (UNIONS:((A->bool)->bool)->A->bool)
                      ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                      ((Y:A->bool),(d:A->A->real)))
                      (x:A)))
        ==> (?(f:real->A) (a:real) (b:real).
                 (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                 (f:real->A)
                 ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                 ((:real),(euclid'd_real:real->real->real)))
                 ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                 ((X:A->bool),(d:A->A->real))) /\
                 (real_lt:real->real->bool) (a:real) (b:real) /\
                 (f:real->A) (a:real) = (y:A) /\
                 (f:real->A) (b:real) = (x:A) /\
                 (!(x:A).
                      (IMAGE:(real->A)->(real->bool)->A->bool)
                      (f:real->A)
                      (:real)
                      (x:A)
                      ==> (UNIONS:((A->bool)->bool)->A->bool)
                          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                          ((X:A->bool),(d:A->A->real)))
                          (x:A))) [6]
    proof
      let x be A;
      assume ?(f:real->A) (a:real) (b:real).
                 (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                 (f:real->A)
                 ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                 ((:real),(euclid'd_real:real->real->real)))
                 ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                 ((Y:A->bool),(d:A->A->real))) /\
                 (real_lt:real->real->bool) (a:real) (b:real) /\
                 (f:real->A) (a:real) = (y:A) /\
                 (f:real->A) (b:real) = (x:A) /\
                 (!(x:A).
                      (IMAGE:(real->A)->(real->bool)->A->bool)
                      (f:real->A)
                      (:real)
                      (x:A)
                      ==> (UNIONS:((A->bool)->bool)->A->bool)
                          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                          ((Y:A->bool),(d:A->A->real)))
                          (x:A)) [7];
      !(f:real->A).
          (?(a:real) (b:real).
               (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
               (f:real->A)
               ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
               ((:real),(euclid'd_real:real->real->real)))
               ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
               ((Y:A->bool),(d:A->A->real))) /\
               (real_lt:real->real->bool) (a:real) (b:real) /\
               (f:real->A) (a:real) = (y:A) /\
               (f:real->A) (b:real) = (x:A) /\
               (!(x:A).
                    (IMAGE:(real->A)->(real->bool)->A->bool)
                    (f:real->A)
                    (:real)
                    (x:A)
                    ==> (UNIONS:((A->bool)->bool)->A->bool)
                        ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                        ((Y:A->bool),(d:A->A->real)))
                        (x:A)))
          ==> (?(f:real->A) (a:real) (b:real).
                   (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                   (f:real->A)
                   ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                   ((:real),(euclid'd_real:real->real->real)))
                   ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                   ((X:A->bool),(d:A->A->real))) /\
                   (real_lt:real->real->bool) (a:real) (b:real) /\
                   (f:real->A) (a:real) = (y:A) /\
                   (f:real->A) (b:real) = (x:A) /\
                   (!(x:A).
                        (IMAGE:(real->A)->(real->bool)->A->bool)
                        (f:real->A)
                        (:real)
                        (x:A)
                        ==> (UNIONS:((A->bool)->bool)->A->bool)
                            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                            ((X:A->bool),(d:A->A->real)))
                            (x:A))) [8]
      proof
        let f be real->A;
        assume ?(a:real) (b:real).
                   (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                   (f:real->A)
                   ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                   ((:real),(euclid'd_real:real->real->real)))
                   ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                   ((Y:A->bool),(d:A->A->real))) /\
                   (real_lt:real->real->bool) (a:real) (b:real) /\
                   (f:real->A) (a:real) = (y:A) /\
                   (f:real->A) (b:real) = (x:A) /\
                   (!(x:A).
                        (IMAGE:(real->A)->(real->bool)->A->bool)
                        (f:real->A)
                        (:real)
                        (x:A)
                        ==> (UNIONS:((A->bool)->bool)->A->bool)
                            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                            ((Y:A->bool),(d:A->A->real)))
                            (x:A)) [9];
        !(a:real).
            (?(b:real).
                 (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                 (f:real->A)
                 ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                 ((:real),(euclid'd_real:real->real->real)))
                 ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                 ((Y:A->bool),(d:A->A->real))) /\
                 (real_lt:real->real->bool) (a:real) (b:real) /\
                 (f:real->A) (a:real) = (y:A) /\
                 (f:real->A) (b:real) = (x:A) /\
                 (!(x:A).
                      (IMAGE:(real->A)->(real->bool)->A->bool)
                      (f:real->A)
                      (:real)
                      (x:A)
                      ==> (UNIONS:((A->bool)->bool)->A->bool)
                          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                          ((Y:A->bool),(d:A->A->real)))
                          (x:A)))
            ==> (?(f:real->A) (a:real) (b:real).
                     (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                     (f:real->A)
                     ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                     ((:real),(euclid'd_real:real->real->real)))
                     ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                     ((X:A->bool),(d:A->A->real))) /\
                     (real_lt:real->real->bool) (a:real) (b:real) /\
                     (f:real->A) (a:real) = (y:A) /\
                     (f:real->A) (b:real) = (x:A) /\
                     (!(x:A).
                          (IMAGE:(real->A)->(real->bool)->A->bool)
                          (f:real->A)
                          (:real)
                          (x:A)
                          ==> (UNIONS:((A->bool)->bool)->A->bool)
                              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                              ((X:A->bool),(d:A->A->real)))
                              (x:A))) [10]
        proof
          let a be real;
          assume ?(b:real).
                     (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                     (f:real->A)
                     ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                     ((:real),(euclid'd_real:real->real->real)))
                     ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                     ((Y:A->bool),(d:A->A->real))) /\
                     (real_lt:real->real->bool) (a:real) (b:real) /\
                     (f:real->A) (a:real) = (y:A) /\
                     (f:real->A) (b:real) = (x:A) /\
                     (!(x:A).
                          (IMAGE:(real->A)->(real->bool)->A->bool)
                          (f:real->A)
                          (:real)
                          (x:A)
                          ==> (UNIONS:((A->bool)->bool)->A->bool)
                              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                              ((Y:A->bool),(d:A->A->real)))
                              (x:A)) [11];
          !(b:real).
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((Y:A->bool),(d:A->A->real))) /\
              (real_lt:real->real->bool) (a:real) (b:real) /\
              (f:real->A) (a:real) = (y:A) /\
              (f:real->A) (b:real) = (x:A) /\
              (!(x:A).
                   (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                   (:real)
                   (x:A)
                   ==> (UNIONS:((A->bool)->bool)->A->bool)
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((Y:A->bool),(d:A->A->real)))
                       (x:A))
              ==> (?(f:real->A) (a:real) (b:real).
                       (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                       (f:real->A)
                       ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                       ((:real),(euclid'd_real:real->real->real)))
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((X:A->bool),(d:A->A->real))) /\
                       (real_lt:real->real->bool) (a:real) (b:real) /\
                       (f:real->A) (a:real) = (y:A) /\
                       (f:real->A) (b:real) = (x:A) /\
                       (!(x:A).
                            (IMAGE:(real->A)->(real->bool)->A->bool)
                            (f:real->A)
                            (:real)
                            (x:A)
                            ==> (UNIONS:((A->bool)->bool)->A->bool)
                                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                                ((X:A->bool),(d:A->A->real)))
                                (x:A))) [12]
          proof
            let b be real;
            assume (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                   (f:real->A)
                   ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                   ((:real),(euclid'd_real:real->real->real)))
                   ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                   ((Y:A->bool),(d:A->A->real))) /\
                   (real_lt:real->real->bool) (a:real) (b:real) /\
                   (f:real->A) (a:real) = (y:A) /\
                   (f:real->A) (b:real) = (x:A) /\
                   (!(x:A).
                        (IMAGE:(real->A)->(real->bool)->A->bool)
                        (f:real->A)
                        (:real)
                        (x:A)
                        ==> (UNIONS:((A->bool)->bool)->A->bool)
                            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                            ((Y:A->bool),(d:A->A->real)))
                            (x:A)) [13];
            (euclid'metric_space:(A->bool)#(A->A->real)->bool)
            ((Y:A->bool),(d:A->A->real)) [14]
              by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-3"] (ASM_MESON_TAC [metric_subspace]),5,4,3,13;
            (euclid'metric_space:(A->bool)#(A->A->real)->bool)
            ((Y:A->bool),(d:A->A->real))
            ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) /\
                (!(x:A).
                     (IMAGE:(real->A)->(real->bool)->A->bool)
                     (f:real->A)
                     (:real)
                     (x:A)
                     ==> (UNIONS:((A->bool)->bool)->A->bool)
                         ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                         ((X:A->bool),(d:A->A->real)))
                         (x:A)) [15]
            proof
              assume (euclid'metric_space:(A->bool)#(A->A->real)->bool)
                     ((Y:A->bool),(d:A->A->real)) [16];
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((Y:A->bool),(d:A->A->real)))
              ==> (real_lt:real->real->bool) (a:real) (b:real)
              ==> (f:real->A) (a:real) = (y:A)
              ==> (f:real->A) (b:real) = (x:A)
              ==> (!(x:A).
                       (IMAGE:(real->A)->(real->bool)->A->bool)
                       (f:real->A)
                       (:real)
                       (x:A)
                       ==> (Y:A->bool) (x:A))
              ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                  (f:real->A)
                  ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                  ((:real),(euclid'd_real:real->real->real)))
                  ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                  ((X:A->bool),(d:A->A->real))) /\
                  (!(x:A).
                       (IMAGE:(real->A)->(real->bool)->A->bool)
                       (f:real->A)
                       (:real)
                       (x:A)
                       ==> (X:A->bool) (x:A)) [17]
              proof
                assume (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                       (f:real->A)
                       ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                       ((:real),(euclid'd_real:real->real->real)))
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((Y:A->bool),(d:A->A->real))) [18];
                assume (real_lt:real->real->bool) (a:real) (b:real) [19];
                assume (f:real->A) (a:real) = (y:A) [20];
                assume (f:real->A) (b:real) = (x:A) [21];
                assume !(x:A).
                           (IMAGE:(real->A)->(real->bool)->A->bool)
                           (f:real->A)
                           (:real)
                           (x:A)
                           ==> (Y:A->bool) (x:A) [22];
                (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                (:real) SUBSET
                (X:A->bool) /\
                (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                (:real) SUBSET
                (Y:A->bool) [23]
                  by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"] (ASM_MESON_TAC [SUBSET; IN]),5,4,3,16,22,21,20,19;
                (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                (:real) SUBSET
                (X:A->bool) /\
                (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                (:real) SUBSET
                (Y:A->bool)
                ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                    (f:real->A)
                    ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                    ((:real),(euclid'd_real:real->real->real)))
                    ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                    ((Y:A->bool),(d:A->A->real)))
                ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                    (f:real->A)
                    ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                    ((:real),(euclid'd_real:real->real->real)))
                    ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                    ((X:A->bool),(d:A->A->real))) [24]
                proof
                  assume (IMAGE:(real->A)->(real->bool)->A->bool)
                         (f:real->A)
                         (:real) SUBSET
                         (X:A->bool) /\
                         (IMAGE:(real->A)->(real->bool)->A->bool)
                         (f:real->A)
                         (:real) SUBSET
                         (Y:A->bool) [25];
                  (euclid'metric_continuous:(real->A)->(real->bool)#(real->real->real)->(A->bool)#(A->A->real)->bool)
                  (f:real->A)
                  ((:real),(euclid'd_real:real->real->real))
                  ((Y:A->bool),(d:A->A->real))
                  ==> (euclid'metric_continuous:(real->A)->(real->bool)#(real->real->real)->(A->bool)#(A->A->real)->bool)
                      (f:real->A)
                      ((:real),(euclid'd_real:real->real->real))
                      ((X:A->bool),(d:A->A->real)) [26]
                    by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] (REWRITE_TAC [metric_continuous; metric_continuous_pt]),5,4,3,16,22,21,20,19,25;
                  (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                  (f:real->A)
                  ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                  ((:real),(euclid'd_real:real->real->real)))
                  ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                  ((Y:A->bool),(d:A->A->real)))
                  ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                      (f:real->A)
                      ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                      ((:real),(euclid'd_real:real->real->real)))
                      ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                      ((X:A->bool),(d:A->A->real))) [27]
                    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] 1 (ASM_SIMP_TAC [metric_continuous_continuous; metric_real]),5,4,3,16,22,21,20,19,25,26;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; ""] 1 (!EVERY_STEP_TAC),5,4,3,16,22,21,20,19,25,27;
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((Y:A->bool),(d:A->A->real)))
                ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                    (f:real->A)
                    ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                    ((:real),(euclid'd_real:real->real->real)))
                    ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                    ((X:A->bool),(d:A->A->real))) [28] by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"] 2 (TYPE_THEN (parse_term "IMAGE f UNIV SUBSET X /\\ IMAGE f UNIV SUBSET Y")
  SUBGOAL_TAC),5,4,3,16,22,21,20,19,23,24;
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) [29]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] 1 (UND 3),5,4,3,16,22,21,20,19,18,28;
                !(x:A).
                    (IMAGE:(real->A)->(real->bool)->A->bool)
                    (f:real->A)
                    (:real)
                    (x:A)
                    ==> (X:A->bool) (x:A) [30]
                  by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] (ASM_MESON_TAC [SUBSET; IN]),5,4,3,16,22,21,20,19,18;
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) /\
                (!(x:A).
                     (IMAGE:(real->A)->(real->bool)->A->bool)
                     (f:real->A)
                     (:real)
                     (x:A)
                     ==> (X:A->bool) (x:A)) [31]
                  by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] 2 (CONJ_TAC),5,4,3,16,22,21,20,19,18,29,30;
              qed
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"] 1 (!EVERY_STEP_TAC),5,4,3,16,22,21,20,19,18,31;
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((Y:A->bool),(d:A->A->real))) /\
              (real_lt:real->real->bool) (a:real) (b:real) /\
              (f:real->A) (a:real) = (y:A) /\
              (f:real->A) (b:real) = (x:A) /\
              (!(x:A).
                   (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                   (:real)
                   (x:A)
                   ==> (Y:A->bool) (x:A))
              ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                  (f:real->A)
                  ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                  ((:real),(euclid'd_real:real->real->real)))
                  ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                  ((X:A->bool),(d:A->A->real))) /\
                  (!(x:A).
                       (IMAGE:(real->A)->(real->bool)->A->bool)
                       (f:real->A)
                       (:real)
                       (x:A)
                       ==> (X:A->bool) (x:A)) [32]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (DISCH_ALL_TAC),5,4,3,16,17;
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((Y:A->bool),(d:A->A->real))) /\
              (real_lt:real->real->bool) (a:real) (b:real) /\
              (f:real->A) (a:real) = (y:A) /\
              (f:real->A) (b:real) = (x:A) /\
              (!(x:A).
                   (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                   (:real)
                   (x:A)
                   ==> (UNIONS:((A->bool)->bool)->A->bool)
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((Y:A->bool),(d:A->A->real)))
                       (x:A))
              ==> (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                  (f:real->A)
                  ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                  ((:real),(euclid'd_real:real->real->real)))
                  ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                  ((X:A->bool),(d:A->A->real))) /\
                  (!(x:A).
                       (IMAGE:(real->A)->(real->bool)->A->bool)
                       (f:real->A)
                       (:real)
                       (x:A)
                       ==> (UNIONS:((A->bool)->bool)->A->bool)
                           ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                           ((X:A->bool),(d:A->A->real)))
                           (x:A)) [33]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-4"] 1 (ASM_SIMP_TAC [GSYM top_of_metric_unions]),5,4,3,16,32;
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((X:A->bool),(d:A->A->real))) /\
              (!(x:A).
                   (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                   (:real)
                   (x:A)
                   ==> (UNIONS:((A->bool)->bool)->A->bool)
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((X:A->bool),(d:A->A->real)))
                       (x:A)) [34]
                by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"; "Z-4"] 1 (UND 3),5,4,3,13,16,33;
            qed
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"; ""] 1 (!EVERY_STEP_TAC),5,4,3,13,16,34;
            (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
            (f:real->A)
            ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
            ((:real),(euclid'd_real:real->real->real)))
            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
            ((X:A->bool),(d:A->A->real))) /\
            (!(x:A).
                 (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                 (:real)
                 (x:A)
                 ==> (UNIONS:((A->bool)->bool)->A->bool)
                     ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                     ((X:A->bool),(d:A->A->real)))
                     (x:A)) [35]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 2 (TYPE_THEN (parse_term "metric_space(Y,d)") SUBGOAL_TAC),5,4,3,13,14,15;
            (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
            (f:real->A)
            ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
            ((:real),(euclid'd_real:real->real->real)))
            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
            ((X:A->bool),(d:A->A->real))) /\
            (real_lt:real->real->bool) (a:real) (b:real) /\
            (f:real->A) (a:real) = (y:A) /\
            (f:real->A) (b:real) = (x:A) /\
            (!(x:A).
                 (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                 (:real)
                 (x:A)
                 ==> (UNIONS:((A->bool)->bool)->A->bool)
                     ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                     ((X:A->bool),(d:A->A->real)))
                     (x:A)) [36]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (ASM_REWRITE_TAC []),5,4,3,13,35;
            ?(b:real).
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) /\
                (real_lt:real->real->bool) (a:real) (b:real) /\
                (f:real->A) (a:real) = (y:A) /\
                (f:real->A) (b:real) = (x:A) /\
                (!(x:A).
                     (IMAGE:(real->A)->(real->bool)->A->bool)
                     (f:real->A)
                     (:real)
                     (x:A)
                     ==> (UNIONS:((A->bool)->bool)->A->bool)
                         ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                         ((X:A->bool),(d:A->A->real)))
                         (x:A)) [37]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (TYPE_THEN (parse_term "b") EXISTS_TAC),5,4,3,13,36;
            ?(a:real) (b:real).
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) /\
                (real_lt:real->real->bool) (a:real) (b:real) /\
                (f:real->A) (a:real) = (y:A) /\
                (f:real->A) (b:real) = (x:A) /\
                (!(x:A).
                     (IMAGE:(real->A)->(real->bool)->A->bool)
                     (f:real->A)
                     (:real)
                     (x:A)
                     ==> (UNIONS:((A->bool)->bool)->A->bool)
                         ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                         ((X:A->bool),(d:A->A->real)))
                         (x:A)) [38]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (TYPE_THEN (parse_term "a") EXISTS_TAC),5,4,3,13,37;
            ?(f:real->A) (a:real) (b:real).
                (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
                (f:real->A)
                ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
                ((:real),(euclid'd_real:real->real->real)))
                ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                ((X:A->bool),(d:A->A->real))) /\
                (real_lt:real->real->bool) (a:real) (b:real) /\
                (f:real->A) (a:real) = (y:A) /\
                (f:real->A) (b:real) = (x:A) /\
                (!(x:A).
                     (IMAGE:(real->A)->(real->bool)->A->bool)
                     (f:real->A)
                     (:real)
                     (x:A)
                     ==> (UNIONS:((A->bool)->bool)->A->bool)
                         ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                         ((X:A->bool),(d:A->A->real)))
                         (x:A)) [39]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (TYPE_THEN (parse_term "f") EXISTS_TAC),5,4,3,13,38;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,3,13,39;
          ?(f:real->A) (a:real) (b:real).
              (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
              (f:real->A)
              ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
              ((:real),(euclid'd_real:real->real->real)))
              ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
              ((X:A->bool),(d:A->A->real))) /\
              (real_lt:real->real->bool) (a:real) (b:real) /\
              (f:real->A) (a:real) = (y:A) /\
              (f:real->A) (b:real) = (x:A) /\
              (!(x:A).
                   (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                   (:real)
                   (x:A)
                   ==> (UNIONS:((A->bool)->bool)->A->bool)
                       ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                       ((X:A->bool),(d:A->A->real)))
                       (x:A)) [40]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (CHO 3),5,4,3,11,12;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,3,11,40;
        ?(f:real->A) (a:real) (b:real).
            (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
            (f:real->A)
            ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
            ((:real),(euclid'd_real:real->real->real)))
            ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
            ((X:A->bool),(d:A->A->real))) /\
            (real_lt:real->real->bool) (a:real) (b:real) /\
            (f:real->A) (a:real) = (y:A) /\
            (f:real->A) (b:real) = (x:A) /\
            (!(x:A).
                 (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
                 (:real)
                 (x:A)
                 ==> (UNIONS:((A->bool)->bool)->A->bool)
                     ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                     ((X:A->bool),(d:A->A->real)))
                     (x:A)) [41]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (CHO 3),5,4,3,9,10;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (!EVERY_STEP_TAC),5,4,3,9,41;
      ?(f:real->A) (a:real) (b:real).
          (euclid'continuous:(real->A)->((real->bool)->bool)->((A->bool)->bool)->bool)
          (f:real->A)
          ((euclid'top_of_metric:(real->bool)#(real->real->real)->(real->bool)->bool)
          ((:real),(euclid'd_real:real->real->real)))
          ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
          ((X:A->bool),(d:A->A->real))) /\
          (real_lt:real->real->bool) (a:real) (b:real) /\
          (f:real->A) (a:real) = (y:A) /\
          (f:real->A) (b:real) = (x:A) /\
          (!(x:A).
               (IMAGE:(real->A)->(real->bool)->A->bool) (f:real->A)
               (:real)
               (x:A)
               ==> (UNIONS:((A->bool)->bool)->A->bool)
                   ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
                   ((X:A->bool),(d:A->A->real)))
                   (x:A)) [42]
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (CHO 3),5,4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; "Z-3"] 1 (!EVERY_STEP_TAC),5,4,3,7,42;
    (euclid'path_component:((A->bool)->bool)->A->A->bool)
    ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
    ((Y:A->bool),(d:A->A->real)))
    (y:A) SUBSET
    (euclid'path_component:((A->bool)->bool)->A->A->bool)
    ((euclid'top_of_metric:(A->bool)#(A->A->real)->(A->bool)->bool)
    ((X:A->bool),(d:A->A->real)))
    (y:A) [43]
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (REWRITE_TAC [SUBSET; IN; path_domain]),5,4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (!EVERY_STEP_TAC),5,4,3,43;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}))]);;
  (* }}} *)

let path_component_in  = prove_by_refinement(
  `!x (y:A) U. (path_component U x y) ==> (UNIONS U y)`,
  (* {{{ proof *)
  [
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  CHO 0;
  CHO 0;
  CHO 0;
  UND 0;
  DISCH_ALL_TAC;
  USE 4 (REWRITE_RULE[SUBSET;IN_IMAGE;Q_ELIM_THM'']);
  USE 4 (REWRITE_RULE[IN_ELIM_THM';IN]);
  TYPE_THEN `b` (USE 4 o SPEC);
  ASM_MESON_TAC[REAL_ARITH `(a < b) ==> ((a<=. b) /\ (b <= b))`];
  ]);;
  (* }}} *)

let loc_path_conn_euclid = prove_by_refinement(
  `!n A. (top_of_metric(euclid n,d_euclid)) A ==>
   (loc_path_conn (top_of_metric(A,d_euclid)))`,
  (* {{{ proof *)
  [
  DISCH_ALL_TAC;
  REWRITE_TAC[loc_path_conn];
  DISCH_ALL_TAC;
  TYPE_THEN `metric_space (A,d_euclid)` SUBGOAL_TAC;
  IMATCH_MP_TAC  metric_subspace;
  TYPE_THEN `euclid n` EXISTS_TAC;
  REWRITE_TAC[metric_euclid];
  USE 0 (MATCH_MP sub_union);
  ASM_MESON_TAC[top_of_metric_unions;metric_euclid];
  DISCH_ALL_TAC;
  WITH  3 (MATCH_MP top_of_metric_nbd);
  UND 4;
  DISCH_THEN (fun t-> REWRITE_TAC[t]);
  TYPE_THEN `A' SUBSET A` SUBGOAL_TAC;
  USE 1 (MATCH_MP sub_union);
  ASM_MESON_TAC[top_of_metric_unions];
  DISCH_TAC;
  ASM_SIMP_TAC[top_of_metric_induced];
  TYPE_THEN `metric_space(A',d_euclid)` SUBGOAL_TAC;
  ASM_MESON_TAC[metric_subspace];
  DISCH_TAC ;
  SUBCONJ_TAC;
  REWRITE_TAC[SUBSET;IN];
  REWRITE_TAC[path_component];
  DISCH_ALL_TAC;
  CHO 6;
  CHO 6;
  CHO 6;
  USE 6 (REWRITE_RULE[SUBSET;IN_IMAGE ;IN_ELIM_THM';Q_ELIM_THM'']);
  UND 6;
  DISCH_ALL_TAC;
  TYPE_THEN `b` (USE 10 o SPEC);
  USE 4 (REWRITE_RULE[SUBSET;IN]);
  UND 4;
  DISCH_THEN IMATCH_MP_TAC ;
  USE 5 (MATCH_MP top_of_metric_unions);
  UND 10;
  UND 4;
  DISCH_THEN (fun t -> ONCE_REWRITE_TAC[GSYM t]);
  ASM_REWRITE_TAC[IN];
  ASM_MESON_TAC[REAL_ARITH `b <=. b /\ ((a < b)==> (a <=. b))`];
  DISCH_TAC;
  REWRITE_TAC[IN];
  DISCH_ALL_TAC;
  (* c2 *)
  WITH 7 (MATCH_MP path_component_in);
  TYPE_THEN `A' a` SUBGOAL_TAC;
  UND 8;
  ASM_SIMP_TAC[GSYM top_of_metric_unions;];
  DISCH_TAC;
  TYPE_THEN `A SUBSET (euclid n)` SUBGOAL_TAC;
  USE 0 (MATCH_MP sub_union);
  UND 0;
  ASM_SIMP_TAC[GSYM top_of_metric_unions;metric_euclid];
  DISCH_TAC;
  TYPE_THEN `top_of_metric(euclid n,d_euclid) A'` SUBGOAL_TAC;
  IMATCH_MP_TAC  induced_trans;
  TYPE_THEN `A` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[top_of_metric_top;metric_euclid;top_of_metric_induced ];
  DISCH_TAC;
  COPY 11;
  UND 12;
  SIMP_TAC[top_of_metric_nbd;metric_euclid];
  DISCH_ALL_TAC;
  TYPE_THEN `a` (USE 13 o SPEC);
  USE 13 (REWRITE_RULE[IN]);
  REWR 13;
  CHO 13;
  TYPE_THEN `r` EXISTS_TAC;
  ASM_REWRITE_TAC[];
  TYPE_THEN `open_ball (A,d_euclid) a r SUBSET path_component (top_of_metric (A',d_euclid)) a` SUBGOAL_TAC ;
  TYPE_THEN `open_ball (euclid n,d_euclid) a r SUBSET path_component (top_of_metric (A',d_euclid)) a` SUBGOAL_TAC ;
  TYPE_THEN `open_ball (euclid n,d_euclid) a r SUBSET  path_component (top_of_metric ((open_ball(euclid n,d_euclid) a r),d_euclid)) a` SUBGOAL_TAC;
  REWRITE_TAC[SUBSET;IN];
  MESON_TAC[open_ball_path;SUBSET;IN;path_symm];
  IMATCH_MP_TAC  (prove_by_refinement(`!A B C. (B:A->bool) SUBSET C ==> (A SUBSET B ==> A SUBSET C)`,[MESON_TAC[SUBSET_TRANS]]));
  IMATCH_MP_TAC  path_component_subspace;
  ASM_REWRITE_TAC[];
  IMATCH_MP_TAC  (REWRITE_RULE[IN] open_ball_nonempty);
  ASM_SIMP_TAC[metric_euclid];
  ASM_MESON_TAC[SUBSET;IN];
  IMATCH_MP_TAC  (prove_by_refinement (`!A B C. (A:A->bool) SUBSET B ==> (B SUBSET C ==> A SUBSET C)`,[MESON_TAC[SUBSET_TRANS]]));
  ASM_SIMP_TAC[open_ball_subspace];
  IMATCH_MP_TAC  (prove_by_refinement(`!A B C. (B:A->bool) SUBSET C ==> (A SUBSET B ==> A SUBSET C)`,[MESON_TAC[SUBSET_TRANS]]));
  REWRITE_TAC[SUBSET;IN];
  GEN_TAC;
  UND 7;
  MESON_TAC[path_trans];
  ]);;
  (* }}} *)

let loc_path_euclid_cor = prove_by_refinement(
  `!n A . (top_of_metric(euclid n,d_euclid)) A ==>
     (path_component (top_of_metric(A,d_euclid)) =
      component (top_of_metric(A,d_euclid)))`,
  (* {{{ proof *)
  [(Miz3_inline.tactic ("@binding:Jordan/metric_spaces.ml:9151:4:loc_path_euclid_cor:0", {miz|!(n:num) (A:(num->real)->bool).
    (euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
    ((euclid'euclid:num->(num->real)->bool) (n:num),
     (euclid'd_euclid:(num->real)->(num->real)->real))
    (A:(num->real)->bool)
    ==> (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
        ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
        ((A:(num->real)->bool),
         (euclid'd_euclid:(num->real)->(num->real)->real))) =
        (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
        ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
        ((A:(num->real)->bool),
         (euclid'd_euclid:(num->real)->(num->real)->real))) [1]
proof
  let n be num;
  let A be (num->real)->bool;
  assume (euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
         ((euclid'euclid:num->(num->real)->bool) (n:num),
          (euclid'd_euclid:(num->real)->(num->real)->real))
         (A:(num->real)->bool) [2];
  (euclid'loc_path_conn:(((num->real)->bool)->bool)->bool)
  ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
  ((A:(num->real)->bool),
   (euclid'd_euclid:(num->real)->(num->real)->real)))
  ==> (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real))) =
      (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real))) [3]
  proof
    assume (euclid'loc_path_conn:(((num->real)->bool)->bool)->bool)
           ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
           ((A:(num->real)->bool),
            (euclid'd_euclid:(num->real)->(num->real)->real))) [4];
    !(x:num->real).
        (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
        ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
        ((A:(num->real)->bool),
         (euclid'd_euclid:(num->real)->(num->real)->real)))
        (x:num->real) =
        (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
        ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
        ((A:(num->real)->bool),
         (euclid'd_euclid:(num->real)->(num->real)->real)))
        (x:num->real) [5]
    proof
      let x be num->real;
      (A:(num->real)->bool) SUBSET
      (UNIONS:(((num->real)->bool)->bool)->(num->real)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((euclid'euclid:num->(num->real)->bool) (n:num),
       (euclid'd_euclid:(num->real)->(num->real)->real)))
      ==> (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
          ((A:(num->real)->bool),
           (euclid'd_euclid:(num->real)->(num->real)->real)) [6]
      proof
        assume (A:(num->real)->bool) SUBSET
               (UNIONS:(((num->real)->bool)->bool)->(num->real)->bool)
               ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
               ((euclid'euclid:num->(num->real)->bool) (n:num),
                (euclid'd_euclid:(num->real)->(num->real)->real))) [7];
        (A:(num->real)->bool) SUBSET
        (euclid'euclid:num->(num->real)->bool) (n:num)
        ==> (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
            ((A:(num->real)->bool),
             (euclid'd_euclid:(num->real)->(num->real)->real)) [8]
          by MIZ3_HOL_CONTEXT ["Z-1"] (ASM_MESON_TAC [metric_subspace; metric_euclid]),4;
        (A:(num->real)->bool) SUBSET
        (UNIONS:(((num->real)->bool)->bool)->(num->real)->bool)
        ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
        ((euclid'euclid:num->(num->real)->bool) (n:num),
         (euclid'd_euclid:(num->real)->(num->real)->real)))
        ==> (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
            ((A:(num->real)->bool),
             (euclid'd_euclid:(num->real)->(num->real)->real)) [9]
          by MIZ3_HOL_BRANCHES ["Z-1"] 1 (ASM_SIMP_TAC [GSYM top_of_metric_unions; metric_euclid]),4,8;
        (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
        ((A:(num->real)->bool),
         (euclid'd_euclid:(num->real)->(num->real)->real)) [10]
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (UND 0),4,7,9;
      qed by MIZ3_HOL_BRANCHES ["Z-1"; ""] 1 (!EVERY_STEP_TAC),4,7,10;
      (euclid'metric_space:((num->real)->bool)#((num->real)->(num->real)->real)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real)) [11]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (USE 0 (MATCH_MP sub_union)),2,4,6;
      (euclid'topology_:(((num->real)->bool)->bool)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real))) [12]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (IMATCH_MP_TAC top_of_metric_top),2,4,11;
      (euclid'loc_path_conn:(((num->real)->bool)->bool)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real))) /\
      (euclid'topology_:(((num->real)->bool)->bool)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real))) [13]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (ASM_REWRITE_TAC []),2,4,12;
      (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real)))
      (x:num->real) =
      (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
      ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
      ((A:(num->real)->bool),
       (euclid'd_euclid:(num->real)->(num->real)->real)))
      (x:num->real) [14]
        by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (IMATCH_MP_TAC path_eq_conn),2,4,13;
    qed by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (!EVERY_STEP_TAC),2,4,14;
    (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
    ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
    ((A:(num->real)->bool),
     (euclid'd_euclid:(num->real)->(num->real)->real))) =
    (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
    ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
    ((A:(num->real)->bool),
     (euclid'd_euclid:(num->real)->(num->real)->real))) [15]
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (IMATCH_MP_TAC EQ_EXT),2,4,5;
  qed by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (!EVERY_STEP_TAC),2,4,15;
  (euclid'path_component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
  ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
  ((A:(num->real)->bool),
   (euclid'd_euclid:(num->real)->(num->real)->real))) =
  (euclid'component:(((num->real)->bool)->bool)->(num->real)->(num->real)->bool)
  ((euclid'top_of_metric:((num->real)->bool)#((num->real)->(num->real)->real)->((num->real)->bool)->bool)
  ((A:(num->real)->bool),
   (euclid'd_euclid:(num->real)->(num->real)->real))) [16]
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (WITH 0 (MATCH_MP loc_path_conn_euclid)),2,3;
qed by MIZ3_HOL_BRANCHES ["Z-0"] 1 (!EVERY_STEP_TAC),2,16;
|miz}))]);;
  (* }}} *)

(* ========================================================================= *)
(* Some general material about ordered sets of various kinds including WQOs. *)
(* Proof of some useful AC equivalents like wellordering and Zorn's Lemma.   *)
(* ========================================================================= *)

let PBETA_TAC = CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV);;

let SUBSET_PRED = Miz3_inline.prove
 (`!P Q. P SUBSET Q <=> !x. P x ==> Q x`,
  ("@binding:Library/wo.ml:8:4:SUBSET_PRED:0", {miz|!(P:?142953->bool) Q. (P SUBSET Q <=> (forall x. P x ==> Q x)) by REWRITE_TAC [SUBSET; IN];
|miz}));;

let UNIONS_PRED = Miz3_inline.prove
 (`UNIONS P = \x. ?p. P p /\ p x`,
  ("@binding:Library/wo.ml:12:4:UNIONS_PRED:0", {miz|parameter P be (?142969->bool)->bool;
UNIONS P = (\x. exists p. P p /\ p x) by REWRITE_TAC [UNIONS; FUN_EQ_THM; IN_ELIM_THM; IN];
|miz}));;

(* ======================================================================== *)
(* (1) Definitions and general lemmas.                                      *)
(* ======================================================================== *)

(* ------------------------------------------------------------------------ *)
(* Field of an uncurried binary relation                                    *)
(* ------------------------------------------------------------------------ *)

let fld = new_definition
 `fld R = {x:A | ?y. R x y \/ R y x}`;;

let IN_FLD = Miz3_inline.prove
 (`!l x:A. x IN fld l <=> ?y. l x y \/ l y x`,
  ("@binding:Library/wo.ml:27:4:IN_FLD:0", {miz|!(l:A->A->bool) x. (x IN fld l <=> (exists y. l x y \/ l y x)) by REWRITE_TAC [fld; IN_ELIM_THM];
|miz}));;

let FLD_EQ_EMPTY = Miz3_inline.prove
 (`!R:A->A->bool. fld R = {} <=> R = (\x y. F)`,
  ("@binding:Library/wo.ml:31:4:FLD_EQ_EMPTY:0", {miz|!(R:A->A->bool). (fld R = {} <=> R = (\x y. false))
proof
  let R be A->A->bool;
  (forall x. x IN fld R <=> x IN {}) <=> (forall x x'. ~R x x') [sufficient2] by (REWRITE_TAC [fld] THEN SET_TAC []);
  (forall x. x IN fld R <=> x IN {}) <=> R = (\x y. false) [sufficient] by REWRITE_TAC [FUN_EQ_THM], sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [EXTENSION], sufficient;
|miz}));;

let FLD_SUBSET = Miz3_inline.prove
 (`!l r. (!x y. l x y ==> r x y) ==> fld l SUBSET fld r`,
  ("@binding:Library/wo.ml:36:4:FLD_SUBSET:0", {miz|!(l:?143074->?143074->bool) r. ((forall x y. l x y ==> r x y) ==> fld l SUBSET fld r) by (REWRITE_TAC [fld] THEN SET_TAC []);
|miz}));;

let FINITE_FLD = Miz3_inline.prove
 (`!l:A->A->bool. FINITE(fld l) <=> FINITE {(x,y) | l x y}`,
  ("@binding:Library/wo.ml:40:4:FINITE_FLD:0", {miz|!(l:A->A->bool). (FINITE (fld l) <=> FINITE {x,y | l x y})
proof
  let l be A->A->bool;
  FINITE (fld l) ==> FINITE {x,y | l x y} [forward]
  proof
    forall p1 p2.
        l p1 p2
        ==> (exists y. l p1 y \/ l y p1) /\ (exists y. l p2 y \/ l y p2) [sufficient4] by SET_TAC [];
    forall p1 p2. l p1 p2 ==> p1,p2 IN fld l CROSS fld l [sufficient3] by REWRITE_TAC [IN_CROSS; fld; IN_IMAGE; IN_ELIM_THM; IN_UNION], sufficient4;
    {x,y | l x y} SUBSET fld l CROSS fld l [sufficient2] by REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient3;
    FINITE (fld l CROSS fld l) ==> FINITE {x,y | l x y} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
  qed by DISCH_THEN ((o) ((o) MP_TAC (MATCH_MP FINITE_CROSS)) (W CONJ)), sufficient;
  FINITE {x,y | l x y} ==> FINITE (fld l) [backward]
  proof
    forall x.
        (exists y. l x y \/ l y x)
        ==> (exists x'. x = SND x' /\ (exists x y. l x y /\ x' = x,y)) \/
            (exists x'. x = FST x' /\ (exists x y. l x y /\ x' = x,y)) [sufficient9] by (REWRITE_TAC [EXISTS_PAIR_THM; PAIR_EQ] THEN SET_TAC []);
    forall x.
        x IN fld l
        ==> x IN IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y} [sufficient8] by REWRITE_TAC [IN_CROSS; fld; IN_IMAGE; IN_ELIM_THM; IN_UNION], sufficient9;
    fld l SUBSET IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y} [sufficient7] by REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM], sufficient8;
    FINITE (IMAGE SND {x,y | l x y} UNION IMAGE FST {x,y | l x y})
    ==> FINITE (fld l) [sufficient6] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient7;
    FINITE (IMAGE SND {x,y | l x y})
    ==> FINITE (IMAGE FST {x,y | l x y})
    ==> FINITE (fld l) [sufficient5] by REWRITE_TAC [IMP_IMP; GSYM FINITE_UNION], sufficient6;
  qed by DISCH_THEN
    ((o)
       (fun th ->
          then_ (MP_TAC (ISPEC `FST:A#A->A` th))
            (MP_TAC (ISPEC `SND:A#A->A` th)))
       (MATCH_MP FINITE_IMAGE)), sufficient5;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various kinds of order                                                    *)
(* ------------------------------------------------------------------------- *)

let qoset = new_definition
 `qoset (l:A->A->bool) <=>
       (!x. x IN fld l ==> l x x) /\
       (!x y z. l x y /\ l y z ==> l x z)`;;

let poset = new_definition
 `poset (l:A->A->bool) <=>
       (!x. x IN fld l ==> l x x) /\
       (!x y z. l x y /\ l y z ==> l x z) /\
       (!x y. l x y /\ l y x ==> x = y)`;;

let toset = new_definition
 `toset (l:A->A->bool) <=>
       (!x. x IN fld l ==> l x x) /\
       (!x y z. l x y /\ l y z ==> l x z) /\
       (!x y. l x y /\ l y x ==> x = y) /\
       (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)`;;

let woset = new_definition
  `woset (l:A->A->bool) <=>
       (!x. x IN fld l ==> l x x) /\
       (!x y z. l x y /\ l y z ==> l x z) /\
       (!x y. l x y /\ l y x ==> x = y) /\
       (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
       (!s. s SUBSET fld l /\ ~(s = {})
            ==> ?x. x IN s /\ !y. y IN s ==> l x y)`;;

let wqoset = new_definition
 `wqoset (l:A->A->bool) <=>
        (!x. x IN fld l ==> l x x) /\
        (!x y z. l x y /\ l y z ==> l x z) /\
        (!s. s SUBSET fld l
             ==> ?t. FINITE t /\ t SUBSET s /\
                     !y. y IN s ==> ?x. x IN t /\ l x y)`;;

(* ------------------------------------------------------------------------- *)
(* Chains and antichains (subsets of the carrier, not the ordering)          *)
(* ------------------------------------------------------------------------- *)

let chain = new_definition
  `chain (l:A->A->bool) s <=>
        !x y. x IN s /\ y IN s ==> l x y \/ l y x`;;

let antichain = new_definition
  `antichain (l:A->A->bool) s <=>
        s SUBSET fld l /\ pairwise (\x y. ~(l x y)) s`;;

let CHAIN = Miz3_inline.prove
 (`!l s:A->bool.
        chain l s <=>
        s SUBSET fld l /\
        !x y. x IN s /\ y IN s ==> l x y \/ l y x`,
  ("@binding:Library/wo.ml:104:4:CHAIN:0", {miz|!(l:A->A->bool) s. (chain l s <=>
s SUBSET fld l /\ (forall x y. x IN s /\ y IN s ==> l x y \/ l y x)) by (REWRITE_TAC [chain; fld] THEN SET_TAC []);
|miz}));;

let ANTICHAIN = Miz3_inline.prove
 (`!l s:A->bool.
        antichain l s <=>
        s SUBSET fld l /\
        !x y. x IN s /\ y IN s /\ ~(x = y) ==> ~(l x y)`,
  ("@binding:Library/wo.ml:111:4:ANTICHAIN:0", {miz|!(l:A->A->bool) s. (antichain l s <=>
s SUBSET fld l /\ (forall x y. x IN s /\ y IN s /\ ~(x = y) ==> ~l x y)) by REWRITE_TAC [antichain; pairwise; fld];
|miz}));;

let CHAIN_SUBSET = Miz3_inline.prove
 (`!(l:A->A->bool) s t. chain l s /\ t SUBSET s ==> chain l t`,
  ("@binding:Library/wo.ml:118:4:CHAIN_SUBSET:0", {miz|!(l:A->A->bool) s t. (chain l s /\ t SUBSET s ==> chain l t) by (REWRITE_TAC [chain] THEN SET_TAC []);
|miz}));;

let ANTICHAIN_SUBSET = Miz3_inline.prove
 (`!(l:A->A->bool) s t. antichain l s /\ t SUBSET s ==> antichain l t`,
  ("@binding:Library/wo.ml:122:4:ANTICHAIN_SUBSET:0", {miz|!(l:A->A->bool) s t. (antichain l s /\ t SUBSET s ==> antichain l t) by (REWRITE_TAC [ANTICHAIN] THEN SET_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The trivial implications.                                                 *)
(* ------------------------------------------------------------------------- *)

let QOSET_REFL = Miz3_inline.prove
 (`!l:A->A->bool. qoset l ==> !x. fld(l) x ==> l x x`,
  ("@binding:Library/wo.ml:130:4:QOSET_REFL:0", {miz|!(l:A->A->bool). (qoset l ==> (forall x. fld l x ==> l x x)) by (REWRITE_TAC [qoset; IN] THEN MESON_TAC []);
|miz}));;

let QOSET_TRANS = Miz3_inline.prove
 (`!l:A->A->bool. qoset l ==> !x y z. l x y /\ l y z ==> l x z`,
  ("@binding:Library/wo.ml:134:4:QOSET_TRANS:0", {miz|!(l:A->A->bool). (qoset l ==> (forall x y z. l x y /\ l y z ==> l x z)) by (REWRITE_TAC [qoset] THEN MESON_TAC []);
|miz}));;

let QOSET_REFL_EQ = Miz3_inline.prove
 (`!l (x:A). qoset l ==> (l x x <=> x IN fld l)`,
  ("@binding:Library/wo.ml:138:4:QOSET_REFL_EQ:0", {miz|!(l:A->A->bool) x. (qoset l ==> (l x x <=> x IN fld l)) by (REWRITE_TAC [qoset; fld; IN_ELIM_THM] THEN MESON_TAC []);
|miz}));;

let QOSET_FLDEQ = Miz3_inline.prove
 (`!l:A->A->bool. qoset l ==> (!x. fld(l) x <=> l x x)`,
  ("@binding:Library/wo.ml:142:4:QOSET_FLDEQ:0", {miz|!(l:A->A->bool). (qoset l ==> (forall x. fld l x <=> l x x)) by MESON_TAC [QOSET_REFL_EQ; IN];
|miz}));;

let QOSET_FLD = Miz3_inline.prove
 (`!l:A->A->bool. qoset l ==> fld l = {x | l x x}`,
  ("@binding:Library/wo.ml:146:4:QOSET_FLD:0", {miz|!(l:A->A->bool). (qoset l ==> fld l = {x | l x x}) by (SIMP_TAC [QOSET_REFL_EQ] THEN SET_TAC []);
|miz}));;

let WOSET_IMP_TOSET = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==> toset l`,
  ("@binding:Library/wo.ml:150:4:WOSET_IMP_TOSET:0", {miz|!(l:A->A->bool). (woset l ==> toset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) /\
      (forall x y. l x y /\ l y x ==> x = y) /\
      (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [woset; toset], sufficient;
|miz}));;

let WOSET_IMP_POSET = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==> poset l`,
  ("@binding:Library/wo.ml:155:4:WOSET_IMP_POSET:0", {miz|!(l:A->A->bool). (woset l ==> poset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) /\
      (forall x y. l x y /\ l y x ==> x = y) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [woset; poset], sufficient;
|miz}));;

let WOSET_IMP_QOSET = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==> qoset l`,
  ("@binding:Library/wo.ml:160:4:WOSET_IMP_QOSET:0", {miz|!(l:A->A->bool). (woset l ==> qoset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [woset; qoset], sufficient;
|miz}));;

let TOSET_IMP_POSET = Miz3_inline.prove
 (`!l:A->A->bool. toset l ==> poset l`,
  ("@binding:Library/wo.ml:165:4:TOSET_IMP_POSET:0", {miz|!(l:A->A->bool). (toset l ==> poset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) /\
      (forall x y. l x y /\ l y x ==> x = y) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [toset; poset], sufficient;
|miz}));;

let TOSET_IMP_QOSET = Miz3_inline.prove
 (`!l:A->A->bool. toset l ==> qoset l`,
  ("@binding:Library/wo.ml:170:4:TOSET_IMP_QOSET:0", {miz|!(l:A->A->bool). (toset l ==> qoset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [toset; qoset], sufficient;
|miz}));;

let POSET_IMP_QOSET = Miz3_inline.prove
 (`!l:A->A->bool. poset l ==> qoset l`,
  ("@binding:Library/wo.ml:175:4:POSET_IMP_QOSET:0", {miz|!(l:A->A->bool). (poset l ==> qoset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y)
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [poset; qoset], sufficient;
|miz}));;

let WQOSET_IMP_QOSET = Miz3_inline.prove
 (`!l:A->A->bool. wqoset l ==> qoset l`,
  ("@binding:Library/wo.ml:180:4:WQOSET_IMP_QOSET:0", {miz|!(l:A->A->bool). (wqoset l ==> qoset l)
proof
  let l be A->A->bool;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall s.
       s SUBSET fld l
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                (forall y. y IN s ==> (exists x. x IN t /\ l x y))))
  ==> (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) [sufficient]
  proof
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall s.
         s SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) [hyp];
  qed by ASM_REWRITE_TAC [], hyp;
qed by REWRITE_TAC [wqoset; qoset], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In general, these need to be distinguished, but not for partial orders.   *)
(* ------------------------------------------------------------------------- *)

let strictly = new_definition
 `strictly R = \x y:A. R x y /\ ~(R y x)`;;

let properly = new_definition
 `properly R = \x y:A. R x y /\ ~(x = y)`;;

let PROPERLY_EQ_STRICTLY = Miz3_inline.prove
 (`!l:A->A->bool. poset l ==> properly l = strictly l`,
  ("@binding:Library/wo.ml:195:4:PROPERLY_EQ_STRICTLY:0", {miz|!(l:A->A->bool). (poset l ==> properly l = strictly l) by (REWRITE_TAC [poset; properly; strictly; FUN_EQ_THM] THEN MESON_TAC []);
|miz}));;

let STRICTLY_EQ_PROPERLY = Miz3_inline.prove
 (`!l:A->A->bool. poset l ==> strictly l = properly l`,
  ("@binding:Library/wo.ml:199:4:STRICTLY_EQ_PROPERLY:0", {miz|!(l:A->A->bool). (poset l ==> strictly l = properly l) by (REWRITE_TAC [poset; properly; strictly; FUN_EQ_THM] THEN MESON_TAC []);
|miz}));;

let STRICTLY_IMP_PROPERLY = Miz3_inline.prove
 (`!l x y:A. qoset l /\ strictly l x y ==> properly l x y`,
  ("@binding:Library/wo.ml:203:4:STRICTLY_IMP_PROPERLY:0", {miz|!(l:A->A->bool) x y. (qoset l /\ strictly l x y ==> properly l x y) by (REWRITE_TAC [qoset; properly; strictly; FUN_EQ_THM] THEN MESON_TAC []);
|miz}));;

let STRICTLY_STRICTLY = Miz3_inline.prove
 (`!R:A->A->bool. strictly(strictly R) = strictly R`,
  ("@binding:Library/wo.ml:207:4:STRICTLY_STRICTLY:0", {miz|!(R:A->A->bool). (strictly (strictly R) = strictly R) by (REWRITE_TAC [FUN_EQ_THM; strictly] THEN MESON_TAC []);
|miz}));;

let PROPERLY_PROPERLY = Miz3_inline.prove
 (`!R:A->A->bool. properly(properly R) = properly R`,
  ("@binding:Library/wo.ml:211:4:PROPERLY_PROPERLY:0", {miz|!(R:A->A->bool). (properly (properly R) = properly R) by (REWRITE_TAC [FUN_EQ_THM; properly] THEN MESON_TAC []);
|miz}));;

let STRICTLY_PROPERLY = Miz3_inline.prove
 (`!R:A->A->bool. strictly(properly R) = strictly R`,
  ("@binding:Library/wo.ml:215:4:STRICTLY_PROPERLY:0", {miz|!(R:A->A->bool). (strictly (properly R) = strictly R) by (REWRITE_TAC [FUN_EQ_THM; strictly; properly] THEN MESON_TAC []);
|miz}));;

let PROPERLY_STRICTLY = Miz3_inline.prove
 (`!R:A->A->bool. properly(strictly R) = strictly R`,
  ("@binding:Library/wo.ml:219:4:PROPERLY_STRICTLY:0", {miz|!(R:A->A->bool). (properly (strictly R) = strictly R) by (REWRITE_TAC [FUN_EQ_THM; strictly; properly] THEN MESON_TAC []);
|miz}));;

let PROPERLY_MONO = Miz3_inline.prove
 (`!R S. (!x y. R x y ==> S x y)
         ==> (!x y. properly R x y ==> properly S x y)`,
  ("@binding:Library/wo.ml:223:4:PROPERLY_MONO:0", {miz|!(R:?144095->?144095->bool) S. ((forall x y. R x y ==> S x y)
==> (forall x y. properly R x y ==> properly S x y)) by (REWRITE_TAC [properly] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Various interrelations and alternative forms of definitions.              *)
(* ------------------------------------------------------------------------- *)

let POSET_QOSET = Miz3_inline.prove
 (`!l:A->A->bool.
        poset l <=> qoset l /\ (!x y. l x y /\ l y x ==> x = y)`,
  ("@binding:Library/wo.ml:232:4:POSET_QOSET:0", {miz|!(l:A->A->bool). (poset l <=> qoset l /\ (forall x y. l x y /\ l y x ==> x = y)) by REWRITE_TAC [poset; qoset; GSYM CONJ_ASSOC];
|miz}));;

let TOSET = Miz3_inline.prove
 (`!l:A->A->bool.
        toset l <=>
        (!x y z. l x y /\ l y z ==> l x z) /\
        (!x y. l x y /\ l y x ==> x = y) /\
        (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)`,
  ("@binding:Library/wo.ml:237:4:TOSET:0", {miz|!(l:A->A->bool). (toset l <=>
(forall x y z. l x y /\ l y z ==> l x z) /\
(forall x y. l x y /\ l y x ==> x = y) /\
(forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)) by (REWRITE_TAC [toset] THEN MESON_TAC []);
|miz}));;

let TOSET_POSET = Miz3_inline.prove
 (`!l:A->A->bool.
        toset l <=>
        poset l /\ (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)`,
  ("@binding:Library/wo.ml:245:4:TOSET_POSET:0", {miz|!(l:A->A->bool). (toset l <=>
poset l /\ (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)) by REWRITE_TAC [toset; poset; GSYM CONJ_ASSOC];
|miz}));;

let WOSET_TOSET = Miz3_inline.prove
 (`!l:A->A->bool.
       woset l <=>
       toset l /\
       !s. s SUBSET fld l /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> l x y`,
  ("@binding:Library/wo.ml:251:4:WOSET_TOSET:0", {miz|!(l:A->A->bool). (woset l <=>
toset l /\
(forall s.
     s SUBSET fld l /\ ~(s = {})
     ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))) by REWRITE_TAC [woset; toset; GSYM CONJ_ASSOC];
|miz}));;

let WQOSET = Miz3_inline.prove
 (`!l:A->A->bool.
        wqoset l <=>
        (!x y z. l x y /\ l y z ==> l x z) /\
        (!s. s SUBSET fld l
             ==> ?t. FINITE t /\
                     t SUBSET s /\
                     !y. y IN s ==> ?x. x IN t /\ l x y)`,
  ("@binding:Library/wo.ml:258:4:WQOSET:0", {miz|!(l:A->A->bool). (wqoset l <=>
(forall x y z. l x y /\ l y z ==> l x z) /\
(forall s.
     s SUBSET fld l
     ==> (exists t.
              FINITE t /\
              t SUBSET s /\
              (forall y. y IN s ==> (exists x. x IN t /\ l x y)))))
proof
  let l be A->A->bool;
  now [forward]
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall s.
         s SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) [hyp];
    forall x. x IN fld l ==> l x x [part] by MESON_TAC, hyp;
    forall x y z. l x y /\ l y z ==> l x z [part2] by MESON_TAC, hyp;
    forall s.
        s SUBSET fld l
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 (forall y. y IN s ==> (exists x. x IN t /\ l x y))) [part3] by MESON_TAC, hyp;
    thus (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall s.
         s SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) by ASM_REWRITE_TAC [], part2, part3;
  end;
  now [backward]
    assume (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall s.
         s SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) [hyp2];
    forall x y z. l x y /\ l y z ==> l x z [part4] by MESON_TAC, hyp2;
    forall s.
        s SUBSET fld l
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 (forall y. y IN s ==> (exists x. x IN t /\ l x y))) [part5] by MESON_TAC, hyp2;
    thus (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall s.
         s SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET s /\
                  (forall y. y IN s ==> (exists x. x IN t /\ l x y))))
    proof
      forall x. x IN fld l ==> l x x [sufficient2]
      proof
        let x be A;
        assume x IN fld l [hyp3];
        {x} SUBSET fld l
        ==> (exists t.
                 FINITE t /\
                 t SUBSET {x} /\
                 (forall y. y IN {x} ==> (exists x. x IN t /\ l x y))) [fact] by SPEC `{x:A}`, part5;
        ({x} SUBSET fld l
         ==> (exists t.
                  FINITE t /\
                  t SUBSET {x} /\
                  (forall y. y IN {x} ==> (exists x. x IN t /\ l x y))))
        ==> l x x [sufficient3] by ASM SET_TAC [], part4, hyp3;
      qed by MATCH_MP_TAC, sufficient3, fact;
    qed by ASM_REWRITE_TAC [], part4, part5, sufficient2;
  end;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall s.
       s SUBSET fld l
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) <=>
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall s.
       s SUBSET fld l
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                (forall y. y IN s ==> (exists x. x IN t /\ l x y)))) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [wqoset], sufficient;
|miz}));;

let WQOSET_QOSET = Miz3_inline.prove
 (`!l:A->A->bool.
       wqoset l <=>
       qoset l /\
       !s. s SUBSET fld l
           ==> ?t. FINITE t /\ t SUBSET s /\
                   !y. y IN s ==> ?x. x IN t /\ l x y`,
  ("@binding:Library/wo.ml:271:4:WQOSET_QOSET:0", {miz|!(l:A->A->bool). (wqoset l <=>
qoset l /\
(forall s.
     s SUBSET fld l
     ==> (exists t.
              FINITE t /\
              t SUBSET s /\
              (forall y. y IN s ==> (exists x. x IN t /\ l x y))))) by REWRITE_TAC [wqoset; qoset; GSYM CONJ_ASSOC];
|miz}));;

let WOSET_POSET = Miz3_inline.prove
 (`!l:A->A->bool.
       woset l <=>
       poset l /\
       !s. s SUBSET fld l /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> l x y`,
  ("@binding:Library/wo.ml:280:4:WOSET_POSET:0", {miz|!(l:A->A->bool). (woset l <=>
poset l /\
(forall s.
     s SUBSET fld l /\ ~(s = {})
     ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))))
proof
  let l be A->A->bool;
  now [forward]
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp];
    forall x. x IN fld l ==> l x x [part] by MESON_TAC, hyp;
    forall x y z. l x y /\ l y z ==> l x z [part2] by MESON_TAC, hyp;
    forall x y. l x y /\ l y x ==> x = y [part3] by MESON_TAC, hyp;
    forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [part4] by MESON_TAC, hyp;
    forall s.
        s SUBSET fld l /\ ~(s = {})
        ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [part5] by MESON_TAC, hyp;
    thus ((forall x. x IN fld l ==> l x x) /\
     (forall x y z. l x y /\ l y z ==> l x z) /\
     (forall x y. l x y /\ l y x ==> x = y)) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) by ASM_REWRITE_TAC [], part, part2, part3, part5;
  end;
  now [backward]
    assume ((forall x. x IN fld l ==> l x x) /\
     (forall x y z. l x y /\ l y z ==> l x z) /\
     (forall x y. l x y /\ l y x ==> x = y)) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp2];
    forall x. x IN fld l ==> l x x [part6] by MESON_TAC, hyp2;
    forall x y z. l x y /\ l y z ==> l x z [part7] by MESON_TAC, hyp2;
    forall x y. l x y /\ l y x ==> x = y [part8] by MESON_TAC, hyp2;
    forall s.
        s SUBSET fld l /\ ~(s = {})
        ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [part9] by MESON_TAC, hyp2;
    thus (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))
    proof
      forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [sufficient2]
      proof
        let x y be A;
        assume x IN fld l /\ y IN fld l [hyp3];
        x IN fld l [part10] by MESON_TAC, hyp3;
        y IN fld l [part11] by MESON_TAC, hyp3;
        {x, y} SUBSET fld l /\ ~({x, y} = {})
        ==> (exists x'. x' IN {x, y} /\ (forall y'. y' IN {x, y} ==> l x' y')) [fact] by SPEC (parse_term "{x:A,y}"), part9;
        ({x, y} SUBSET fld l /\ ~({x, y} = {})
         ==> (exists x'. x' IN {x, y} /\ (forall y'. y' IN {x, y} ==> l x' y')))
        ==> l x y \/ l y x [sufficient3] by ASM SET_TAC [], part6, part7, part8, part10, part11;
      qed by MATCH_MP_TAC, sufficient3, fact;
    qed by ASM_REWRITE_TAC [], part6, part7, part8, part9, sufficient2;
  end;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) <=>
  ((forall x. x IN fld l ==> l x x) /\
   (forall x y z. l x y /\ l y z ==> l x z) /\
   (forall x y. l x y /\ l y x ==> x = y)) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [woset; poset], sufficient;
|miz}));;

let WOSET = Miz3_inline.prove
 (`!l:A->A->bool.
       woset l <=>
       (!x y. l x y /\ l y x ==> x = y) /\
       !s. s SUBSET fld l /\ ~(s = {}) ==> ?x. x IN s /\ !y. y IN s ==> l x y`,
  ("@binding:Library/wo.ml:290:4:WOSET:0", {miz|!(l:A->A->bool). (woset l <=>
(forall x y. l x y /\ l y x ==> x = y) /\
(forall s.
     s SUBSET fld l /\ ~(s = {})
     ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))))
proof
  let l be A->A->bool;
  now [forward]
    assume (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp];
    forall x. x IN fld l ==> l x x [part] by MESON_TAC, hyp;
    forall x y z. l x y /\ l y z ==> l x z [part2] by MESON_TAC, hyp;
    forall x y. l x y /\ l y x ==> x = y [part3] by MESON_TAC, hyp;
    forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [part4] by MESON_TAC, hyp;
    forall s.
        s SUBSET fld l /\ ~(s = {})
        ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [part5] by MESON_TAC, hyp;
    thus (forall x y. l x y /\ l y x ==> x = y) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) by ASM_REWRITE_TAC [], part3, part5;
  end;
  now [backward]
    assume (forall x y. l x y /\ l y x ==> x = y) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [hyp2];
    forall x y. l x y /\ l y x ==> x = y [part6] by MESON_TAC, hyp2;
    forall s.
        s SUBSET fld l /\ ~(s = {})
        ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [part7] by MESON_TAC, hyp2;
    thus (forall x. x IN fld l ==> l x x) /\
    (forall x y z. l x y /\ l y z ==> l x z) /\
    (forall x y. l x y /\ l y x ==> x = y) /\
    (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
    (forall s.
         s SUBSET fld l /\ ~(s = {})
         ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)))
    proof
      (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
      ==> (forall x. x IN fld l ==> l x x) [branch] by MESON_TAC [], part6, part7;
      forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [branch2]
      proof
        let x y be A;
        assume x IN fld l /\ y IN fld l [hyp3];
        x IN fld l [part8] by MESON_TAC, hyp3;
        y IN fld l [part9] by MESON_TAC, hyp3;
        {x, y} SUBSET fld l /\ ~({x, y} = {})
        ==> (exists x'. x' IN {x, y} /\ (forall y'. y' IN {x, y} ==> l x' y')) [fact] by SPEC (parse_term "{x:A,y}"), part7;
        ({x, y} SUBSET fld l /\ ~({x, y} = {})
         ==> (exists x'. x' IN {x, y} /\ (forall y'. y' IN {x, y} ==> l x' y')))
        ==> l x y \/ l y x [sufficient4] by ASM SET_TAC [], part6, part8, part9;
      qed by MATCH_MP_TAC, sufficient4, fact;
      forall x y z. l x y /\ l y z ==> l x z [branch3]
      proof
        let x y z be A;
        assume l x y /\ l y z [hyp4];
        l x y [part10] by MESON_TAC, hyp4;
        l y z [part11] by MESON_TAC, hyp4;
        {x, y, z} SUBSET fld l /\ ~({x, y, z} = {})
        ==> (exists x'.
                 x' IN {x, y, z} /\ (forall y'. y' IN {x, y, z} ==> l x' y')) [fact2] by SPEC (parse_term "{x:A,y,z}"), part7;
        ({x, y, z} SUBSET fld l /\ ~({x, y, z} = {})
         ==> (exists x'.
                  x' IN {x, y, z} /\ (forall y'. y' IN {x, y, z} ==> l x' y')))
        ==> l x z [sufficient5] by (REWRITE_TAC [fld] THEN ASM SET_TAC []), part6, part10, part11;
      qed by MATCH_MP_TAC, sufficient5, fact2;
      ((forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
       ==> (forall x. x IN fld l ==> l x x)) /\
      (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
      (forall x y z. l x y /\ l y z ==> l x z) [sufficient3] by REPEAT CONJ_TAC, part6, part7, branch, branch2, branch3;
      (forall x. x IN fld l ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) /\
      (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [sufficient2] by MATCH_MP_TAC (TAUT (parse_term "(r ==> p) /\\ r /\\ q ==> p /\\ q /\\ r")), sufficient3;
    qed by ASM_REWRITE_TAC [], part6, part7, sufficient2;
  end;
  (forall x. x IN fld l ==> l x x) /\
  (forall x y z. l x y /\ l y z ==> l x z) /\
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) <=>
  (forall x y. l x y /\ l y x ==> x = y) /\
  (forall s.
       s SUBSET fld l /\ ~(s = {})
       ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [woset], sufficient;
|miz}));;

let WOSET_WF = Miz3_inline.prove
 (`!l:A->A->bool.
        woset l <=>
        (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
        WF(properly l)`,
  ("@binding:Library/wo.ml:306:4:WOSET_WF:0", {miz|!(l:A->A->bool). (woset l <=>
(forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
WF (properly l))
proof
  let l be A->A->bool;
  (woset l ==> (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)) /\
  ((forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
   ==> (woset l <=> WF (properly l))) [sufficient]
  proof
    thus woset l ==> (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) by SIMP_TAC [woset];
    thus (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
    ==> (woset l <=> WF (properly l))
    proof
      assume forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [hyp];
      (WF (\x y. l x y /\ ~(x = y))
       ==> (forall x y. l x y /\ l y x ==> x = y)) /\
      ((forall x y. l x y /\ l y x ==> x = y)
       ==> (WF (\x y. l x y /\ ~(x = y)) <=>
            (forall s.
                 s SUBSET fld l /\ ~(s = {})
                 ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))))) [sufficient4]
      proof
        thus WF (\x y. l x y /\ ~(x = y)) ==> (forall x y. l x y /\ l y x ==> x = y) by (DISCH_THEN ((o) MP_TAC (MATCH_MP WF_ANTISYM)) THEN MESON_TAC []), hyp;
        thus (forall x y. l x y /\ l y x ==> x = y)
        ==> (WF (\x y. l x y /\ ~(x = y)) <=>
             (forall s.
                  s SUBSET fld l /\ ~(s = {})
                  ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))))
        proof
          assume forall x y. l x y /\ l y x ==> x = y [hyp2];
          now [forward]
            assume forall P.
                (exists x. P x)
                ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y)) [hyp3];
            thus forall s.
                s SUBSET fld l /\ ~(s = {})
                ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))
            proof
              let s be A->bool;
              assume s SUBSET fld l /\ ~(s = {}) [hyp4];
              (exists x. (\x. x IN s) x)
              ==> (exists x.
                       (\x. x IN s) x /\
                       (forall y. l y x /\ ~(y = x) ==> ~(\x. x IN s) y)) [fact] by SPEC `\x:A. x IN s`, hyp3;
              ((exists x. (\x. x IN s) x)
               ==> (exists x.
                        (\x. x IN s) x /\
                        (forall y. l y x /\ ~(y = x) ==> ~(\x. x IN s) y)))
              ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [sufficient6] by ASM SET_TAC [], hyp, hyp2, hyp4;
            qed by MATCH_MP_TAC, sufficient6, fact;
          end;
          now [backward]
            assume forall s.
                s SUBSET fld l /\ ~(s = {})
                ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y)) [hyp5];
            thus forall P.
                (exists x. P x)
                ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y))
            proof
              let P be A->bool;
              assume exists x. P x [hyp6];
              {x | x IN fld l /\ P x} SUBSET fld l /\ ~({x | x IN fld l /\ P x} = {})
              ==> (exists x.
                       x IN {x | x IN fld l /\ P x} /\
                       (forall y. y IN {x | x IN fld l /\ P x} ==> l x y)) [fact2] by SPEC `{x:A | x IN fld l /\ P x}`, hyp5;
              now [sufficient9]
                assume forall x y.
                    x IN {x | exists y. l x y \/ l y x} /\
                    y IN {x | exists y. l x y \/ l y x}
                    ==> l x y \/ l y x [hyp7];
                thus ({x | x IN {x | exists y. l x y \/ l y x} /\ P x} SUBSET
                 {x | exists y. l x y \/ l y x} /\
                 ~({x | x IN {x | exists y. l x y \/ l y x} /\ P x} = {})
                 ==> (exists x.
                          x IN {x | x IN {x | exists y. l x y \/ l y x} /\ P x} /\
                          (forall y.
                               y IN {x | x IN {x | exists y. l x y \/ l y x} /\ P x}
                               ==> l x y)))
                ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y)) by ASM SET_TAC [], hyp7, hyp2, hyp6;
              end;
              ({x | x IN {x | exists y. l x y \/ l y x} /\ P x} SUBSET
               {x | exists y. l x y \/ l y x} /\
               ~({x | x IN {x | exists y. l x y \/ l y x} /\ P x} = {})
               ==> (exists x.
                        x IN {x | x IN {x | exists y. l x y \/ l y x} /\ P x} /\
                        (forall y.
                             y IN {x | x IN {x | exists y. l x y \/ l y x} /\ P x}
                             ==> l x y)))
              ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y)) [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [fld]), hyp, hyp2, hyp6, sufficient9;
              ({x | x IN fld l /\ P x} SUBSET fld l /\
               ~({x | x IN fld l /\ P x} = {})
               ==> (exists x.
                        x IN {x | x IN fld l /\ P x} /\
                        (forall y. y IN {x | x IN fld l /\ P x} ==> l x y)))
              ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y)) [sufficient7] by REWRITE_TAC [fld], sufficient8;
            qed by MATCH_MP_TAC, sufficient7, fact2;
          end;
          (forall P.
               (exists x. P x)
               ==> (exists x. P x /\ (forall y. l y x /\ ~(y = x) ==> ~P y))) <=>
          (forall s.
               s SUBSET fld l /\ ~(s = {})
               ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) [sufficient5] by EQ_TAC, forward, backward;
        qed by REWRITE_TAC [WF], sufficient5;
      end;
      (WF (properly l) ==> (forall x y. l x y /\ l y x ==> x = y)) /\
      ((forall x y. l x y /\ l y x ==> x = y)
       ==> (WF (properly l) <=>
            (forall s.
                 s SUBSET fld l /\ ~(s = {})
                 ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))))) [sufficient3] by REWRITE_TAC [properly], sufficient4;
      (forall x y. l x y /\ l y x ==> x = y) /\
      (forall s.
           s SUBSET fld l /\ ~(s = {})
           ==> (exists x. x IN s /\ (forall y. y IN s ==> l x y))) <=>
      WF (properly l) [sufficient2] by MATCH_MP_TAC
        (TAUT `(p ==> q) /\ (q ==> (p <=> r)) ==> (q /\ r <=> p)`), sufficient3;
    qed by REWRITE_TAC [WOSET], sufficient2;
  end;
qed by MATCH_MP_TAC
  (TAUT `(p ==> q) /\ (q ==> (p <=> r)) ==> (p <=> q /\ r)`), sufficient;
|miz}));;

let WOSET_IMP_WQOSET = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==> wqoset l`,
  ("@binding:Library/wo.ml:325:4:WOSET_IMP_WQOSET:0", {miz|(!(l :A->A->bool). woset l ==> wqoset l) [1]
proof
  let l be A->A->bool;
  (!s.
       s SUBSET fld l /\ ~(s = {})
       ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
  ==> (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
  ==> (!x y. l x y /\ l y x ==> x = y)
  ==> (!x y z. l x y /\ l y z ==> l x z)
  ==> (!x. x IN fld l ==> l x x)
  ==> (!x. x IN fld l ==> l x x) /\
      (!x y z. l x y /\ l y z ==> l x z) /\
      (!s.
           s SUBSET fld l
           ==> (?t.
                    FINITE t /\
                    t SUBSET s /\
                    (!y. y IN s ==> (?x. x IN t /\ l x y)))) [2]
  proof
    assume !s.
               s SUBSET fld l /\ ~(s = {})
               ==> (?x. x IN s /\ (!y. y IN s ==> l x y)) [3];
    assume !x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x [4];
    assume !x y. l x y /\ l y x ==> x = y [5];
    assume !x y z. l x y /\ l y z ==> l x z [6];
    assume !x. x IN fld l ==> l x x [7];
    !s.
    s SUBSET fld l
    ==> (?t.
       FINITE t /\ t SUBSET s /\ (!y. y IN s ==> (?x. x IN t /\ l x y))) [8]
    proof
      let s be A->bool;
      s SUBSET fld l
      ==> (?t.
               FINITE t /\
               t SUBSET s /\
               (!y. y IN s ==> (?x. x IN t /\ l x y))) [9]
      proof
        assume s SUBSET fld l [10];
        s = {}
        ==> (?t.
                 FINITE t /\
                 t SUBSET s /\
                 (!y. y IN s ==> (?x. x IN t /\ l x y))) [11]
        proof
          assume s = {} [12];
          (?(t :A->bool). FINITE t /\ t SUBSET {}) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_EMPTY; SUBSET_EMPTY]),7,6,5,4,3,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY]),7,6,5,4,3,10,12,13;
        ~(s = {})
        ==> (?t.
                 FINITE t /\
                 t SUBSET s /\
                 (!y. y IN s ==> (?x. x IN t /\ l x y))) [14]
        proof
          assume ~(s = {}) [15];
          !x.
              (!y. y IN s ==> l x y)
              ==> x IN s
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))) [16]
          proof
            let x be A;
            assume !y. y IN s ==> l x y [17];
            assume x IN s [18];
            {x} SUBSET s /\ (!y. y IN s ==> (?x'. x' IN {x} /\ l x' y)) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),7,6,5,4,10,15,18,17;
            FINITE {x} /\
            {x} SUBSET s /\
            (!y. y IN s ==> (?x'. x' IN {x} /\ l x' y)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_SING]),7,6,5,4,10,15,18,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:A}")),7,6,5,4,10,15,18,17,20;
          (?x. x IN s /\ (!y. y IN s ==> l x y))
          ==> (?t.
                   FINITE t /\
                   t SUBSET s /\
                   (!y. y IN s ==> (?x. x IN t /\ l x y))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC)),7,6,5,4,10,15,16;
          (s SUBSET fld l /\ ~(s = {})
           ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
          ==> (?t.
                   FINITE t /\
                   t SUBSET s /\
                   (!y. y IN s ==> (?x. x IN t /\ l x y))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,10,15,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),7,6,5,4,3,10,15,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),7,6,5,4,3,10,11,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),7,6,5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,3,8;
  (!x. x IN fld l ==> l x x) /\
  (!x y z. l x y /\ l y z ==> l x z) /\
  (!x y. l x y /\ l y x ==> x = y) /\
  (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
  (!s.
       s SUBSET fld l /\ ~(s = {})
       ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
  ==> (!x. x IN fld l ==> l x x) /\
      (!x y z. l x y /\ l y z ==> l x z) /\
      (!s.
           s SUBSET fld l
           ==> (?t.
                    FINITE t /\
                    t SUBSET s /\
                    (!y. y IN s ==> (?x. x IN t /\ l x y)))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [woset; wqoset]),23;
|miz}));;

let WQOSET_SUPERSET = Miz3_inline.prove
 (`!l m:A->A->bool.
        wqoset l /\
        qoset m /\
        fld m SUBSET fld l /\
        (!x y. l x y ==> m x y)
        ==> wqoset m`,
  ("@binding:Library/wo.ml:336:4:WQOSET_SUPERSET:0", {miz|!(l:A->A->bool) m. (wqoset l /\
qoset m /\
fld m SUBSET fld l /\
(forall x y. l x y ==> m x y)
==> wqoset m)
proof
  let l m be A->A->bool;
  (qoset l /\
   (forall s.
        s SUBSET fld l
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 (forall y. y IN s ==> (exists x. x IN t /\ l x y))))) /\
  qoset m /\
  fld m SUBSET fld l /\
  (forall x y. l x y ==> m x y)
  ==> qoset m /\
      (forall s.
           s SUBSET fld m
           ==> (exists t.
                    FINITE t /\
                    t SUBSET s /\
                    (forall y. y IN s ==> (exists x. x IN t /\ m x y)))) [sufficient]
  proof
    assume (qoset l /\
     (forall s.
          s SUBSET fld l
          ==> (exists t.
                   FINITE t /\
                   t SUBSET s /\
                   (forall y. y IN s ==> (exists x. x IN t /\ l x y))))) /\
    qoset m /\
    fld m SUBSET fld l /\
    (forall x y. l x y ==> m x y) [hyp];
    qoset l [part] by MESON_TAC, hyp;
    forall s.
        s SUBSET fld l
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 (forall y. y IN s ==> (exists x. x IN t /\ l x y))) [part2] by MESON_TAC, hyp;
    qoset m [part3] by MESON_TAC, hyp;
    fld m SUBSET fld l [part4] by MESON_TAC, hyp;
    forall x y. l x y ==> m x y [part5] by MESON_TAC, hyp;
    forall s.
        s SUBSET fld m
        ==> (exists t.
                 FINITE t /\
                 t SUBSET s /\
                 (forall y. y IN s ==> (exists x. x IN t /\ m x y))) [sufficient2]
    proof
      let s be A->bool;
      s SUBSET fld l
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               (forall y. y IN s ==> (exists x. x IN t /\ l x y))) [fact] by SPEC `s:A->bool`, part2;
      (s SUBSET fld l
       ==> (exists t.
                FINITE t /\
                t SUBSET s /\
                (forall y. y IN s ==> (exists x. x IN t /\ l x y))))
      ==> s SUBSET fld m
      ==> (exists t.
               FINITE t /\
               t SUBSET s /\
               (forall y. y IN s ==> (exists x. x IN t /\ m x y))) [sufficient3] by ASM SET_TAC [], part, part3, part4, part5;
    qed by MATCH_MP_TAC, sufficient3, fact;
  qed by ASM_REWRITE_TAC [], part, part2, part3, part4, part5, sufficient2;
qed by REWRITE_TAC [WQOSET_QOSET], sufficient;
|miz}));;

let [WQOSET_NOBAD; WQOSET_NOBAD_SUBSEQ; WQOSET_ANTICHAIN] =
  [(Miz3_inline.theorem "@binding:Library/wo.ml:347:5:WQOSET_NOBAD:0" {miz|(!(l :A->A->bool).
 wqoset l =
 (qoset l /\
  (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))))) [1]
proof
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  !m n.
                      (m < n ==> r m < r n) /\
                      (m <= n ==> l (x (r m)) (x (r n)))))) /\
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [2]
  proof
    let l be A->A->bool;
    (!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [3]
    proof
      assume !x. x IN fld l ==> l x x [4];
      (!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [5]
      proof
        assume !x y z. l x y /\ l y z ==> l x z [6];
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y))))
        ==> (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) [7]
        proof
          assume !s.
                     s SUBSET fld l
                     ==> (?t.
                              FINITE t /\
                              t SUBSET s /\
                              (!y. y IN s ==> (?x. x IN t /\ l x y))) [8];
          !x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [9]
          proof
            let x be num->A;
            (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [10]
            proof
              assume !n. x n IN fld l [11];
              IMAGE x (:num) SUBSET fld l [12]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,6,11;
              (?t.
                   (?a. !x. x IN t ==> x <= a) /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [13]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_SUC_LE]),4,6,11;
              (?t.
                   FINITE t /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [14]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_FINITE]),4,6,11,13;
              (?t.
                   FINITE t /\
                   t SUBSET (:num) /\
                   (!y.
                        y IN IMAGE x (:num)
                        ==> (?x'. x' IN IMAGE x t /\ l x' y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; EXISTS_IN_IMAGE; SUBSET_UNIV; IN_UNIV]),4,6,11,14;
              (?t.
                   FINITE t /\
                   t SUBSET IMAGE x (:num) /\
                   (!y. y IN IMAGE x (:num) ==> (?x. x IN t /\ l x y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_FINITE_SUBSET_IMAGE]),4,6,11,15;
              (IMAGE x (:num) SUBSET fld l
               ==> (?t.
                        FINITE t /\
                        t SUBSET IMAGE x (:num) /\
                        (!y.
                             y IN IMAGE x (:num)
                             ==> (?x. x IN t /\ l x y))))
              ==> (?i j. i < j /\ l (x i) (x j)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,6,11,12,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) (:num)")))),4,6,8,11,17;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,8,9;
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
        ==> (!x.
                 (!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n))))) [18]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?i j. i < j /\ l (x i) (x j)) [19];
          !x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [20]
          proof
            let x be num->A;
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))) [21]
            proof
              assume !n. x n IN fld l [22];
              !r.
                  ~((!m n. m < n ==> r m < r n) /\
                    IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}) [23]
              proof
                let r be num->num;
                IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}
                ==> (!m n. m < n ==> r m < r n)
                ==> F [24]
                proof
                  assume IMAGE r (:num) =
                         {n | !p. n < p ==> ~l (x n) (x p)} [25];
                  assume !m n. m < n ==> r m < r n [26];
                  ~(?i j. i < j /\ l (x (r i)) (x (r j))) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,22,26,25;
                  ((!n. (x o r) n IN fld l)
                   ==> (?i j. i < j /\ l ((x o r) i) ((x o r) j)))
                  ==> F [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM]),4,6,22,26,25,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:num->A) o (r:num->num)")))),4,6,19,22,26,25,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,24;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)} [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE_ENUMERATE_EQ; NOT_EXISTS_THM]),4,6,19,22,23;
              !p.
                  (!x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [30]
              proof
                let p be num;
                assume !x'.
                           (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p [31];
                !n. ?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1)) [32]
                proof
                  let n be num;
                  !q.
                      n + p + 1 < q /\ l (x (n + p + 1)) (x q)
                      ==> n < q - (p + 1) /\
                          l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [33]
                  proof
                    let q be num;
                    n + p + 1 < q ==> n < q - (p + 1) [34]
                    proof
                      assume n + p + 1 < q [35];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,35;
                    n + p + 1 < q
                    ==> l (x (n + p + 1)) (x q) =
                        l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [36]
                    proof
                      assume n + p + 1 < q [37];
                      q = q - (p + 1) + p + 1 [38]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,37;
                      x q = x (q - (p + 1) + p + 1) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,38;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,39;
                    (n + p + 1 < q ==> n < q - (p + 1)) /\
                    (n + p + 1 < q
                     ==> l (x (n + p + 1)) (x q) =
                         l (x (n + p + 1)) (x (q - (p + 1) + p + 1))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,19,22,34,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(p ==> q) /\\ (p ==> (r <=> s)) ==> p /\\ r ==> q /\\ s"))),4,6,19,22,40;
                  !p''.
                      n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                      ==> n < p'' - (p + 1) /\
                          l (x (n + p + 1)) (x (p'' - (p + 1) + p + 1)) [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),4,6,19,22,33;
                  ?p'.
                      !p''.
                          n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                          ==> n < p'' - (p' + 1) /\
                              l (x (n + p + 1))
                              (x (p'' - (p' + 1) + p + 1)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),4,6,19,22,41;
                  (?p'. n + p + 1 < p' /\ l (x (n + p + 1)) (x p'))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "!p. (!m. P m ==> Q(m - (p + 1))) ==> (?m. P m) ==> (?m. Q m)"))),4,6,19,22,42;
                  (~(n + p + 1 <= p)
                   ==> ~(!p'.
                             n + p + 1 < p'
                             ==> ~l (x (n + p + 1)) (x p')))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_FORALL_THM; NOT_IMP; ARITH_RULE (parse_term "~(n + p + 1 <= p)")]),4,6,19,22,43;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]))
     (SPEC (parse_term "n + p + 1")))),4,6,19,22,31,44;
                !x'. ?y. x' < y /\ l (x (x' + p + 1)) (x (y + p + 1)) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),4,6,19,22,31,32;
                (?(a :num). T) /\
                (!(n :num) x'.
                     T
                     ==> (?y.
                              T /\
                              x' < y /\
                              l (x (x' + p + 1)) (x (y + p + 1)))) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,6,19,22,31,45;
                ?t.
                    (!(n :num). T) /\
                    (!(n :num).
                         t (n :num) < t (SUC (n :num)) /\
                         l (x (t (n :num) + p + 1))
                         (x (t (SUC (n :num)) + p + 1))) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DEPENDENT_CHOICE),4,6,19,22,31,46;
                !t.
                    (!n.
                         t n < t (SUC n) /\
                         l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                    ==> (?r.
                             (!m n. m < n ==> r m < r n) /\
                             (!m n. m <= n ==> l (x (r m)) (x (r n)))) [48]
                proof
                  let t be num->num;
                  (!n.
                       t n < t (SUC n) /\
                       l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [49]
                  proof
                    assume !n.
                               t n < t (SUC n) /\
                               l (x (t n + p + 1))
                               (x (t (SUC n) + p + 1)) [50];
                    !x y z. t x < t y /\ t y < t z ==> t x < t z [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),4,6,19,22,31,50;
                    (!x y z.
                         t x + p + 1 < t y + p + 1 /\
                         t y + p + 1 < t z + p + 1
                         ==> t x + p + 1 < t z + p + 1) /\
                    (!n. t n + p + 1 < t (SUC n) + p + 1) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),4,6,19,22,31,50,51;
                    !m n. m < n ==> t m + p + 1 < t n + p + 1 [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,19,22,31,50,52;
                    !x'. l (x (t x' + p + 1)) (x (t x' + p + 1)) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,19,22,31,50;
                    (!x'. l (x (t x' + p + 1)) (x (t x' + p + 1))) /\
                    (!x' y z.
                         l (x (t x' + p + 1)) (x (t y + p + 1)) /\
                         l (x (t y + p + 1)) (x (t z + p + 1))
                         ==> l (x (t x' + p + 1)) (x (t z + p + 1))) /\
                    (!n. l (x (t n + p + 1)) (x (t (SUC n) + p + 1))) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,19,22,31,50,54;
                    !m n.
                        m <= n
                        ==> l (x (t m + p + 1)) (x (t n + p + 1)) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LE),4,6,19,22,31,50,55;
                    (!m n. m < n ==> t m + p + 1 < t n + p + 1) /\
                    (!m n.
                         m <= n
                         ==> l (x (t m + p + 1)) (x (t n + p + 1))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,19,22,31,50,53,56;
                    (!m n.
                         m < n
                         ==> (\i. t i + p + 1) m < (\i. t i + p + 1) n) /\
                    (!m n.
                         m <= n
                         ==> l (x ((\i. t i + p + 1) m))
                             (x ((\i. t i + p + 1) n))) [58]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,6,19,22,31,50,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. (t:num->num) i + p + 1")),4,6,19,22,31,50,58;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,31,49;
                (?t.
                     (!(n :num). T) /\
                     (!(n :num).
                          t (n :num) < t (SUC (n :num)) /\
                          l (x (t (n :num) + p + 1))
                          (x (t (SUC (n :num)) + p + 1))))
                ==> (?r.
                         (!m (n :num).
                              m < (n :num) ==> r m < r (n :num)) /\
                         (!m (n :num).
                              m <= (n :num)
                              ==> l (x (r m)) (x (r (n :num))))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,6,19,22,31,48;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t:num->num.\n        (!n:num. T) /\\\n        (!n. t n < t (SUC n) /\\\n             (l:A->A->bool) (x(t n + p + 1)) (x(t(SUC n) + p + 1)))")
  MP_TAC),4,6,19,22,31,47,59;
              (?a. !x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= a)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "p:num"))),4,6,19,22,30;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)}
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE; num_FINITE; IN_ELIM_THM]),4,6,19,22,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~INFINITE {n | !p. n < p ==> ~l ((x:num->A) n) (x p)}") MP_TAC),4,6,19,22,29,61;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,19,20;
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))))
        ==> WF (strictly l) /\
            (!s.
                 s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                 ==> FINITE s) [62]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!m n. m <= n ==> l (x (r m)) (x (r n)))) [63];
          !x.
              ~((!n. l (x (SUC n)) (x n)) /\
                (!n. ~l (x n) (x (SUC n)))) [64]
          proof
            let x be num->A;
            (!n. ~l (x n) (x (SUC n)))
            ==> (!n. l (x (SUC n)) (x n))
            ==> F [65]
            proof
              assume !n. ~l (x n) (x (SUC n)) [66];
              assume !n. l (x (SUC n)) (x n) [67];
              (!x' y z.
                   (l (x y) (x x') /\ ~l (x x') (x y)) /\
                   l (x z) (x y) /\
                   ~l (x y) (x z)
                   ==> l (x z) (x x') /\ ~l (x x') (x z)) /\
              (!n. l (x (SUC n)) (x n) /\ ~l (x n) (x (SUC n))) [68]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,63,67,66;
              !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,63,67,66,68;
              (!m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n)) ==> F [70]
              proof
                assume !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [71];
                (!n. ?y. l (x n) y \/ l y (x n)) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [72]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < SUC n"); LT_IMP_LE]),4,6,67,66,71;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [fld; IN_ELIM_THM; NOT_IMP]),4,6,67,66,71,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,67,66,71,73;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m n:num. m < n ==> (l:A->A->bool) (x n) (x m) /\\ ~l (x m) (x n)")
  ASSUME_TAC),4,6,63,67,66,69,70;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,6,63,65;
          !s.
              ~((!n. l (s (SUC n)) (s n)) /\
                (!n. ~l (s n) (s (SUC n)))) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,64;
          WF (strictly l) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [WF_DCHAIN; strictly; NOT_EXISTS_THM; FORALL_AND_THM]),4,6,63,74;
          !s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s [76]
          proof
            let s be A->bool;
            (!(x :num->A).
             (!x'. x x' IN s) /\ (!x' y. (x x' = x y) = x' = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [77]
            proof
              let x be num->A;
              pairwise (\x y. ~l x y) s
              ==> s SUBSET fld l
              ==> (!x' y. (x x' = x y) = x' = y)
              ==> (!x'. x x' IN s)
              ==> F [78]
              proof
                assume pairwise (\x y. ~l x y) s [79];
                assume s SUBSET fld l [80];
                assume !x' y. (x x' = x y) = x' = y [81];
                assume !x'. x x' IN s [82];
                !n. x n IN fld l [83]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,82,81,80,79;
                !r n.
                    (n <= SUC n ==> l (x (r n)) (x (r (SUC n))))
                    ==> (n < SUC n ==> r n < r (SUC n))
                    ==> F [84]
                proof
                  let r be num->num;
                  let n be num;
                  r n < r (SUC n) ==> l (x (r n)) (x (r (SUC n))) ==> F [85]
                  proof
                    assume r n < r (SUC n) [86];
                    assume l (x (r n)) (x (r (SUC n))) [87];
                    (x (r n) IN s /\
                     x (r (SUC n)) IN s /\
                     ~(x (r n) = x (r (SUC n)))
                     ==> (\x y. ~l x y) (x (r n)) (x (r (SUC n))))
                    ==> F [88]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_IMP_NE])),4,6,82,81,80,87,86;
                    (!x y.
                         x IN s /\ y IN s /\ ~(x = y)
                         ==> (\x y. ~l x y) x y)
                    ==> F [89] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "(x:num->A)(r(n:num))";
        parse_term "(x:num->A)(r(SUC n))"])))),4,6,82,81,80,87,86,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [pairwise]))),4,6,82,81,80,79,87,86,89;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ ANTS_TAC [ARITH_TAC; DISCH_TAC])),4,6,82,81,80,79,85;
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:num->num")
     (CONJUNCTS_THEN
        ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "SUC n"]))))),4,6,82,81,80,79,84;
                (!n. x n IN fld l) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,82,81,80,79,83,90;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,6,82,81,80,79,91;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,82,81,80,79,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,6,63,78;
            (!(f :num->A).
             (!x. f x IN s) /\ (!x y. (f x = f y) = x = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,77;
            (?(f :num->A).
             (!x. f x IN s) /\ (!x y. f x = f y ==> x = y))
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INJECTIVE_ALT; LEFT_IMP_EXISTS_THM]),4,6,63,93;
            ~FINITE s
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [INFINITE] INFINITE_ENUMERATE_SUBSET]),4,6,63,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),4,6,63,95;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,63,75,76;
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> WF (strictly l)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [96]
        proof
          assume !s.
                     s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                     ==> FINITE s [97];
          assume WF (strictly l) [98];
          !s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))) [99]
          proof
            let s be A->bool;
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))) [100]
            proof
              assume s SUBSET fld l [101];
              (!t.
                   FINITE t /\ t SUBSET s
                   ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))))
              ==> F [102]
              proof
                assume !t.
                           FINITE t /\ t SUBSET s
                           ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))) [103];
                !x g n y.
                    (!z. z < n ==> x z = g z)
                    ==> (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}}
                              ==> ~(l z y /\ ~l y z))) =
                        (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (g m) y}}
                              ==> ~(l z y /\ ~l y z))) [104]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),4,6,98,97,101,103;
                !n x.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [105]
                proof
                  let n be num;
                  let x be num->A;
                  (!z.
                       z < n
                       ==> (x z IN s /\ ~(?m. m < z /\ l (x m) (x z))) /\
                           (!z'.
                                z' IN s /\ ~(?m. m < z /\ l (x m) z')
                                ==> ~(l z' (x z) /\ ~l (x z) z')))
                  ==> (?y.
                           (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                           (!z.
                                z IN s /\ ~(?m. m < n /\ l (x m) z)
                                ==> ~(l z y /\ ~l y z))) [106]
                  proof
                    assume !z.
                               z < n
                               ==> (x z IN s /\
                                    ~(?m. m < z /\ l (x m) (x z))) /\
                                   (!z'.
                                        z' IN s /\
                                        ~(?m. m < z /\ l (x m) z')
                                        ==> ~(l z' (x z) /\
                                              ~l (x z) z')) [107];
                    (?y. y IN s /\ (!x'. x' < n ==> ~l (x x') y))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [108]
                    proof
                      assume ?y.
                                 y IN s /\
                                 (!x'. x' < n ==> ~l (x x') y) [109];
                      !y.
                          (y IN s /\ (!m. m < n ==> ~l (x m) y)) /\
                          (!y'.
                               l y' y /\ ~l y y'
                               ==> ~(y' IN s /\
                                     (!m. m < n ==> ~l (x m) y')))
                          ==> (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                              (!z.
                                   z IN s /\ ~(?m. m < n /\ l (x m) z)
                                   ==> l z y
                                   ==> l y z) [110]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "*"; ""] (ASM SET_TAC []),4,6,97,101,107,109;
                      (?x'.
                           (x' IN s /\ (!m. m < n ==> ~l (x m) x')) /\
                           (!y.
                                l y x' /\ ~l x' y
                                ==> ~(y IN s /\
                                      (!m. m < n ==> ~l (x m) y))))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,6,97,101,107,109,110;
                      ((?x'.
                            (\y. y IN s /\ (!m. m < n ==> ~l (x m) y))
                            x')
                       ==> (?x'.
                                (\y.
                                     y IN s /\
                                     (!m. m < n ==> ~l (x m) y))
                                x' /\
                                (!y.
                                     strictly l y x'
                                     ==> ~(\y.
                                               y IN s /\
                                               (!m.
                                                    m < n
                                                    ==> ~l (x m) y))
                                          y)))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [112]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC [strictly])),4,6,97,101,107,109,111;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""] 1 (FIRST_X_ASSUM
  ((o)
     ((o) MP_TAC
        (SPEC
           (parse_term
              "\\y. y IN s /\\ !m:num. m < n ==> ~((l:A->A->bool) (x m) y)")))
     (GEN_REWRITE_RULE I [WF]))),4,6,98,97,101,107,109,112;
                    ((!x'. x' IN IMAGE x {m | m < n} ==> x' IN s)
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   x' IN IMAGE x {m | m < n}
                                   ==> ~l x' y)))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (ASM_SIMP_TAC [FORALL_IN_IMAGE; IN_ELIM_THM]),4,6,98,97,101,107,108;
                    (IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET; TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),4,6,98,97,101,107,113;
                    (FINITE (IMAGE x {m | m < n}) /\
                     IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [115]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG_LT]),4,6,98,97,101,107,114;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) {m | m < n}")))),4,6,98,97,101,103,107,115;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_ELIM_THM]),4,6,98,97,101,103,106;
                !x n.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num->A"; parse_term "n:num"]),4,6,98,97,101,103,105;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (x m) y}}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (g m) y}}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF
                              {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   {a | ?m.
                                            m < z /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   {a | ?m.
                                            m < n /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z y /\ ~l y z)))) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,97,101,103,104,116;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (x m) y} | m < n}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN s DIFF UNIONS {{y | l (g m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (g m) y} | m < n}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < z} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < z}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < n}
                                   ==> ~(l z y /\ ~l y z)))) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC]),4,6,98,97,101,103,117;
                ?x.
                    !n.
                        x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                        (!z.
                             z IN
                             s DIFF UNIONS {{y | l (x m) y} | m < n}
                             ==> ~(l z (x n) /\ ~l (x n) z)) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num)),4,6,98,97,101,103,118;
                !x.
                    (!n z.
                         z IN s /\ ~(?m. m < n /\ l (x m) z)
                         ==> ~(l z (x n) /\ ~l (x n) z))
                    ==> (!n. ~(?m. m < n /\ l (x m) (x n)))
                    ==> (!n. x n IN s)
                    ==> F [120]
                proof
                  let x be num->A;
                  assume !n z.
                             z IN s /\ ~(?m. m < n /\ l (x m) z)
                             ==> ~(l z (x n) /\ ~l (x n) z) [121];
                  assume !n. ~(?m. m < n /\ l (x m) (x n)) [122];
                  assume !n. x n IN s [123];
                  IMAGE x (:num) SUBSET fld l [124]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  (!x'.
                       ~(x' = x')
                       ==> ~(x x' = x x')
                       ==> ~l (x x') (x x')) /\
                  (!x' n.
                       (~(x' = n)
                        ==> ~(x x' = x n)
                        ==> ~l (x x') (x n)) =
                       (~(n = x')
                        ==> ~(x n = x x')
                        ==> ~l (x n) (x x'))) /\
                  (!x' n.
                       x' < n
                       ==> ~(x' = n)
                       ==> ~(x x' = x n)
                       ==> ~l (x x') (x n)) [125]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  !x' y.
                      ~(x' = y) ==> ~(x x' = x y) ==> ~l (x x') (x y) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,101,103,123,122,121,125;
                  pairwise (\x' y. ~(x x' = x y) ==> ~l (x x') (x y))
                  (:num) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [pairwise; IN_UNIV]),4,6,98,101,103,123,122,121,126;
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIRWISE_IMAGE]),4,6,98,101,103,123,122,121,127;
                  IMAGE x (:num) SUBSET fld l /\
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,101,103,123,122,121,124,128;
                  FINITE (IMAGE x (:num)) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,98,97,101,103,123,122,121,129;
                  (!x'. x x' = x x' ==> x' = x') /\
                  (!x' n.
                       (x x' = x n ==> x' = n) =
                       (x n = x x' ==> n = x')) /\
                  (!x' n. x' < n ==> x x' = x n ==> x' = n) [131]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,97,101,103,123,122,121;
                  !x' y. x x' = x y ==> x' = y [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,97,101,103,123,122,121,131;
                  INFINITE (:num) /\
                  (!x' y.
                       x' IN (:num) /\ y IN (:num) /\ x x' = x y
                       ==> x' = y) [133]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_INFINITE; IN_UNIV]),4,6,98,97,101,103,123,122,121,132;
                  INFINITE (IMAGE x (:num)) [134]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE),4,6,98,97,101,103,123,122,121,133;
                  FINITE (IMAGE x (:num)) ==> F [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INFINITE]),4,6,98,97,101,103,123,122,121,134;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(IMAGE (x:num->A) (:num))") MP_TAC),4,6,98,97,101,103,123,122,121,130,135;
                ~(?x.
                      ((!n. x n IN s) /\
                       (!n. ~(?m. m < n /\ l (x m) (x n)))) /\
                      (!n z.
                           z IN s /\ ~(?m. m < n /\ l (x m) z)
                           ==> ~(l z (x n) /\ ~l (x n) z))) [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num->A") STRIP_ASSUME_TAC)),4,6,98,97,101,103,120;
                ~(?x.
                      !n.
                          (x n IN s /\ ~(?m. m < n /\ l (x m) (x n))) /\
                          (!z.
                               z IN s /\ ~(?m. m < n /\ l (x m) z)
                               ==> ~(l z (x n) /\ ~l (x n) z))) [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,6,98,97,101,103,136;
                (?x.
                     !n.
                         x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                         (!z.
                              z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n}
                              ==> ~(l z (x n) /\ ~l (x n) z)))
                ==> F [138]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM]),4,6,98,97,101,103,137;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?x:num->A.\n        !n. x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\\\n            !z. z IN s DIFF UNIONS {{y | l (x m) y} | m < n}\n                ==> ~(l z (x n) /\\ ~(l (x n) z))")
  MP_TAC),4,6,98,97,101,103,119,138;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y)))) [139]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,101,102;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> ~(!y. y IN s ==> (?x. x IN t /\ l x y))) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV TOP_DEPTH_CONV)
  [NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM]),4,6,98,97,101,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [MESON []
     (parse_term "(?x. P x /\\ Q x /\\ R x) <=> ~(!x. P x /\\ Q x ==> ~R x)")]),4,6,98,97,101,140;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,100;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:A->bool")),4,6,98,97,99;
        WF (strictly l) /\
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [141]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,96;
        ((!s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))))
         ==> (!x.
                  (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
        ((!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
         ==> (!x.
                  (!n. x n IN fld l)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
        ((!x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))))
         ==> WF (strictly l) /\
             (!s.
                  s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                  ==> FINITE s)) /\
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
         ==> (!s.
                  s SUBSET fld l
                  ==> (?t.
                           FINITE t /\
                           t SUBSET s /\
                           (!y. y IN s ==> (?x. x IN t /\ l x y))))) [142]
          by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT CONJ_TAC),4,6,7,18,62,141;
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n))))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [143]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (q ==> r) /\\ (r ==> s) /\\ (s ==> p)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),4,6,142;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,143;
      ~(!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [144]
      proof
        assume ~(!x y z. l x y /\ l y z ==> l x z) [145];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,145;
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x.
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       WF (strictly l) /\
       (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [146]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "!x y z:A. l x y /\\ l y z ==> l x z")),4,5,144;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,146;
    ~(!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [147]
    proof
      assume ~(!x. x IN fld l ==> l x x) [148];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),148;
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
         (!m n. m < n ==> r m < r n) /\
         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [149]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "!x:A. x IN fld l ==> l x x")),3,147;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wqoset; qoset; antichain; FORALL_AND_THM]),149;
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  (!m n. m < n ==> r m < r n) /\
                  (!i j. i <= j ==> l (x (r i)) (x (r j))))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [150]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n:num. x n IN fld l) ==> ?i j. i < j /\\ l (x i) (x j)) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n. x n IN fld l)\n            ==> ?r:num->num.\n                    (!m n. m < n ==> r(m) < r(n)) /\\\n                    (!i j. i <= j ==> l (x(r i)) (x(r j)))) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        WF(strictly l) /\\\n        !s. antichain l s ==> FINITE s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),150;
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:347:19:WQOSET_NOBAD_SUBSEQ:0" {miz|(!(l :A->A->bool).
 wqoset l =
 (qoset l /\
  (!x.
       (!n. x n IN fld l)
       ==> (?r.
                (!m n. m < n ==> r m < r n) /\
                (!i j. i <= j ==> l (x (r i)) (x (r j))))))) [1]
proof
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  !m n.
                      (m < n ==> r m < r n) /\
                      (m <= n ==> l (x (r m)) (x (r n)))))) /\
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [2]
  proof
    let l be A->A->bool;
    (!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [3]
    proof
      assume !x. x IN fld l ==> l x x [4];
      (!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [5]
      proof
        assume !x y z. l x y /\ l y z ==> l x z [6];
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y))))
        ==> (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) [7]
        proof
          assume !s.
                     s SUBSET fld l
                     ==> (?t.
                              FINITE t /\
                              t SUBSET s /\
                              (!y. y IN s ==> (?x. x IN t /\ l x y))) [8];
          !x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [9]
          proof
            let x be num->A;
            (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [10]
            proof
              assume !n. x n IN fld l [11];
              IMAGE x (:num) SUBSET fld l [12]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,6,11;
              (?t.
                   (?a. !x. x IN t ==> x <= a) /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [13]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_SUC_LE]),4,6,11;
              (?t.
                   FINITE t /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [14]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_FINITE]),4,6,11,13;
              (?t.
                   FINITE t /\
                   t SUBSET (:num) /\
                   (!y.
                        y IN IMAGE x (:num)
                        ==> (?x'. x' IN IMAGE x t /\ l x' y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; EXISTS_IN_IMAGE; SUBSET_UNIV; IN_UNIV]),4,6,11,14;
              (?t.
                   FINITE t /\
                   t SUBSET IMAGE x (:num) /\
                   (!y. y IN IMAGE x (:num) ==> (?x. x IN t /\ l x y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_FINITE_SUBSET_IMAGE]),4,6,11,15;
              (IMAGE x (:num) SUBSET fld l
               ==> (?t.
                        FINITE t /\
                        t SUBSET IMAGE x (:num) /\
                        (!y.
                             y IN IMAGE x (:num)
                             ==> (?x. x IN t /\ l x y))))
              ==> (?i j. i < j /\ l (x i) (x j)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,6,11,12,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) (:num)")))),4,6,8,11,17;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,8,9;
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
        ==> (!x.
                 (!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n))))) [18]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?i j. i < j /\ l (x i) (x j)) [19];
          !x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [20]
          proof
            let x be num->A;
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))) [21]
            proof
              assume !n. x n IN fld l [22];
              !r.
                  ~((!m n. m < n ==> r m < r n) /\
                    IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}) [23]
              proof
                let r be num->num;
                IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}
                ==> (!m n. m < n ==> r m < r n)
                ==> F [24]
                proof
                  assume IMAGE r (:num) =
                         {n | !p. n < p ==> ~l (x n) (x p)} [25];
                  assume !m n. m < n ==> r m < r n [26];
                  ~(?i j. i < j /\ l (x (r i)) (x (r j))) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,22,26,25;
                  ((!n. (x o r) n IN fld l)
                   ==> (?i j. i < j /\ l ((x o r) i) ((x o r) j)))
                  ==> F [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM]),4,6,22,26,25,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:num->A) o (r:num->num)")))),4,6,19,22,26,25,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,24;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)} [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE_ENUMERATE_EQ; NOT_EXISTS_THM]),4,6,19,22,23;
              !p.
                  (!x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [30]
              proof
                let p be num;
                assume !x'.
                           (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p [31];
                !n. ?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1)) [32]
                proof
                  let n be num;
                  !q.
                      n + p + 1 < q /\ l (x (n + p + 1)) (x q)
                      ==> n < q - (p + 1) /\
                          l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [33]
                  proof
                    let q be num;
                    n + p + 1 < q ==> n < q - (p + 1) [34]
                    proof
                      assume n + p + 1 < q [35];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,35;
                    n + p + 1 < q
                    ==> l (x (n + p + 1)) (x q) =
                        l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [36]
                    proof
                      assume n + p + 1 < q [37];
                      q = q - (p + 1) + p + 1 [38]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,37;
                      x q = x (q - (p + 1) + p + 1) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,38;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,39;
                    (n + p + 1 < q ==> n < q - (p + 1)) /\
                    (n + p + 1 < q
                     ==> l (x (n + p + 1)) (x q) =
                         l (x (n + p + 1)) (x (q - (p + 1) + p + 1))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,19,22,34,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(p ==> q) /\\ (p ==> (r <=> s)) ==> p /\\ r ==> q /\\ s"))),4,6,19,22,40;
                  !p''.
                      n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                      ==> n < p'' - (p + 1) /\
                          l (x (n + p + 1)) (x (p'' - (p + 1) + p + 1)) [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),4,6,19,22,33;
                  ?p'.
                      !p''.
                          n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                          ==> n < p'' - (p' + 1) /\
                              l (x (n + p + 1))
                              (x (p'' - (p' + 1) + p + 1)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),4,6,19,22,41;
                  (?p'. n + p + 1 < p' /\ l (x (n + p + 1)) (x p'))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "!p. (!m. P m ==> Q(m - (p + 1))) ==> (?m. P m) ==> (?m. Q m)"))),4,6,19,22,42;
                  (~(n + p + 1 <= p)
                   ==> ~(!p'.
                             n + p + 1 < p'
                             ==> ~l (x (n + p + 1)) (x p')))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_FORALL_THM; NOT_IMP; ARITH_RULE (parse_term "~(n + p + 1 <= p)")]),4,6,19,22,43;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]))
     (SPEC (parse_term "n + p + 1")))),4,6,19,22,31,44;
                !x'. ?y. x' < y /\ l (x (x' + p + 1)) (x (y + p + 1)) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),4,6,19,22,31,32;
                (?(a :num). T) /\
                (!(n :num) x'.
                     T
                     ==> (?y.
                              T /\
                              x' < y /\
                              l (x (x' + p + 1)) (x (y + p + 1)))) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,6,19,22,31,45;
                ?t.
                    (!(n :num). T) /\
                    (!(n :num).
                         t (n :num) < t (SUC (n :num)) /\
                         l (x (t (n :num) + p + 1))
                         (x (t (SUC (n :num)) + p + 1))) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DEPENDENT_CHOICE),4,6,19,22,31,46;
                !t.
                    (!n.
                         t n < t (SUC n) /\
                         l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                    ==> (?r.
                             (!m n. m < n ==> r m < r n) /\
                             (!m n. m <= n ==> l (x (r m)) (x (r n)))) [48]
                proof
                  let t be num->num;
                  (!n.
                       t n < t (SUC n) /\
                       l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [49]
                  proof
                    assume !n.
                               t n < t (SUC n) /\
                               l (x (t n + p + 1))
                               (x (t (SUC n) + p + 1)) [50];
                    !x y z. t x < t y /\ t y < t z ==> t x < t z [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),4,6,19,22,31,50;
                    (!x y z.
                         t x + p + 1 < t y + p + 1 /\
                         t y + p + 1 < t z + p + 1
                         ==> t x + p + 1 < t z + p + 1) /\
                    (!n. t n + p + 1 < t (SUC n) + p + 1) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),4,6,19,22,31,50,51;
                    !m n. m < n ==> t m + p + 1 < t n + p + 1 [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,19,22,31,50,52;
                    !x'. l (x (t x' + p + 1)) (x (t x' + p + 1)) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,19,22,31,50;
                    (!x'. l (x (t x' + p + 1)) (x (t x' + p + 1))) /\
                    (!x' y z.
                         l (x (t x' + p + 1)) (x (t y + p + 1)) /\
                         l (x (t y + p + 1)) (x (t z + p + 1))
                         ==> l (x (t x' + p + 1)) (x (t z + p + 1))) /\
                    (!n. l (x (t n + p + 1)) (x (t (SUC n) + p + 1))) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,19,22,31,50,54;
                    !m n.
                        m <= n
                        ==> l (x (t m + p + 1)) (x (t n + p + 1)) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LE),4,6,19,22,31,50,55;
                    (!m n. m < n ==> t m + p + 1 < t n + p + 1) /\
                    (!m n.
                         m <= n
                         ==> l (x (t m + p + 1)) (x (t n + p + 1))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,19,22,31,50,53,56;
                    (!m n.
                         m < n
                         ==> (\i. t i + p + 1) m < (\i. t i + p + 1) n) /\
                    (!m n.
                         m <= n
                         ==> l (x ((\i. t i + p + 1) m))
                             (x ((\i. t i + p + 1) n))) [58]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,6,19,22,31,50,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. (t:num->num) i + p + 1")),4,6,19,22,31,50,58;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,31,49;
                (?t.
                     (!(n :num). T) /\
                     (!(n :num).
                          t (n :num) < t (SUC (n :num)) /\
                          l (x (t (n :num) + p + 1))
                          (x (t (SUC (n :num)) + p + 1))))
                ==> (?r.
                         (!m (n :num).
                              m < (n :num) ==> r m < r (n :num)) /\
                         (!m (n :num).
                              m <= (n :num)
                              ==> l (x (r m)) (x (r (n :num))))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,6,19,22,31,48;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t:num->num.\n        (!n:num. T) /\\\n        (!n. t n < t (SUC n) /\\\n             (l:A->A->bool) (x(t n + p + 1)) (x(t(SUC n) + p + 1)))")
  MP_TAC),4,6,19,22,31,47,59;
              (?a. !x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= a)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "p:num"))),4,6,19,22,30;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)}
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE; num_FINITE; IN_ELIM_THM]),4,6,19,22,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~INFINITE {n | !p. n < p ==> ~l ((x:num->A) n) (x p)}") MP_TAC),4,6,19,22,29,61;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,19,20;
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))))
        ==> WF (strictly l) /\
            (!s.
                 s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                 ==> FINITE s) [62]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!m n. m <= n ==> l (x (r m)) (x (r n)))) [63];
          !x.
              ~((!n. l (x (SUC n)) (x n)) /\
                (!n. ~l (x n) (x (SUC n)))) [64]
          proof
            let x be num->A;
            (!n. ~l (x n) (x (SUC n)))
            ==> (!n. l (x (SUC n)) (x n))
            ==> F [65]
            proof
              assume !n. ~l (x n) (x (SUC n)) [66];
              assume !n. l (x (SUC n)) (x n) [67];
              (!x' y z.
                   (l (x y) (x x') /\ ~l (x x') (x y)) /\
                   l (x z) (x y) /\
                   ~l (x y) (x z)
                   ==> l (x z) (x x') /\ ~l (x x') (x z)) /\
              (!n. l (x (SUC n)) (x n) /\ ~l (x n) (x (SUC n))) [68]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,63,67,66;
              !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,63,67,66,68;
              (!m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n)) ==> F [70]
              proof
                assume !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [71];
                (!n. ?y. l (x n) y \/ l y (x n)) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [72]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < SUC n"); LT_IMP_LE]),4,6,67,66,71;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [fld; IN_ELIM_THM; NOT_IMP]),4,6,67,66,71,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,67,66,71,73;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m n:num. m < n ==> (l:A->A->bool) (x n) (x m) /\\ ~l (x m) (x n)")
  ASSUME_TAC),4,6,63,67,66,69,70;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,6,63,65;
          !s.
              ~((!n. l (s (SUC n)) (s n)) /\
                (!n. ~l (s n) (s (SUC n)))) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,64;
          WF (strictly l) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [WF_DCHAIN; strictly; NOT_EXISTS_THM; FORALL_AND_THM]),4,6,63,74;
          !s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s [76]
          proof
            let s be A->bool;
            (!(x :num->A).
             (!x'. x x' IN s) /\ (!x' y. (x x' = x y) = x' = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [77]
            proof
              let x be num->A;
              pairwise (\x y. ~l x y) s
              ==> s SUBSET fld l
              ==> (!x' y. (x x' = x y) = x' = y)
              ==> (!x'. x x' IN s)
              ==> F [78]
              proof
                assume pairwise (\x y. ~l x y) s [79];
                assume s SUBSET fld l [80];
                assume !x' y. (x x' = x y) = x' = y [81];
                assume !x'. x x' IN s [82];
                !n. x n IN fld l [83]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,82,81,80,79;
                !r n.
                    (n <= SUC n ==> l (x (r n)) (x (r (SUC n))))
                    ==> (n < SUC n ==> r n < r (SUC n))
                    ==> F [84]
                proof
                  let r be num->num;
                  let n be num;
                  r n < r (SUC n) ==> l (x (r n)) (x (r (SUC n))) ==> F [85]
                  proof
                    assume r n < r (SUC n) [86];
                    assume l (x (r n)) (x (r (SUC n))) [87];
                    (x (r n) IN s /\
                     x (r (SUC n)) IN s /\
                     ~(x (r n) = x (r (SUC n)))
                     ==> (\x y. ~l x y) (x (r n)) (x (r (SUC n))))
                    ==> F [88]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_IMP_NE])),4,6,82,81,80,87,86;
                    (!x y.
                         x IN s /\ y IN s /\ ~(x = y)
                         ==> (\x y. ~l x y) x y)
                    ==> F [89] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "(x:num->A)(r(n:num))";
        parse_term "(x:num->A)(r(SUC n))"])))),4,6,82,81,80,87,86,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [pairwise]))),4,6,82,81,80,79,87,86,89;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ ANTS_TAC [ARITH_TAC; DISCH_TAC])),4,6,82,81,80,79,85;
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:num->num")
     (CONJUNCTS_THEN
        ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "SUC n"]))))),4,6,82,81,80,79,84;
                (!n. x n IN fld l) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,82,81,80,79,83,90;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,6,82,81,80,79,91;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,82,81,80,79,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,6,63,78;
            (!(f :num->A).
             (!x. f x IN s) /\ (!x y. (f x = f y) = x = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,77;
            (?(f :num->A).
             (!x. f x IN s) /\ (!x y. f x = f y ==> x = y))
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INJECTIVE_ALT; LEFT_IMP_EXISTS_THM]),4,6,63,93;
            ~FINITE s
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [INFINITE] INFINITE_ENUMERATE_SUBSET]),4,6,63,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),4,6,63,95;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,63,75,76;
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> WF (strictly l)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [96]
        proof
          assume !s.
                     s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                     ==> FINITE s [97];
          assume WF (strictly l) [98];
          !s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))) [99]
          proof
            let s be A->bool;
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))) [100]
            proof
              assume s SUBSET fld l [101];
              (!t.
                   FINITE t /\ t SUBSET s
                   ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))))
              ==> F [102]
              proof
                assume !t.
                           FINITE t /\ t SUBSET s
                           ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))) [103];
                !x g n y.
                    (!z. z < n ==> x z = g z)
                    ==> (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}}
                              ==> ~(l z y /\ ~l y z))) =
                        (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (g m) y}}
                              ==> ~(l z y /\ ~l y z))) [104]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),4,6,98,97,101,103;
                !n x.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [105]
                proof
                  let n be num;
                  let x be num->A;
                  (!z.
                       z < n
                       ==> (x z IN s /\ ~(?m. m < z /\ l (x m) (x z))) /\
                           (!z'.
                                z' IN s /\ ~(?m. m < z /\ l (x m) z')
                                ==> ~(l z' (x z) /\ ~l (x z) z')))
                  ==> (?y.
                           (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                           (!z.
                                z IN s /\ ~(?m. m < n /\ l (x m) z)
                                ==> ~(l z y /\ ~l y z))) [106]
                  proof
                    assume !z.
                               z < n
                               ==> (x z IN s /\
                                    ~(?m. m < z /\ l (x m) (x z))) /\
                                   (!z'.
                                        z' IN s /\
                                        ~(?m. m < z /\ l (x m) z')
                                        ==> ~(l z' (x z) /\
                                              ~l (x z) z')) [107];
                    (?y. y IN s /\ (!x'. x' < n ==> ~l (x x') y))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [108]
                    proof
                      assume ?y.
                                 y IN s /\
                                 (!x'. x' < n ==> ~l (x x') y) [109];
                      !y.
                          (y IN s /\ (!m. m < n ==> ~l (x m) y)) /\
                          (!y'.
                               l y' y /\ ~l y y'
                               ==> ~(y' IN s /\
                                     (!m. m < n ==> ~l (x m) y')))
                          ==> (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                              (!z.
                                   z IN s /\ ~(?m. m < n /\ l (x m) z)
                                   ==> l z y
                                   ==> l y z) [110]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "*"; ""] (ASM SET_TAC []),4,6,97,101,107,109;
                      (?x'.
                           (x' IN s /\ (!m. m < n ==> ~l (x m) x')) /\
                           (!y.
                                l y x' /\ ~l x' y
                                ==> ~(y IN s /\
                                      (!m. m < n ==> ~l (x m) y))))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,6,97,101,107,109,110;
                      ((?x'.
                            (\y. y IN s /\ (!m. m < n ==> ~l (x m) y))
                            x')
                       ==> (?x'.
                                (\y.
                                     y IN s /\
                                     (!m. m < n ==> ~l (x m) y))
                                x' /\
                                (!y.
                                     strictly l y x'
                                     ==> ~(\y.
                                               y IN s /\
                                               (!m.
                                                    m < n
                                                    ==> ~l (x m) y))
                                          y)))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [112]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC [strictly])),4,6,97,101,107,109,111;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""] 1 (FIRST_X_ASSUM
  ((o)
     ((o) MP_TAC
        (SPEC
           (parse_term
              "\\y. y IN s /\\ !m:num. m < n ==> ~((l:A->A->bool) (x m) y)")))
     (GEN_REWRITE_RULE I [WF]))),4,6,98,97,101,107,109,112;
                    ((!x'. x' IN IMAGE x {m | m < n} ==> x' IN s)
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   x' IN IMAGE x {m | m < n}
                                   ==> ~l x' y)))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (ASM_SIMP_TAC [FORALL_IN_IMAGE; IN_ELIM_THM]),4,6,98,97,101,107,108;
                    (IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET; TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),4,6,98,97,101,107,113;
                    (FINITE (IMAGE x {m | m < n}) /\
                     IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [115]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG_LT]),4,6,98,97,101,107,114;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) {m | m < n}")))),4,6,98,97,101,103,107,115;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_ELIM_THM]),4,6,98,97,101,103,106;
                !x n.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num->A"; parse_term "n:num"]),4,6,98,97,101,103,105;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (x m) y}}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (g m) y}}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF
                              {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   {a | ?m.
                                            m < z /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   {a | ?m.
                                            m < n /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z y /\ ~l y z)))) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,97,101,103,104,116;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (x m) y} | m < n}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN s DIFF UNIONS {{y | l (g m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (g m) y} | m < n}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < z} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < z}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < n}
                                   ==> ~(l z y /\ ~l y z)))) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC]),4,6,98,97,101,103,117;
                ?x.
                    !n.
                        x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                        (!z.
                             z IN
                             s DIFF UNIONS {{y | l (x m) y} | m < n}
                             ==> ~(l z (x n) /\ ~l (x n) z)) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num)),4,6,98,97,101,103,118;
                !x.
                    (!n z.
                         z IN s /\ ~(?m. m < n /\ l (x m) z)
                         ==> ~(l z (x n) /\ ~l (x n) z))
                    ==> (!n. ~(?m. m < n /\ l (x m) (x n)))
                    ==> (!n. x n IN s)
                    ==> F [120]
                proof
                  let x be num->A;
                  assume !n z.
                             z IN s /\ ~(?m. m < n /\ l (x m) z)
                             ==> ~(l z (x n) /\ ~l (x n) z) [121];
                  assume !n. ~(?m. m < n /\ l (x m) (x n)) [122];
                  assume !n. x n IN s [123];
                  IMAGE x (:num) SUBSET fld l [124]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  (!x'.
                       ~(x' = x')
                       ==> ~(x x' = x x')
                       ==> ~l (x x') (x x')) /\
                  (!x' n.
                       (~(x' = n)
                        ==> ~(x x' = x n)
                        ==> ~l (x x') (x n)) =
                       (~(n = x')
                        ==> ~(x n = x x')
                        ==> ~l (x n) (x x'))) /\
                  (!x' n.
                       x' < n
                       ==> ~(x' = n)
                       ==> ~(x x' = x n)
                       ==> ~l (x x') (x n)) [125]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  !x' y.
                      ~(x' = y) ==> ~(x x' = x y) ==> ~l (x x') (x y) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,101,103,123,122,121,125;
                  pairwise (\x' y. ~(x x' = x y) ==> ~l (x x') (x y))
                  (:num) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [pairwise; IN_UNIV]),4,6,98,101,103,123,122,121,126;
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIRWISE_IMAGE]),4,6,98,101,103,123,122,121,127;
                  IMAGE x (:num) SUBSET fld l /\
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,101,103,123,122,121,124,128;
                  FINITE (IMAGE x (:num)) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,98,97,101,103,123,122,121,129;
                  (!x'. x x' = x x' ==> x' = x') /\
                  (!x' n.
                       (x x' = x n ==> x' = n) =
                       (x n = x x' ==> n = x')) /\
                  (!x' n. x' < n ==> x x' = x n ==> x' = n) [131]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,97,101,103,123,122,121;
                  !x' y. x x' = x y ==> x' = y [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,97,101,103,123,122,121,131;
                  INFINITE (:num) /\
                  (!x' y.
                       x' IN (:num) /\ y IN (:num) /\ x x' = x y
                       ==> x' = y) [133]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_INFINITE; IN_UNIV]),4,6,98,97,101,103,123,122,121,132;
                  INFINITE (IMAGE x (:num)) [134]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE),4,6,98,97,101,103,123,122,121,133;
                  FINITE (IMAGE x (:num)) ==> F [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INFINITE]),4,6,98,97,101,103,123,122,121,134;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(IMAGE (x:num->A) (:num))") MP_TAC),4,6,98,97,101,103,123,122,121,130,135;
                ~(?x.
                      ((!n. x n IN s) /\
                       (!n. ~(?m. m < n /\ l (x m) (x n)))) /\
                      (!n z.
                           z IN s /\ ~(?m. m < n /\ l (x m) z)
                           ==> ~(l z (x n) /\ ~l (x n) z))) [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num->A") STRIP_ASSUME_TAC)),4,6,98,97,101,103,120;
                ~(?x.
                      !n.
                          (x n IN s /\ ~(?m. m < n /\ l (x m) (x n))) /\
                          (!z.
                               z IN s /\ ~(?m. m < n /\ l (x m) z)
                               ==> ~(l z (x n) /\ ~l (x n) z))) [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,6,98,97,101,103,136;
                (?x.
                     !n.
                         x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                         (!z.
                              z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n}
                              ==> ~(l z (x n) /\ ~l (x n) z)))
                ==> F [138]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM]),4,6,98,97,101,103,137;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?x:num->A.\n        !n. x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\\\n            !z. z IN s DIFF UNIONS {{y | l (x m) y} | m < n}\n                ==> ~(l z (x n) /\\ ~(l (x n) z))")
  MP_TAC),4,6,98,97,101,103,119,138;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y)))) [139]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,101,102;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> ~(!y. y IN s ==> (?x. x IN t /\ l x y))) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV TOP_DEPTH_CONV)
  [NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM]),4,6,98,97,101,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [MESON []
     (parse_term "(?x. P x /\\ Q x /\\ R x) <=> ~(!x. P x /\\ Q x ==> ~R x)")]),4,6,98,97,101,140;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,100;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:A->bool")),4,6,98,97,99;
        WF (strictly l) /\
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [141]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,96;
        ((!s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))))
         ==> (!x.
                  (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
        ((!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
         ==> (!x.
                  (!n. x n IN fld l)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
        ((!x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))))
         ==> WF (strictly l) /\
             (!s.
                  s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                  ==> FINITE s)) /\
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
         ==> (!s.
                  s SUBSET fld l
                  ==> (?t.
                           FINITE t /\
                           t SUBSET s /\
                           (!y. y IN s ==> (?x. x IN t /\ l x y))))) [142]
          by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT CONJ_TAC),4,6,7,18,62,141;
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n))))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [143]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (q ==> r) /\\ (r ==> s) /\\ (s ==> p)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),4,6,142;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,143;
      ~(!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [144]
      proof
        assume ~(!x y z. l x y /\ l y z ==> l x z) [145];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,145;
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x.
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       WF (strictly l) /\
       (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [146]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "!x y z:A. l x y /\\ l y z ==> l x z")),4,5,144;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,146;
    ~(!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [147]
    proof
      assume ~(!x. x IN fld l ==> l x x) [148];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),148;
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
         (!m n. m < n ==> r m < r n) /\
         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [149]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "!x:A. x IN fld l ==> l x x")),3,147;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wqoset; qoset; antichain; FORALL_AND_THM]),149;
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  (!m n. m < n ==> r m < r n) /\
                  (!i j. i <= j ==> l (x (r i)) (x (r j))))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [150]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n:num. x n IN fld l) ==> ?i j. i < j /\\ l (x i) (x j)) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n. x n IN fld l)\n            ==> ?r:num->num.\n                    (!m n. m < n ==> r(m) < r(n)) /\\\n                    (!i j. i <= j ==> l (x(r i)) (x(r j)))) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        WF(strictly l) /\\\n        !s. antichain l s ==> FINITE s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),150;
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:347:40:WQOSET_ANTICHAIN:0" {miz|(!(l :A->A->bool).
 wqoset l =
 (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [1]
proof
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  !m n.
                      (m < n ==> r m < r n) /\
                      (m <= n ==> l (x (r m)) (x (r n)))))) /\
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [2]
  proof
    let l be A->A->bool;
    (!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [3]
    proof
      assume !x. x IN fld l ==> l x x [4];
      (!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [5]
      proof
        assume !x y z. l x y /\ l y z ==> l x z [6];
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y))))
        ==> (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) [7]
        proof
          assume !s.
                     s SUBSET fld l
                     ==> (?t.
                              FINITE t /\
                              t SUBSET s /\
                              (!y. y IN s ==> (?x. x IN t /\ l x y))) [8];
          !x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [9]
          proof
            let x be num->A;
            (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [10]
            proof
              assume !n. x n IN fld l [11];
              IMAGE x (:num) SUBSET fld l [12]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),4,6,11;
              (?t.
                   (?a. !x. x IN t ==> x <= a) /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [13]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_SUC_LE]),4,6,11;
              (?t.
                   FINITE t /\
                   (!x'. ?x''. x'' IN t /\ l (x x'') (x x')))
              ==> (?i j. i < j /\ l (x i) (x j)) [14]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_FINITE]),4,6,11,13;
              (?t.
                   FINITE t /\
                   t SUBSET (:num) /\
                   (!y.
                        y IN IMAGE x (:num)
                        ==> (?x'. x' IN IMAGE x t /\ l x' y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; EXISTS_IN_IMAGE; SUBSET_UNIV; IN_UNIV]),4,6,11,14;
              (?t.
                   FINITE t /\
                   t SUBSET IMAGE x (:num) /\
                   (!y. y IN IMAGE x (:num) ==> (?x. x IN t /\ l x y)))
              ==> (?i j. i < j /\ l (x i) (x j)) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXISTS_FINITE_SUBSET_IMAGE]),4,6,11,15;
              (IMAGE x (:num) SUBSET fld l
               ==> (?t.
                        FINITE t /\
                        t SUBSET IMAGE x (:num) /\
                        (!y.
                             y IN IMAGE x (:num)
                             ==> (?x. x IN t /\ l x y))))
              ==> (?i j. i < j /\ l (x i) (x j)) [17]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),4,6,11,12,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) (:num)")))),4,6,8,11,17;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,8,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,8,9;
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
        ==> (!x.
                 (!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n))))) [18]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?i j. i < j /\ l (x i) (x j)) [19];
          !x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [20]
          proof
            let x be num->A;
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))) [21]
            proof
              assume !n. x n IN fld l [22];
              !r.
                  ~((!m n. m < n ==> r m < r n) /\
                    IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}) [23]
              proof
                let r be num->num;
                IMAGE r (:num) = {n | !p. n < p ==> ~l (x n) (x p)}
                ==> (!m n. m < n ==> r m < r n)
                ==> F [24]
                proof
                  assume IMAGE r (:num) =
                         {n | !p. n < p ==> ~l (x n) (x p)} [25];
                  assume !m n. m < n ==> r m < r n [26];
                  ~(?i j. i < j /\ l (x (r i)) (x (r j))) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,22,26,25;
                  ((!n. (x o r) n IN fld l)
                   ==> (?i j. i < j /\ l ((x o r) i) ((x o r) j)))
                  ==> F [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM]),4,6,22,26,25,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:num->A) o (r:num->num)")))),4,6,19,22,26,25,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,24;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)} [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE_ENUMERATE_EQ; NOT_EXISTS_THM]),4,6,19,22,23;
              !p.
                  (!x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [30]
              proof
                let p be num;
                assume !x'.
                           (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= p [31];
                !n. ?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1)) [32]
                proof
                  let n be num;
                  !q.
                      n + p + 1 < q /\ l (x (n + p + 1)) (x q)
                      ==> n < q - (p + 1) /\
                          l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [33]
                  proof
                    let q be num;
                    n + p + 1 < q ==> n < q - (p + 1) [34]
                    proof
                      assume n + p + 1 < q [35];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,35;
                    n + p + 1 < q
                    ==> l (x (n + p + 1)) (x q) =
                        l (x (n + p + 1)) (x (q - (p + 1) + p + 1)) [36]
                    proof
                      assume n + p + 1 < q [37];
                      q = q - (p + 1) + p + 1 [38]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,19,22,37;
                      x q = x (q - (p + 1) + p + 1) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,38;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,19,22,37,39;
                    (n + p + 1 < q ==> n < q - (p + 1)) /\
                    (n + p + 1 < q
                     ==> l (x (n + p + 1)) (x q) =
                         l (x (n + p + 1)) (x (q - (p + 1) + p + 1))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,19,22,34,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term "(p ==> q) /\\ (p ==> (r <=> s)) ==> p /\\ r ==> q /\\ s"))),4,6,19,22,40;
                  !p''.
                      n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                      ==> n < p'' - (p + 1) /\
                          l (x (n + p + 1)) (x (p'' - (p + 1) + p + 1)) [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),4,6,19,22,33;
                  ?p'.
                      !p''.
                          n + p + 1 < p'' /\ l (x (n + p + 1)) (x p'')
                          ==> n < p'' - (p' + 1) /\
                              l (x (n + p + 1))
                              (x (p'' - (p' + 1) + p + 1)) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),4,6,19,22,41;
                  (?p'. n + p + 1 < p' /\ l (x (n + p + 1)) (x p'))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "!p. (!m. P m ==> Q(m - (p + 1))) ==> (?m. P m) ==> (?m. Q m)"))),4,6,19,22,42;
                  (~(n + p + 1 <= p)
                   ==> ~(!p'.
                             n + p + 1 < p'
                             ==> ~l (x (n + p + 1)) (x p')))
                  ==> (?y. n < y /\ l (x (n + p + 1)) (x (y + p + 1))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_FORALL_THM; NOT_IMP; ARITH_RULE (parse_term "~(n + p + 1 <= p)")]),4,6,19,22,43;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM]))
     (SPEC (parse_term "n + p + 1")))),4,6,19,22,31,44;
                !x'. ?y. x' < y /\ l (x (x' + p + 1)) (x (y + p + 1)) [45]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "n:num")),4,6,19,22,31,32;
                (?(a :num). T) /\
                (!(n :num) x'.
                     T
                     ==> (?y.
                              T /\
                              x' < y /\
                              l (x (x' + p + 1)) (x (y + p + 1)))) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,6,19,22,31,45;
                ?t.
                    (!(n :num). T) /\
                    (!(n :num).
                         t (n :num) < t (SUC (n :num)) /\
                         l (x (t (n :num) + p + 1))
                         (x (t (SUC (n :num)) + p + 1))) [47]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DEPENDENT_CHOICE),4,6,19,22,31,46;
                !t.
                    (!n.
                         t n < t (SUC n) /\
                         l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                    ==> (?r.
                             (!m n. m < n ==> r m < r n) /\
                             (!m n. m <= n ==> l (x (r m)) (x (r n)))) [48]
                proof
                  let t be num->num;
                  (!n.
                       t n < t (SUC n) /\
                       l (x (t n + p + 1)) (x (t (SUC n) + p + 1)))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))) [49]
                  proof
                    assume !n.
                               t n < t (SUC n) /\
                               l (x (t n + p + 1))
                               (x (t (SUC n) + p + 1)) [50];
                    !x y z. t x < t y /\ t y < t z ==> t x < t z [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),4,6,19,22,31,50;
                    (!x y z.
                         t x + p + 1 < t y + p + 1 /\
                         t y + p + 1 < t z + p + 1
                         ==> t x + p + 1 < t z + p + 1) /\
                    (!n. t n + p + 1 < t (SUC n) + p + 1) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),4,6,19,22,31,50,51;
                    !m n. m < n ==> t m + p + 1 < t n + p + 1 [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,19,22,31,50,52;
                    !x'. l (x (t x' + p + 1)) (x (t x' + p + 1)) [54]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,19,22,31,50;
                    (!x'. l (x (t x' + p + 1)) (x (t x' + p + 1))) /\
                    (!x' y z.
                         l (x (t x' + p + 1)) (x (t y + p + 1)) /\
                         l (x (t y + p + 1)) (x (t z + p + 1))
                         ==> l (x (t x' + p + 1)) (x (t z + p + 1))) /\
                    (!n. l (x (t n + p + 1)) (x (t (SUC n) + p + 1))) [55]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,19,22,31,50,54;
                    !m n.
                        m <= n
                        ==> l (x (t m + p + 1)) (x (t n + p + 1)) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LE),4,6,19,22,31,50,55;
                    (!m n. m < n ==> t m + p + 1 < t n + p + 1) /\
                    (!m n.
                         m <= n
                         ==> l (x (t m + p + 1)) (x (t n + p + 1))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,19,22,31,50,53,56;
                    (!m n.
                         m < n
                         ==> (\i. t i + p + 1) m < (\i. t i + p + 1) n) /\
                    (!m n.
                         m <= n
                         ==> l (x ((\i. t i + p + 1) m))
                             (x ((\i. t i + p + 1) n))) [58]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),4,6,19,22,31,50,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\i. (t:num->num) i + p + 1")),4,6,19,22,31,50,58;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,6,19,22,31,49;
                (?t.
                     (!(n :num). T) /\
                     (!(n :num).
                          t (n :num) < t (SUC (n :num)) /\
                          l (x (t (n :num) + p + 1))
                          (x (t (SUC (n :num)) + p + 1))))
                ==> (?r.
                         (!m (n :num).
                              m < (n :num) ==> r m < r (n :num)) /\
                         (!m (n :num).
                              m <= (n :num)
                              ==> l (x (r m)) (x (r (n :num))))) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,6,19,22,31,48;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?t:num->num.\n        (!n:num. T) /\\\n        (!n. t n < t (SUC n) /\\\n             (l:A->A->bool) (x(t n + p + 1)) (x(t(SUC n) + p + 1)))")
  MP_TAC),4,6,19,22,31,47,59;
              (?a. !x'. (!p. x' < p ==> ~l (x x') (x p)) ==> x' <= a)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [60]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "p:num"))),4,6,19,22,30;
              ~INFINITE {n | !p. n < p ==> ~l (x n) (x p)}
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))) [61]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INFINITE; num_FINITE; IN_ELIM_THM]),4,6,19,22,60;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "~INFINITE {n | !p. n < p ==> ~l ((x:num->A) n) (x p)}") MP_TAC),4,6,19,22,29,61;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,19,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,19,20;
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))))
        ==> WF (strictly l) /\
            (!s.
                 s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                 ==> FINITE s) [62]
        proof
          assume !x.
                     (!n. x n IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!m n. m <= n ==> l (x (r m)) (x (r n)))) [63];
          !x.
              ~((!n. l (x (SUC n)) (x n)) /\
                (!n. ~l (x n) (x (SUC n)))) [64]
          proof
            let x be num->A;
            (!n. ~l (x n) (x (SUC n)))
            ==> (!n. l (x (SUC n)) (x n))
            ==> F [65]
            proof
              assume !n. ~l (x n) (x (SUC n)) [66];
              assume !n. l (x (SUC n)) (x n) [67];
              (!x' y z.
                   (l (x y) (x x') /\ ~l (x x') (x y)) /\
                   l (x z) (x y) /\
                   ~l (x y) (x z)
                   ==> l (x z) (x x') /\ ~l (x x') (x z)) /\
              (!n. l (x (SUC n)) (x n) /\ ~l (x n) (x (SUC n))) [68]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,6,63,67,66;
              !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC TRANSITIVE_STEPWISE_LT),4,6,63,67,66,68;
              (!m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n)) ==> F [70]
              proof
                assume !m n. m < n ==> l (x n) (x m) /\ ~l (x m) (x n) [71];
                (!n. ?y. l (x n) y \/ l y (x n)) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [72]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < SUC n"); LT_IMP_LE]),4,6,67,66,71;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [fld; IN_ELIM_THM; NOT_IMP]),4,6,67,66,71,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,67,66,71,73;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m n:num. m < n ==> (l:A->A->bool) (x n) (x m) /\\ ~l (x m) (x n)")
  ASSUME_TAC),4,6,63,67,66,69,70;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,6,63,65;
          !s.
              ~((!n. l (s (SUC n)) (s n)) /\
                (!n. ~l (s n) (s (SUC n)))) [74]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,64;
          WF (strictly l) [75]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [WF_DCHAIN; strictly; NOT_EXISTS_THM; FORALL_AND_THM]),4,6,63,74;
          !s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s [76]
          proof
            let s be A->bool;
            (!(x :num->A).
             (!x'. x x' IN s) /\ (!x' y. (x x' = x y) = x' = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [77]
            proof
              let x be num->A;
              pairwise (\x y. ~l x y) s
              ==> s SUBSET fld l
              ==> (!x' y. (x x' = x y) = x' = y)
              ==> (!x'. x x' IN s)
              ==> F [78]
              proof
                assume pairwise (\x y. ~l x y) s [79];
                assume s SUBSET fld l [80];
                assume !x' y. (x x' = x y) = x' = y [81];
                assume !x'. x x' IN s [82];
                !n. x n IN fld l [83]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,82,81,80,79;
                !r n.
                    (n <= SUC n ==> l (x (r n)) (x (r (SUC n))))
                    ==> (n < SUC n ==> r n < r (SUC n))
                    ==> F [84]
                proof
                  let r be num->num;
                  let n be num;
                  r n < r (SUC n) ==> l (x (r n)) (x (r (SUC n))) ==> F [85]
                  proof
                    assume r n < r (SUC n) [86];
                    assume l (x (r n)) (x (r (SUC n))) [87];
                    (x (r n) IN s /\
                     x (r (SUC n)) IN s /\
                     ~(x (r n) = x (r (SUC n)))
                     ==> (\x y. ~l x y) (x (r n)) (x (r (SUC n))))
                    ==> F [88]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_IMP_NE])),4,6,82,81,80,87,86;
                    (!x y.
                         x IN s /\ y IN s /\ ~(x = y)
                         ==> (\x y. ~l x y) x y)
                    ==> F [89] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "(x:num->A)(r(n:num))";
        parse_term "(x:num->A)(r(SUC n))"])))),4,6,82,81,80,87,86,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [pairwise]))),4,6,82,81,80,79,87,86,89;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ ANTS_TAC [ARITH_TAC; DISCH_TAC])),4,6,82,81,80,79,85;
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:num->num")
     (CONJUNCTS_THEN
        ((o) MP_TAC (SPECL [parse_term "n:num"; parse_term "SUC n"]))))),4,6,82,81,80,79,84;
                (!n. x n IN fld l) /\
                ~(?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n)))) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,82,81,80,79,83,90;
                ((!n. x n IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!m n. m <= n ==> l (x (r m)) (x (r n)))))
                ==> F [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),4,6,82,81,80,79,91;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "x:num->A")))),4,6,63,82,81,80,79,92;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,6,63,78;
            (!(f :num->A).
             (!x. f x IN s) /\ (!x y. (f x = f y) = x = y)
             ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s)) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,6,63,77;
            (?(f :num->A).
             (!x. f x IN s) /\ (!x y. f x = f y ==> x = y))
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INJECTIVE_ALT; LEFT_IMP_EXISTS_THM]),4,6,63,93;
            ~FINITE s
            ==> ~(s SUBSET fld l /\ pairwise (\x y. ~l x y) s) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [INFINITE] INFINITE_ENUMERATE_SUBSET]),4,6,63,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),4,6,63,95;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,63,75,76;
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> WF (strictly l)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [96]
        proof
          assume !s.
                     s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                     ==> FINITE s [97];
          assume WF (strictly l) [98];
          !s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))) [99]
          proof
            let s be A->bool;
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))) [100]
            proof
              assume s SUBSET fld l [101];
              (!t.
                   FINITE t /\ t SUBSET s
                   ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))))
              ==> F [102]
              proof
                assume !t.
                           FINITE t /\ t SUBSET s
                           ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y))) [103];
                !x g n y.
                    (!z. z < n ==> x z = g z)
                    ==> (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}}
                              ==> ~(l z y /\ ~l y z))) =
                        (y IN
                         s DIFF {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                         (!z.
                              z IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (g m) y}}
                              ==> ~(l z y /\ ~l y z))) [104]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (SET_TAC []),4,6,98,97,101,103;
                !n x.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [105]
                proof
                  let n be num;
                  let x be num->A;
                  (!z.
                       z < n
                       ==> (x z IN s /\ ~(?m. m < z /\ l (x m) (x z))) /\
                           (!z'.
                                z' IN s /\ ~(?m. m < z /\ l (x m) z')
                                ==> ~(l z' (x z) /\ ~l (x z) z')))
                  ==> (?y.
                           (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                           (!z.
                                z IN s /\ ~(?m. m < n /\ l (x m) z)
                                ==> ~(l z y /\ ~l y z))) [106]
                  proof
                    assume !z.
                               z < n
                               ==> (x z IN s /\
                                    ~(?m. m < z /\ l (x m) (x z))) /\
                                   (!z'.
                                        z' IN s /\
                                        ~(?m. m < z /\ l (x m) z')
                                        ==> ~(l z' (x z) /\
                                              ~l (x z) z')) [107];
                    (?y. y IN s /\ (!x'. x' < n ==> ~l (x x') y))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [108]
                    proof
                      assume ?y.
                                 y IN s /\
                                 (!x'. x' < n ==> ~l (x x') y) [109];
                      !y.
                          (y IN s /\ (!m. m < n ==> ~l (x m) y)) /\
                          (!y'.
                               l y' y /\ ~l y y'
                               ==> ~(y' IN s /\
                                     (!m. m < n ==> ~l (x m) y')))
                          ==> (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                              (!z.
                                   z IN s /\ ~(?m. m < n /\ l (x m) z)
                                   ==> l z y
                                   ==> l y z) [110]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "*"; ""] (ASM SET_TAC []),4,6,97,101,107,109;
                      (?x'.
                           (x' IN s /\ (!m. m < n ==> ~l (x m) x')) /\
                           (!y.
                                l y x' /\ ~l x' y
                                ==> ~(y IN s /\
                                      (!m. m < n ==> ~l (x m) y))))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [111]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,6,97,101,107,109,110;
                      ((?x'.
                            (\y. y IN s /\ (!m. m < n ==> ~l (x m) y))
                            x')
                       ==> (?x'.
                                (\y.
                                     y IN s /\
                                     (!m. m < n ==> ~l (x m) y))
                                x' /\
                                (!y.
                                     strictly l y x'
                                     ==> ~(\y.
                                               y IN s /\
                                               (!m.
                                                    m < n
                                                    ==> ~l (x m) y))
                                          y)))
                      ==> (?y.
                               (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                               (!z.
                                    z IN s /\ ~(?m. m < n /\ l (x m) z)
                                    ==> l z y
                                    ==> l y z)) [112]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC [strictly])),4,6,97,101,107,109,111;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"; ""] 1 (FIRST_X_ASSUM
  ((o)
     ((o) MP_TAC
        (SPEC
           (parse_term
              "\\y. y IN s /\\ !m:num. m < n ==> ~((l:A->A->bool) (x m) y)")))
     (GEN_REWRITE_RULE I [WF]))),4,6,98,97,101,107,109,112;
                    ((!x'. x' IN IMAGE x {m | m < n} ==> x' IN s)
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   x' IN IMAGE x {m | m < n}
                                   ==> ~l x' y)))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> l z y
                                  ==> l y z)) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (ASM_SIMP_TAC [FORALL_IN_IMAGE; IN_ELIM_THM]),4,6,98,97,101,107,108;
                    (IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (REWRITE_TAC [SUBSET; TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),4,6,98,97,101,107,113;
                    (FINITE (IMAGE x {m | m < n}) /\
                     IMAGE x {m | m < n} SUBSET s
                     ==> (?y.
                              y IN s /\
                              (!x'.
                                   ~(x' IN IMAGE x {m | m < n} /\
                                     l x' y))))
                    ==> (?y.
                             (y IN s /\ ~(?m. m < n /\ l (x m) y)) /\
                             (!z.
                                  z IN s /\ ~(?m. m < n /\ l (x m) z)
                                  ==> ~(l z y /\ ~l y z))) [115]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; "*"] 1 (SIMP_TAC [FINITE_IMAGE; FINITE_NUMSEG_LT]),4,6,98,97,101,107,114;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; "*"] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "IMAGE (x:num->A) {m | m < n}")))),4,6,98,97,101,103,107,115;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_ELIM_THM]),4,6,98,97,101,103,106;
                !x n.
                    (!z.
                         z < n
                         ==> x z IN
                             s DIFF
                             {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                             (!z'.
                                  z' IN
                                  s DIFF
                                  {a | ?m.
                                           m < z /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z' (x z) /\ ~l (x z) z')))
                    ==> (?y.
                             y IN
                             s DIFF
                             {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                             (!z.
                                  z IN
                                  s DIFF
                                  {a | ?m.
                                           m < n /\
                                           a IN {y | l (x m) y}}
                                  ==> ~(l z y /\ ~l y z))) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:num->A"; parse_term "n:num"]),4,6,98,97,101,103,105;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (x m) y}}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN
                          s DIFF
                          {a | ?m. m < n /\ a IN {y | l (g m) y}} /\
                          (!z.
                               z IN
                               s DIFF
                               {a | ?m. m < n /\ a IN {y | l (g m) y}}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF
                              {a | ?m. m < z /\ a IN {y | l (x m) y}} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   {a | ?m.
                                            m < z /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF
                              {a | ?m. m < n /\ a IN {y | l (x m) y}} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   {a | ?m.
                                            m < n /\
                                            a IN {y | l (x m) y}}
                                   ==> ~(l z y /\ ~l y z)))) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,97,101,103,104,116;
                (!x g n y.
                     (!z. z < n ==> x z = g z)
                     ==> (y IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (x m) y} | m < n}
                               ==> ~(l z y /\ ~l y z))) =
                         (y IN s DIFF UNIONS {{y | l (g m) y} | m < n} /\
                          (!z.
                               z IN
                               s DIFF UNIONS {{y | l (g m) y} | m < n}
                               ==> ~(l z y /\ ~l y z)))) /\
                (!x n.
                     (!z.
                          z < n
                          ==> x z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < z} /\
                              (!z'.
                                   z' IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < z}
                                   ==> ~(l z' (x z) /\ ~l (x z) z')))
                     ==> (?y.
                              y IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                              (!z.
                                   z IN
                                   s DIFF
                                   UNIONS {{y | l (x m) y} | m < n}
                                   ==> ~(l z y /\ ~l y z)))) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_GSPEC]),4,6,98,97,101,103,117;
                ?x.
                    !n.
                        x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                        (!z.
                             z IN
                             s DIFF UNIONS {{y | l (x m) y} | m < n}
                             ==> ~(l z (x n) /\ ~l (x n) z)) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (MATCH_MP WF_REC_EXISTS WF_num)),4,6,98,97,101,103,118;
                !x.
                    (!n z.
                         z IN s /\ ~(?m. m < n /\ l (x m) z)
                         ==> ~(l z (x n) /\ ~l (x n) z))
                    ==> (!n. ~(?m. m < n /\ l (x m) (x n)))
                    ==> (!n. x n IN s)
                    ==> F [120]
                proof
                  let x be num->A;
                  assume !n z.
                             z IN s /\ ~(?m. m < n /\ l (x m) z)
                             ==> ~(l z (x n) /\ ~l (x n) z) [121];
                  assume !n. ~(?m. m < n /\ l (x m) (x n)) [122];
                  assume !n. x n IN s [123];
                  IMAGE x (:num) SUBSET fld l [124]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  (!x'.
                       ~(x' = x')
                       ==> ~(x x' = x x')
                       ==> ~l (x x') (x x')) /\
                  (!x' n.
                       (~(x' = n)
                        ==> ~(x x' = x n)
                        ==> ~l (x x') (x n)) =
                       (~(n = x')
                        ==> ~(x n = x x')
                        ==> ~l (x n) (x x'))) /\
                  (!x' n.
                       x' < n
                       ==> ~(x' = n)
                       ==> ~(x x' = x n)
                       ==> ~l (x x') (x n)) [125]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,101,103,123,122,121;
                  !x' y.
                      ~(x' = y) ==> ~(x x' = x y) ==> ~l (x x') (x y) [126]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,101,103,123,122,121,125;
                  pairwise (\x' y. ~(x x' = x y) ==> ~l (x x') (x y))
                  (:num) [127]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [pairwise; IN_UNIV]),4,6,98,101,103,123,122,121,126;
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [128]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIRWISE_IMAGE]),4,6,98,101,103,123,122,121,127;
                  IMAGE x (:num) SUBSET fld l /\
                  pairwise (\x y. ~l x y) (IMAGE x (:num)) [129]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,6,98,101,103,123,122,121,124,128;
                  FINITE (IMAGE x (:num)) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,6,98,97,101,103,123,122,121,129;
                  (!x'. x x' = x x' ==> x' = x') /\
                  (!x' n.
                       (x x' = x n ==> x' = n) =
                       (x n = x x' ==> n = x')) /\
                  (!x' n. x' < n ==> x x' = x n ==> x' = n) [131]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,6,98,97,101,103,123,122,121;
                  !x' y. x x' = x y ==> x' = y [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WLOG_LT),4,6,98,97,101,103,123,122,121,131;
                  INFINITE (:num) /\
                  (!x' y.
                       x' IN (:num) /\ y IN (:num) /\ x x' = x y
                       ==> x' = y) [133]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [num_INFINITE; IN_UNIV]),4,6,98,97,101,103,123,122,121,132;
                  INFINITE (IMAGE x (:num)) [134]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE),4,6,98,97,101,103,123,122,121,133;
                  FINITE (IMAGE x (:num)) ==> F [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM INFINITE]),4,6,98,97,101,103,123,122,121,134;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(IMAGE (x:num->A) (:num))") MP_TAC),4,6,98,97,101,103,123,122,121,130,135;
                ~(?x.
                      ((!n. x n IN s) /\
                       (!n. ~(?m. m < n /\ l (x m) (x n)))) /\
                      (!n z.
                           z IN s /\ ~(?m. m < n /\ l (x m) z)
                           ==> ~(l z (x n) /\ ~l (x n) z))) [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num->A") STRIP_ASSUME_TAC)),4,6,98,97,101,103,120;
                ~(?x.
                      !n.
                          (x n IN s /\ ~(?m. m < n /\ l (x m) (x n))) /\
                          (!z.
                               z IN s /\ ~(?m. m < n /\ l (x m) z)
                               ==> ~(l z (x n) /\ ~l (x n) z))) [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),4,6,98,97,101,103,136;
                (?x.
                     !n.
                         x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\
                         (!z.
                              z IN
                              s DIFF UNIONS {{y | l (x m) y} | m < n}
                              ==> ~(l z (x n) /\ ~l (x n) z)))
                ==> F [138]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM]),4,6,98,97,101,103,137;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?x:num->A.\n        !n. x n IN s DIFF UNIONS {{y | l (x m) y} | m < n} /\\\n            !z. z IN s DIFF UNIONS {{y | l (x m) y} | m < n}\n                ==> ~(l z (x n) /\\ ~(l (x n) z))")
  MP_TAC),4,6,98,97,101,103,119,138;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> (?y. y IN s /\ (!x. ~(x IN t /\ l x y)))) [139]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,101,102;
              ~(!t.
                    FINITE t /\ t SUBSET s
                    ==> ~(!y. y IN s ==> (?x. x IN t /\ l x y))) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV TOP_DEPTH_CONV)
  [NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM]),4,6,98,97,101,139;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [MESON []
     (parse_term "(?x. P x /\\ Q x /\\ R x) <=> ~(!x. P x /\\ Q x ==> ~R x)")]),4,6,98,97,101,140;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,6,98,97,100;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "s:A->bool")),4,6,98,97,99;
        WF (strictly l) /\
        (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
        ==> (!s.
                 s SUBSET fld l
                 ==> (?t.
                          FINITE t /\
                          t SUBSET s /\
                          (!y. y IN s ==> (?x. x IN t /\ l x y)))) [141]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,6,96;
        ((!s.
              s SUBSET fld l
              ==> (?t.
                       FINITE t /\
                       t SUBSET s /\
                       (!y. y IN s ==> (?x. x IN t /\ l x y))))
         ==> (!x.
                  (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
        ((!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))
         ==> (!x.
                  (!n. x n IN fld l)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
        ((!x.
              (!n. x n IN fld l)
              ==> (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!m n. m <= n ==> l (x (r m)) (x (r n)))))
         ==> WF (strictly l) /\
             (!s.
                  s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                  ==> FINITE s)) /\
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)
         ==> (!s.
                  s SUBSET fld l
                  ==> (?t.
                           FINITE t /\
                           t SUBSET s /\
                           (!y. y IN s ==> (?x. x IN t /\ l x y))))) [142]
          by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT CONJ_TAC),4,6,7,18,62,141;
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (!x.
             (!n. x n IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!m n. m <= n ==> l (x (r m)) (x (r n))))) /\
        (!s.
             s SUBSET fld l
             ==> (?t.
                      FINITE t /\
                      t SUBSET s /\
                      (!y. y IN s ==> (?x. x IN t /\ l x y)))) =
        (WF (strictly l) /\
         (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [143]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(p ==> q) /\\ (q ==> r) /\\ (r ==> s) /\\ (s ==> p)\n    ==> (p <=> q) /\\ (p <=> r) /\\ (p <=> s)"))),4,6,142;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,6,143;
      ~(!x y z. l x y /\ l y z ==> l x z)
      ==> ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!x.
                (!n. x n IN fld l)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
          ((!x y z. l x y /\ l y z ==> l x z) /\
           (!s.
                s SUBSET fld l
                ==> (?t.
                         FINITE t /\
                         t SUBSET s /\
                         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
          ((!x y z. l x y /\ l y z ==> l x z) /\
           WF (strictly l) /\
           (!s.
                s SUBSET fld l /\ pairwise (\x y. ~l x y) s
                ==> FINITE s)) [144]
      proof
        assume ~(!x y z. l x y /\ l y z ==> l x z) [145];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,145;
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!x.
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
      ((!x y z. l x y /\ l y z ==> l x z) /\
       (!s.
            s SUBSET fld l
            ==> (?t.
                     FINITE t /\
                     t SUBSET s /\
                     (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
      ((!x y z. l x y /\ l y z ==> l x z) /\
       WF (strictly l) /\
       (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [146]
        by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "!x y z:A. l x y /\\ l y z ==> l x z")),4,5,144;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,146;
    ~(!x. x IN fld l ==> l x x)
    ==> ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
             (!m n. m < n ==> r m < r n) /\
             (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
             FINITE t /\
             t SUBSET s /\
             (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [147]
    proof
      assume ~(!x. x IN fld l ==> l x x) [148];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),148;
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    (!x.
    (!n. x n IN fld l)
    ==> (?r.
         (!m n. m < n ==> r m < r n) /\
         (!m n. m <= n ==> l (x (r m)) (x (r n)))))) /\
    ((!x. x IN fld l ==> l x x) /\
    (!x y z. l x y /\ l y z ==> l x z) /\
    (!s.
    s SUBSET fld l
    ==> (?t.
         FINITE t /\
         t SUBSET s /\
         (!y. y IN s ==> (?x. x IN t /\ l x y))))) =
    (((!x. x IN fld l ==> l x x) /\ (!x y z. l x y /\ l y z ==> l x z)) /\
    WF (strictly l) /\
    (!s. s SUBSET fld l /\ pairwise (\x y. ~l x y) s ==> FINITE s)) [149]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "!x:A. x IN fld l ==> l x x")),3,147;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [wqoset; qoset; antichain; FORALL_AND_THM]),149;
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\
    (!x.
         (!n. x n IN fld l)
         ==> (?r.
                  (!m n. m < n ==> r m < r n) /\
                  (!i j. i <= j ==> l (x (r i)) (x (r j))))))) /\
  (!(l :A->A->bool).
   wqoset l =
   (qoset l /\ WF (strictly l) /\ (!s. antichain l s ==> FINITE s))) [150]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n:num. x n IN fld l) ==> ?i j. i < j /\\ l (x i) (x j)) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        !x. (!n. x n IN fld l)\n            ==> ?r:num->num.\n                    (!m n. m < n ==> r(m) < r(n)) /\\\n                    (!i j. i <= j ==> l (x(r i)) (x(r j)))) /\\\n   (!l:A->A->bool.\n        wqoset l <=>\n        qoset l /\\\n        WF(strictly l) /\\\n        !s. antichain l s ==> FINITE s)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),150;
|miz})];;

let WQOSET_IMP_WF = Miz3_inline.prove
 (`!l:A->A->bool. wqoset l ==> WF(strictly l)`,
  ("@binding:Library/wo.ml:469:4:WQOSET_IMP_WF:0", {miz|!(l:A->A->bool). (wqoset l ==> WF (strictly l)) by SIMP_TAC [WQOSET_ANTICHAIN];
|miz}));;

let WQOSET_WF_SUPERSET = Miz3_inline.prove
 (`!l m:A->A->bool.
        wqoset l /\ qoset m /\ fld m SUBSET fld l /\ (!x y. l x y ==> m x y)
        ==> WF(strictly m)`,
  ("@binding:Library/wo.ml:473:4:WQOSET_WF_SUPERSET:0", {miz|!(l:A->A->bool) m. (wqoset l /\
qoset m /\
fld m SUBSET fld l /\
(forall x y. l x y ==> m x y)
==> WF (strictly m)) by MESON_TAC [WQOSET_SUPERSET; WQOSET_IMP_WF];
|miz}));;

let WQOSET_WF_SUPERSET_EQ = Miz3_inline.prove
 (`!l:A->A->bool.
        wqoset l <=>
        qoset l /\
        !m. qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
            ==> WF(strictly m)`,
  ("@binding:Library/wo.ml:479:4:WQOSET_WF_SUPERSET_EQ:0", {miz|(!(l :A->A->bool).
 wqoset l =
 (qoset l /\
  (!m.
       qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
       ==> WF (strictly m)))) [1]
proof
  let l be A->A->bool;
  wqoset l
  ==> qoset l /\
      (!m.
           qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
           ==> WF (strictly m)) [2]
    by MESON_TAC [WQOSET_WF_SUPERSET; WQOSET_IMP_QOSET; SUBSET_REFL];
  (!m.
       qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
       ==> WF (strictly m))
  ==> qoset l
  ==> wqoset l [3]
  proof
    assume !m.
               qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
               ==> WF (strictly m) [4];
    assume qoset l [5];
    !a. (!n. a n IN fld l) ==> (?i j. i < j /\ l (a i) (a j)) [6]
    proof
      let a be num->A;
      (!n. a n IN fld l) ==> (?i j. i < j /\ l (a i) (a j)) [7]
      proof
        assume !n. a n IN fld l [8];
        (!i j. i < j ==> ~l (a i) (a j)) ==> F [9]
        proof
          assume !i j. i < j ==> ~l (a i) (a j) [10];
          (!i j. i < j ==> ~l (a i) (a j))
          ==> (!n. a n IN {x | ?y. l x y \/ l y x})
          ==> {x | ?y.
                       (l x y \/
                        (?i j. i < j /\ l x (a j) /\ l (a i) y)) \/
                       l y x \/
                       (?i j. i < j /\ l y (a j) /\ l (a i) x)} =
              {x | ?y. l x y \/ l y x} [11]
          proof
            assume !i j. i < j ==> ~l (a i) (a j) [12];
            assume !n. a n IN {x | ?y. l x y \/ l y x} [13];
          qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM SET_TAC []),5,13,12;
          {x | ?y.
                   (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) \/
                   l y x \/
                   (?i j. i < j /\ l y (a j) /\ l (a i) x)} =
          {x | ?y. l x y \/ l y x} [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [fld])),5,8,10,11;
          fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
          fld l [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [fld]),5,8,10,14;
          (!x y z. l x y /\ l y z ==> l x z)
          ==> (!x. x IN fld l ==> l x x)
          ==> (!x.
                   x IN fld l
                   ==> l x x \/ (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
              (!x y z.
                   (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
                   (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
                   ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
              ~WF
               (strictly
               (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [16]
          proof
            assume !x y z. l x y /\ l y z ==> l x z [17];
            assume !x. x IN fld l ==> l x x [18];
            !x y z.
                (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
                (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
                ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT_TRANS; LT_CASES]),8,10,18,17;
            !n.
                (l (a (SUC n)) (a n) \/
                 (?i j. i < j /\ l (a (SUC n)) (a j) /\ l (a i) (a n))) /\
                ~(l (a n) (a (SUC n)) \/
                  (?i j. i < j /\ l (a n) (a j) /\ l (a i) (a (SUC n)))) [20]
            proof
              let n be num;
              l (a (SUC n)) (a n) \/
              (?i j. i < j /\ l (a (SUC n)) (a j) /\ l (a i) (a n)) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n < SUC n")]),8,10,18,17;
              !l' k. ~(k < l' /\ l (a n) (a l') /\ l (a k) (a (SUC n))) [22]
              proof
                let l k be num;
                (l :A->A->bool) (a k) (a (SUC n))
                ==> (l :A->A->bool) (a n) (a (l :num))
                ==> k < (l :num)
                ==> F [23]
                proof
                  assume (l :A->A->bool) (a k) (a (SUC n)) [24];
                  assume (l :A->A->bool) (a n) (a (l :num)) [25];
                  assume k < (l :num) [26];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(n < l) /\\ ~(k < SUC n) ==> ~(k < l)")]),8,10,18,17,26,25,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),8,10,18,17,23;
              !i j. ~(i < j /\ l (a n) (a j) /\ l (a i) (a (SUC n))) [27]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "k:num"; parse_term "l:num"]),8,10,18,17,22;
              ~(l (a n) (a (SUC n)) \/
                (?i j. i < j /\ l (a n) (a j) /\ l (a i) (a (SUC n)))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "n < SUC n"); NOT_EXISTS_THM]),8,10,18,17,27;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),8,10,18,17,21,28;
            ?s.
                !n.
                    (l (s (SUC n)) (s n) \/
                     (?i j.
                          i < j /\ l (s (SUC n)) (a j) /\ l (a i) (s n))) /\
                    ~(l (s n) (s (SUC n)) \/
                      (?i j.
                           i < j /\
                           l (s n) (a j) /\
                           l (a i) (s (SUC n)))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:num->A")),8,10,18,17,20;
            ~WF
             (strictly
             (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [WF_DCHAIN; strictly]),8,10,18,17,29;
            (!x y z.
                 (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
                 (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
                 ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
            ~WF
             (strictly
             (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),8,10,18,17,19,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),8,10,18,17,31;
          (!x.
               x IN fld l
               ==> l x x \/ (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
          (!x y z.
               (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
               (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
               ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
          ~WF
           (strictly
           (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [qoset]))),5,8,10,16;
          fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
          fld l
          ==> (!x.
                   x IN
                   fld
                   (\x y.
                        l x y \/
                        (?i j. i < j /\ l x (a j) /\ l (a i) y))
                   ==> l x x \/ (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
              (!x y z.
                   (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
                   (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
                   ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
              ~WF
               (strictly
               (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,8,10,32;
          fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
          fld l /\
          (fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
           fld l
           ==> (!x.
                    x IN
                    fld
                    (\x y.
                         l x y \/
                         (?i j. i < j /\ l x (a j) /\ l (a i) y))
                    ==> l x x \/
                        (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
               (!x y z.
                    (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
                    (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
                    ==> l x z \/
                        (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
               ~WF
                (strictly
                (\x y.
                     l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,8,10,15,33;
          (!x.
               x IN
               fld
               (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))
               ==> l x x \/ (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
          (!x y z.
               (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
               (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
               ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
          fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
          fld l /\
          ~WF
           (strictly
           (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "r /\\ (r ==> p /\\ q /\\ s) ==> p /\\ q /\\ r /\\ s"))),5,8,10,34;
          (!x.
               x IN
               fld
               (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))
               ==> l x x \/ (?i j. i < j /\ l x (a j) /\ l (a i) x)) /\
          (!x y z.
               (l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
               (l y z \/ (?i j. i < j /\ l y (a j) /\ l (a i) z))
               ==> l x z \/ (?i j. i < j /\ l x (a j) /\ l (a i) z)) /\
          fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
          fld l /\
          (!x y.
               l x y
               ==> l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
          ~WF
           (strictly
           (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC []),5,8,10,35;
          (qoset
           (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) /\
           fld (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y)) =
           fld l /\
           (!x y.
                l x y
                ==> (\x y.
                         l x y \/
                         (?i j. i < j /\ l x (a j) /\ l (a i) y))
                    x
                    y)
           ==> WF
               (strictly
               (\x y. l x y \/ (?i j. i < j /\ l x (a j) /\ l (a i) y))))
          ==> F [37]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [qoset; NOT_IMP; GSYM CONJ_ASSOC])),5,8,10,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\x y:A. l x y \\/ ?i j:num. i < j /\\ l x (a j) /\\ l (a i) y")))),5,4,8,10,37;
        ~(!i j. i < j ==> ~l (a i) (a j)) [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term "~(!i j. P i j ==> ~Q i j) ==> ?i j. P i j /\\ Q i j"))),5,4,8,38;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),5,4,7;
    !x. (!n. x n IN fld l) ==> (?i j. i < j /\ l (x i) (x j)) [39]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "a:num->A")),5,4,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [WQOSET_NOBAD]),5,4,39;
  qoset l /\
  (!m.
       qoset m /\ fld m = fld l /\ (!x y. l x y ==> m x y)
       ==> WF (strictly m))
  ==> wqoset l [40] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,40;
|miz}));;

let WOSET_WQOSET = Miz3_inline.prove
 (`!l:A->A->bool. woset l <=> toset l /\ wqoset l`,
  ("@binding:Library/wo.ml:507:4:WOSET_WQOSET:0", {miz|!(l:A->A->bool). (woset l <=> toset l /\ wqoset l)
proof
  let l be A->A->bool;
  woset l ==> toset l /\ wqoset l [forward] by SIMP_TAC [WOSET_IMP_TOSET; WOSET_IMP_WQOSET];
  toset l /\ wqoset l ==> woset l [backward]
  proof
    toset l /\ wqoset l
    ==> (forall x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [sufficient] by (REWRITE_TAC [toset] THEN STRIP_TAC);
  qed by SIMP_TAC [WOSET_WF; PROPERLY_EQ_STRICTLY; WQOSET_IMP_WF; TOSET_IMP_POSET], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Restrictions of ordered sets.                                             *)
(* ------------------------------------------------------------------------- *)

let FLD_RESTRICT_QOSET = Miz3_inline.prove
 (`!(l:A->A->bool) P.
        qoset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}`,
  ("@binding:Library/wo.ml:517:4:FLD_RESTRICT_QOSET:0", {miz|!(l:A->A->bool) P. (qoset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}) by (REWRITE_TAC [qoset; fld] THEN SET_TAC []);
|miz}));;

let FLD_RESTRICT_POSET = Miz3_inline.prove
 (`!(l:A->A->bool) P.
        poset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}`,
  ("@binding:Library/wo.ml:522:4:FLD_RESTRICT_POSET:0", {miz|!(l:A->A->bool) P. (poset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}) by SIMP_TAC [FLD_RESTRICT_QOSET; POSET_IMP_QOSET];
|miz}));;

let FLD_RESTRICT_TOSET = Miz3_inline.prove
 (`!(l:A->A->bool) P.
        toset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}`,
  ("@binding:Library/wo.ml:527:4:FLD_RESTRICT_TOSET:0", {miz|!(l:A->A->bool) P. (toset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}) by SIMP_TAC [FLD_RESTRICT_QOSET; TOSET_IMP_QOSET];
|miz}));;

let FLD_RESTRICT_WOSET = Miz3_inline.prove
 (`!(l:A->A->bool) P.
        woset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}`,
  ("@binding:Library/wo.ml:532:4:FLD_RESTRICT_WOSET:0", {miz|!(l:A->A->bool) P. (woset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}) by SIMP_TAC [FLD_RESTRICT_QOSET; WOSET_IMP_QOSET];
|miz}));;

let FLD_RESTRICT_WQOSET = Miz3_inline.prove
 (`!(l:A->A->bool) P.
       wqoset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}`,
  ("@binding:Library/wo.ml:537:4:FLD_RESTRICT_WQOSET:0", {miz|!(l:A->A->bool) P. (wqoset l ==> fld (\x y. P x /\ P y /\ l x y) = {x | x IN fld l /\ P x}) by SIMP_TAC [FLD_RESTRICT_QOSET; WQOSET_IMP_QOSET];
|miz}));;

let QOSET_RESTRICT = Miz3_inline.prove
 (`!(l:A->A->bool) P. qoset l ==> qoset (\x y. P x /\ P y /\ l x y)`,
  ("@binding:Library/wo.ml:542:4:QOSET_RESTRICT:0", {miz|!(l:A->A->bool) P. (qoset l ==> qoset (\x y. P x /\ P y /\ l x y)) by (REWRITE_TAC [qoset; fld] THEN SET_TAC []);
|miz}));;

let POSET_RESTRICT = Miz3_inline.prove
 (`!(l:A->A->bool) P. poset l ==> poset (\x y. P x /\ P y /\ l x y)`,
  ("@binding:Library/wo.ml:546:4:POSET_RESTRICT:0", {miz|!(l:A->A->bool) P. (poset l ==> poset (\x y. P x /\ P y /\ l x y)) by (REWRITE_TAC [poset; fld] THEN SET_TAC []);
|miz}));;

let TOSET_RESTRICT = Miz3_inline.prove
 (`!(l:A->A->bool) P. toset l ==> toset (\x y. P x /\ P y /\ l x y)`,
  ("@binding:Library/wo.ml:550:4:TOSET_RESTRICT:0", {miz|!(l:A->A->bool) P. (toset l ==> toset (\x y. P x /\ P y /\ l x y)) by (REWRITE_TAC [toset; fld] THEN SET_TAC []);
|miz}));;

let WOSET_RESTRICT = Miz3_inline.prove
 (`!(l:A->A->bool) P. woset l ==> woset (\x y. P x /\ P y /\ l x y)`,
  ("@binding:Library/wo.ml:554:4:WOSET_RESTRICT:0", {miz|!(l:A->A->bool) P. (woset l ==> woset (\x y. P x /\ P y /\ l x y))
proof
  let l be A->A->bool;
  let P be A->bool;
qed by (SIMP_TAC [WOSET_POSET; FLD_RESTRICT_POSET; POSET_RESTRICT] THEN SET_TAC []);
|miz}));;

let WQOSET_RESTRICT = Miz3_inline.prove
 (`!(l:A->A->bool) P. wqoset l ==> wqoset (\x y. P x /\ P y /\ l x y)`,
  ("@binding:Library/wo.ml:560:4:WQOSET_RESTRICT:0", {miz|!(l:A->A->bool) P. (wqoset l ==> wqoset (\x y. P x /\ P y /\ l x y))
proof
  let l be A->A->bool;
  let P be A->bool;
qed by (SIMP_TAC [WQOSET_NOBAD_SUBSEQ; FLD_RESTRICT_QOSET; QOSET_RESTRICT] THEN SET_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finite sets have maximal/minimal/greatest/least in various senses.        *)
(* ------------------------------------------------------------------------- *)

let QOSET_MIN,QOSET_MAX = ((Miz3_inline.theorem "@binding:Library/wo.ml:570:4:QOSET_MIN:0" {miz|(!(l :A->A->bool).
 !s.
     qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) [1]
proof
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a)))) [2]
  proof
    let l be A->A->bool;
    qoset l
    ==> (!s.
    FINITE s
    ==> ~(s = {})
    ==> s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) [3]
    proof
      assume qoset l [4];
      !a s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(a IN s) /\
           FINITE s) /\
          a IN fld l /\
          s SUBSET fld l
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [5]
      proof
        let a be A;
        let s be A->bool;
        s SUBSET fld l
        ==> a IN fld l
        ==> (~(s = {}) /\ s SUBSET fld l
             ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
            ~(a IN s) /\
            FINITE s
        ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
            (?a'.
                 a' IN s /\
                 ~strictly l a a' /\
                 (!x'. x' IN s ==> ~strictly l x' a')) [6]
        proof
          assume s SUBSET fld l [7];
          assume a IN fld l [8];
          s = {}
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [9]
          proof
            assume s = {} [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),4,8,7,10;
          ~(s = {})
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [11]
          proof
            assume ~(s = {}) [12];
            ~(s = {})
            ==> (!x. x IN s ==> (?y. l x y \/ l y x))
            ==> (?y. l a y \/ l y a)
            ==> (!x. (?y. l x y \/ l y x) ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z)
            ==> (?a. a IN s /\ (!x. x IN s ==> ~(l x a /\ ~l a x))) /\
                ~(a IN s) /\
                FINITE s
            ==> (!x'. x' IN s ==> ~(l x' a /\ ~l a x')) \/
                (?a'.
                     a' IN s /\
                     ~(l a a' /\ ~l a' a) /\
                     (!x'. x' IN s ==> ~(l x' a' /\ ~l a' x'))) [13]
            proof
              assume ~(s = {}) [14];
              assume !x. x IN s ==> (?y. l x y \/ l y x) [15];
              assume ?y. l a y \/ l y a [16];
              assume (!x. (?y. l x y \/ l y x) ==> l x x) /\
                     (!x y z. l x y /\ l y z ==> l x z) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM METIS_TAC []),17,16,15,14;
            (?a. a IN s /\ (!x. x IN s ==> ~(l x a /\ ~l a x))) /\
            ~(a IN s) /\
            FINITE s
            ==> (!x'. x' IN s ==> ~(l x' a /\ ~l a x')) \/
                (?a'.
                     a' IN s /\
                     ~(l a a' /\ ~l a' a) /\
                     (!x'. x' IN s ==> ~(l x' a' /\ ~l a' x'))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [qoset; SUBSET; fld; IN_ELIM_THM])),4,8,7,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),4,8,7,12,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,8,7,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),4,6;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s) /\
          x IN fld l /\
          s SUBSET fld l
          ==> ~strictly l x x /\ (!x'. x' IN s ==> ~strictly l x' x) \/
              (?a.
                   a IN s /\
                   ~strictly l x a /\
                   (!x'. x' IN s ==> ~strictly l x' a)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),4,5;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s) /\
          x INSERT s SUBSET fld l
          ==> (?a.
                   a IN x INSERT s /\
                   (!x'. x' IN x INSERT s ==> ~strictly l x' a)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; EXISTS_IN_INSERT; INSERT_SUBSET]),4,19;
      (~(({} :A->bool) = ({} :A->bool))
       ==> ({} :A->bool) SUBSET fld l
       ==> (?a.
                a IN ({} :A->bool) /\
                (!x. x IN ({} :A->bool) ==> ~strictly l x a))) /\
      (!x s.
           (~(s = ({} :A->bool))
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s
           ==> ~(x INSERT s = ({} :A->bool))
           ==> x INSERT s SUBSET fld l
           ==> (?a.
                    a IN x INSERT s /\
                    (!x'. x' IN x INSERT s ==> ~strictly l x' a))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; NOT_INSERT_EMPTY]),4,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x)))) [22]
  proof
    let l be A->A->bool;
    qoset l
    ==> (!s.
    FINITE s
    ==> ~(s = {})
    ==> s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) [23]
    proof
      assume qoset l [24];
      !a s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(a IN s) /\
           FINITE s) /\
          a IN fld l /\
          s SUBSET fld l
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [25]
      proof
        let a be A;
        let s be A->bool;
        s SUBSET fld l
        ==> a IN fld l
        ==> (~(s = {}) /\ s SUBSET fld l
             ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
            ~(a IN s) /\
            FINITE s
        ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
            (?a'.
                 a' IN s /\
                 ~strictly l a' a /\
                 (!x'. x' IN s ==> ~strictly l a' x')) [26]
        proof
          assume s SUBSET fld l [27];
          assume a IN fld l [28];
          s = {}
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [29]
          proof
            assume s = {} [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),24,28,27,30;
          ~(s = {})
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [31]
          proof
            assume ~(s = {}) [32];
            ~(s = {})
            ==> (!x. x IN s ==> (?y. l x y \/ l y x))
            ==> (?y. l a y \/ l y a)
            ==> (!x. (?y. l x y \/ l y x) ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z)
            ==> (?a. a IN s /\ (!x. x IN s ==> ~(l a x /\ ~l x a))) /\
                ~(a IN s) /\
                FINITE s
            ==> (!x'. x' IN s ==> ~(l a x' /\ ~l x' a)) \/
                (?a'.
                     a' IN s /\
                     ~(l a' a /\ ~l a a') /\
                     (!x'. x' IN s ==> ~(l a' x' /\ ~l x' a'))) [33]
            proof
              assume ~(s = {}) [34];
              assume !x. x IN s ==> (?y. l x y \/ l y x) [35];
              assume ?y. l a y \/ l y a [36];
              assume (!x. (?y. l x y \/ l y x) ==> l x x) /\
                     (!x y z. l x y /\ l y z ==> l x z) [37];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM METIS_TAC []),37,36,35,34;
            (?a. a IN s /\ (!x. x IN s ==> ~(l a x /\ ~l x a))) /\
            ~(a IN s) /\
            FINITE s
            ==> (!x'. x' IN s ==> ~(l a x' /\ ~l x' a)) \/
                (?a'.
                     a' IN s /\
                     ~(l a' a /\ ~l a a') /\
                     (!x'. x' IN s ==> ~(l a' x' /\ ~l x' a'))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [qoset; SUBSET; fld; IN_ELIM_THM])),24,28,27,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),24,28,27,32,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),24,28,27,29,31;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),24,26;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s) /\
          x IN fld l /\
          s SUBSET fld l
          ==> ~strictly l x x /\ (!x'. x' IN s ==> ~strictly l x x') \/
              (?a.
                   a IN s /\
                   ~strictly l a x /\
                   (!x'. x' IN s ==> ~strictly l a x')) [39]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),24,25;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s) /\
          x INSERT s SUBSET fld l
          ==> (?a.
                   a IN x INSERT s /\
                   (!x'. x' IN x INSERT s ==> ~strictly l a x')) [40]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; EXISTS_IN_INSERT; INSERT_SUBSET]),24,39;
      (~(({} :A->bool) = ({} :A->bool))
       ==> ({} :A->bool) SUBSET fld l
       ==> (?a.
                a IN ({} :A->bool) /\
                (!x. x IN ({} :A->bool) ==> ~strictly l a x))) /\
      (!x s.
           (~(s = ({} :A->bool))
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s
           ==> ~(x INSERT s = ({} :A->bool))
           ==> x INSERT s SUBSET fld l
           ==> (?a.
                    a IN x INSERT s /\
                    (!x'. x' IN x INSERT s ==> ~strictly l a x'))) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; NOT_INSERT_EMPTY]),24,40;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),24,41;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),23;
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a)))) /\
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x)))) [42]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,22;
  (!(l :A->A->bool).
   !s.
       qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
  (!(l :A->A->bool).
   !s.
       qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),42;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l s:A->bool.\n        qoset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(strictly l x a)) /\\\n   (!l s:A->bool.\n        qoset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(strictly l a x))") (ACCEPT_TAC o CONJUNCT1)),43;
|miz}),(Miz3_inline.theorem "@binding:Library/wo.ml:570:14:QOSET_MAX:0" {miz|(!(l :A->A->bool).
 !s.
     qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) [1]
proof
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a)))) [2]
  proof
    let l be A->A->bool;
    qoset l
    ==> (!s.
    FINITE s
    ==> ~(s = {})
    ==> s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) [3]
    proof
      assume qoset l [4];
      !a s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(a IN s) /\
           FINITE s) /\
          a IN fld l /\
          s SUBSET fld l
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [5]
      proof
        let a be A;
        let s be A->bool;
        s SUBSET fld l
        ==> a IN fld l
        ==> (~(s = {}) /\ s SUBSET fld l
             ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
            ~(a IN s) /\
            FINITE s
        ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
            (?a'.
                 a' IN s /\
                 ~strictly l a a' /\
                 (!x'. x' IN s ==> ~strictly l x' a')) [6]
        proof
          assume s SUBSET fld l [7];
          assume a IN fld l [8];
          s = {}
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [9]
          proof
            assume s = {} [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),4,8,7,10;
          ~(s = {})
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l x' a) \/
              (?a'.
                   a' IN s /\
                   ~strictly l a a' /\
                   (!x'. x' IN s ==> ~strictly l x' a')) [11]
          proof
            assume ~(s = {}) [12];
            ~(s = {})
            ==> (!x. x IN s ==> (?y. l x y \/ l y x))
            ==> (?y. l a y \/ l y a)
            ==> (!x. (?y. l x y \/ l y x) ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z)
            ==> (?a. a IN s /\ (!x. x IN s ==> ~(l x a /\ ~l a x))) /\
                ~(a IN s) /\
                FINITE s
            ==> (!x'. x' IN s ==> ~(l x' a /\ ~l a x')) \/
                (?a'.
                     a' IN s /\
                     ~(l a a' /\ ~l a' a) /\
                     (!x'. x' IN s ==> ~(l x' a' /\ ~l a' x'))) [13]
            proof
              assume ~(s = {}) [14];
              assume !x. x IN s ==> (?y. l x y \/ l y x) [15];
              assume ?y. l a y \/ l y a [16];
              assume (!x. (?y. l x y \/ l y x) ==> l x x) /\
                     (!x y z. l x y /\ l y z ==> l x z) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM METIS_TAC []),17,16,15,14;
            (?a. a IN s /\ (!x. x IN s ==> ~(l x a /\ ~l a x))) /\
            ~(a IN s) /\
            FINITE s
            ==> (!x'. x' IN s ==> ~(l x' a /\ ~l a x')) \/
                (?a'.
                     a' IN s /\
                     ~(l a a' /\ ~l a' a) /\
                     (!x'. x' IN s ==> ~(l x' a' /\ ~l a' x'))) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [qoset; SUBSET; fld; IN_ELIM_THM])),4,8,7,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),4,8,7,12,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),4,8,7,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),4,6;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s) /\
          x IN fld l /\
          s SUBSET fld l
          ==> ~strictly l x x /\ (!x'. x' IN s ==> ~strictly l x' x) \/
              (?a.
                   a IN s /\
                   ~strictly l x a /\
                   (!x'. x' IN s ==> ~strictly l x' a)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),4,5;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s) /\
          x INSERT s SUBSET fld l
          ==> (?a.
                   a IN x INSERT s /\
                   (!x'. x' IN x INSERT s ==> ~strictly l x' a)) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; EXISTS_IN_INSERT; INSERT_SUBSET]),4,19;
      (~(({} :A->bool) = ({} :A->bool))
       ==> ({} :A->bool) SUBSET fld l
       ==> (?a.
                a IN ({} :A->bool) /\
                (!x. x IN ({} :A->bool) ==> ~strictly l x a))) /\
      (!x s.
           (~(s = ({} :A->bool))
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
           ~(x IN s) /\
           FINITE s
           ==> ~(x INSERT s = ({} :A->bool))
           ==> x INSERT s SUBSET fld l
           ==> (?a.
                    a IN x INSERT s /\
                    (!x'. x' IN x INSERT s ==> ~strictly l x' a))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; NOT_INSERT_EMPTY]),4,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x)))) [22]
  proof
    let l be A->A->bool;
    qoset l
    ==> (!s.
    FINITE s
    ==> ~(s = {})
    ==> s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) [23]
    proof
      assume qoset l [24];
      !a s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(a IN s) /\
           FINITE s) /\
          a IN fld l /\
          s SUBSET fld l
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [25]
      proof
        let a be A;
        let s be A->bool;
        s SUBSET fld l
        ==> a IN fld l
        ==> (~(s = {}) /\ s SUBSET fld l
             ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
            ~(a IN s) /\
            FINITE s
        ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
            (?a'.
                 a' IN s /\
                 ~strictly l a' a /\
                 (!x'. x' IN s ==> ~strictly l a' x')) [26]
        proof
          assume s SUBSET fld l [27];
          assume a IN fld l [28];
          s = {}
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [29]
          proof
            assume s = {} [30];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),24,28,27,30;
          ~(s = {})
          ==> (~(s = {}) /\ s SUBSET fld l
               ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
              ~(a IN s) /\
              FINITE s
          ==> ~strictly l a a /\ (!x'. x' IN s ==> ~strictly l a x') \/
              (?a'.
                   a' IN s /\
                   ~strictly l a' a /\
                   (!x'. x' IN s ==> ~strictly l a' x')) [31]
          proof
            assume ~(s = {}) [32];
            ~(s = {})
            ==> (!x. x IN s ==> (?y. l x y \/ l y x))
            ==> (?y. l a y \/ l y a)
            ==> (!x. (?y. l x y \/ l y x) ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z)
            ==> (?a. a IN s /\ (!x. x IN s ==> ~(l a x /\ ~l x a))) /\
                ~(a IN s) /\
                FINITE s
            ==> (!x'. x' IN s ==> ~(l a x' /\ ~l x' a)) \/
                (?a'.
                     a' IN s /\
                     ~(l a' a /\ ~l a a') /\
                     (!x'. x' IN s ==> ~(l a' x' /\ ~l x' a'))) [33]
            proof
              assume ~(s = {}) [34];
              assume !x. x IN s ==> (?y. l x y \/ l y x) [35];
              assume ?y. l a y \/ l y a [36];
              assume (!x. (?y. l x y \/ l y x) ==> l x x) /\
                     (!x y z. l x y /\ l y z ==> l x z) [37];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM METIS_TAC []),37,36,35,34;
            (?a. a IN s /\ (!x. x IN s ==> ~(l a x /\ ~l x a))) /\
            ~(a IN s) /\
            FINITE s
            ==> (!x'. x' IN s ==> ~(l a x' /\ ~l x' a)) \/
                (?a'.
                     a' IN s /\
                     ~(l a' a /\ ~l a a') /\
                     (!x'. x' IN s ==> ~(l a' x' /\ ~l x' a'))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [qoset; SUBSET; fld; IN_ELIM_THM])),24,28,27,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_IN_EMPTY; strictly; TAUT (parse_term "~(p /\\ ~p)")]),24,28,27,32,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),24,28,27,29,31;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),24,26;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s) /\
          x IN fld l /\
          s SUBSET fld l
          ==> ~strictly l x x /\ (!x'. x' IN s ==> ~strictly l x x') \/
              (?a.
                   a IN s /\
                   ~strictly l a x /\
                   (!x'. x' IN s ==> ~strictly l a x')) [39]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:A"; parse_term "s:A->bool"]),24,25;
      !x s.
          ((~(s = {}) /\ s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s) /\
          x INSERT s SUBSET fld l
          ==> (?a.
                   a IN x INSERT s /\
                   (!x'. x' IN x INSERT s ==> ~strictly l a x')) [40]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_IN_INSERT; EXISTS_IN_INSERT; INSERT_SUBSET]),24,39;
      (~(({} :A->bool) = ({} :A->bool))
       ==> ({} :A->bool) SUBSET fld l
       ==> (?a.
                a IN ({} :A->bool) /\
                (!x. x IN ({} :A->bool) ==> ~strictly l a x))) /\
      (!x s.
           (~(s = ({} :A->bool))
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) /\
           ~(x IN s) /\
           FINITE s
           ==> ~(x INSERT s = ({} :A->bool))
           ==> x INSERT s SUBSET fld l
           ==> (?a.
                    a IN x INSERT s /\
                    (!x'. x' IN x INSERT s ==> ~strictly l a x'))) [41]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; NOT_INSERT_EMPTY]),24,40;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),24,41;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),23;
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a)))) /\
  (!(l :A->A->bool).
   qoset l
   ==> (!s.
            FINITE s
            ==> ~(s = {})
            ==> s SUBSET fld l
            ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x)))) [42]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,22;
  (!(l :A->A->bool).
   !s.
       qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l x a))) /\
  (!(l :A->A->bool).
   !s.
       qoset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~strictly l a x))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),42;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l s:A->bool.\n        qoset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(strictly l x a)) /\\\n   (!l s:A->bool.\n        qoset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(strictly l a x))") (ACCEPT_TAC o CONJUNCT2)),43;
|miz}));;

let POSET_MIN,POSET_MAX = ((Miz3_inline.theorem "@binding:Library/wo.ml:589:4:POSET_MIN:0" {miz|(!(l :A->A->bool).
 !s.
     poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a))) [1]
proof
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a))) /\
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x))) [2]
    by SIMP_TAC [PROPERLY_EQ_STRICTLY; QOSET_MIN; QOSET_MAX; POSET_IMP_QOSET];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l s:A->bool.\n        poset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(properly l x a)) /\\\n   (!l s:A->bool.\n        poset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(properly l a x))") (ACCEPT_TAC o CONJUNCT1)),2;
|miz}),(Miz3_inline.theorem "@binding:Library/wo.ml:589:14:POSET_MAX:0" {miz|(!(l :A->A->bool).
 !s.
     poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x))) [1]
proof
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a))) /\
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x))) [2]
    by SIMP_TAC [PROPERLY_EQ_STRICTLY; QOSET_MIN; QOSET_MAX; POSET_IMP_QOSET];
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!l s:A->bool.\n        poset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(properly l x a)) /\\\n   (!l s:A->bool.\n        poset l /\\ FINITE s /\\ ~(s = {}) /\\ s SUBSET fld l\n        ==> ?a. a IN s /\\ !x. x IN s ==> ~(properly l a x))") (ACCEPT_TAC o CONJUNCT2)),2;
|miz}));;

let TOSET_MIN,TOSET_MAX = ((Miz3_inline.theorem "@binding:Library/wo.ml:598:4:TOSET_MIN:0" {miz|(!(l :A->A->bool).
 !s.
     toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) [1]
proof
  !s (l :A->A->bool).
      (poset (l :A->A->bool) /\
       FINITE s /\
       ~(s = {}) /\
       s SUBSET fld (l :A->A->bool)
       ==> (?a.
                a IN s /\
                (!x. x IN s ==> ~properly (l :A->A->bool) x a)))
      ==> toset (l :A->A->bool) /\
          FINITE s /\
          ~(s = {}) /\
          s SUBSET fld (l :A->A->bool)
      ==> (?a. a IN s /\ (!x. x IN s ==> (l :A->A->bool) a x)) [2]
  proof
    let s be A->bool;
    let l be A->A->bool;
    s SUBSET fld l
    ==> ~(s = {})
    ==> FINITE s
    ==> toset l
    ==> (poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a)))
    ==> (?a. a IN s /\ (!x. x IN s ==> l a x)) [3]
    proof
      assume s SUBSET fld l [4];
      assume ~(s = {}) [5];
      assume FINITE s [6];
      assume toset l [7];
      s SUBSET fld l
      ==> ~(s = {})
      ==> FINITE s
      ==> (!x. x IN fld l ==> l x x) /\
          (!x y z. l x y /\ l y z ==> l x z) /\
          (!x y. l x y /\ l y x ==> x = y) /\
          (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
      ==> (!a.
               a IN s /\ (!x. x IN s ==> ~(l x a /\ ~(x = a)))
               ==> a IN s /\ (!x. x IN s ==> l a x)) [8]
      proof
        assume s SUBSET fld l [9];
        assume ~(s = {}) [10];
        assume FINITE s [11];
        assume (!x. x IN fld l ==> l x x) /\
               (!x y z. l x y /\ l y z ==> l x z) /\
               (!x y. l x y /\ l y x ==> x = y) /\
               (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [12];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),12,11,10,9;
      !a.
          a IN s /\ (!x. x IN s ==> ~(l x a /\ ~(x = a)))
          ==> a IN s /\ (!x. x IN s ==> l a x) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [toset])),7,6,5,4,8;
      !a.
          a IN s /\ (!x. x IN s ==> ~properly l x a)
          ==> a IN s /\ (!x. x IN s ==> l a x) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [properly]),7,6,5,4,13;
      (?a. a IN s /\ (!x. x IN s ==> ~properly l x a))
      ==> (?a. a IN s /\ (!x. x IN s ==> l a x)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,5,4,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [TOSET_IMP_POSET]),7,6,5,4,15;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),3;
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a)))
  ==> (!(l :A->A->bool).
       !s.
           toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
           ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),2;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC POSET_MIN),16;
  !s (l :A->A->bool).
      (poset (l :A->A->bool) /\
       FINITE s /\
       ~(s = {}) /\
       s SUBSET fld (l :A->A->bool)
       ==> (?a.
                a IN s /\
                (!x. x IN s ==> ~properly (l :A->A->bool) a x)))
      ==> toset (l :A->A->bool) /\
          FINITE s /\
          ~(s = {}) /\
          s SUBSET fld (l :A->A->bool)
      ==> (?a. a IN s /\ (!x. x IN s ==> (l :A->A->bool) x a)) [18]
  proof
    let s be A->bool;
    let l be A->A->bool;
    s SUBSET fld l
    ==> ~(s = {})
    ==> FINITE s
    ==> toset l
    ==> (poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x)))
    ==> (?a. a IN s /\ (!x. x IN s ==> l x a)) [19]
    proof
      assume s SUBSET fld l [20];
      assume ~(s = {}) [21];
      assume FINITE s [22];
      assume toset l [23];
      s SUBSET fld l
      ==> ~(s = {})
      ==> FINITE s
      ==> (!x. x IN fld l ==> l x x) /\
          (!x y z. l x y /\ l y z ==> l x z) /\
          (!x y. l x y /\ l y x ==> x = y) /\
          (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
      ==> (!a.
               a IN s /\ (!x. x IN s ==> ~(l a x /\ ~(a = x)))
               ==> a IN s /\ (!x. x IN s ==> l x a)) [24]
      proof
        assume s SUBSET fld l [25];
        assume ~(s = {}) [26];
        assume FINITE s [27];
        assume (!x. x IN fld l ==> l x x) /\
               (!x y z. l x y /\ l y z ==> l x z) /\
               (!x y. l x y /\ l y x ==> x = y) /\
               (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [28];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),28,27,26,25;
      !a.
          a IN s /\ (!x. x IN s ==> ~(l a x /\ ~(a = x)))
          ==> a IN s /\ (!x. x IN s ==> l x a) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [toset])),23,22,21,20,24;
      !a.
          a IN s /\ (!x. x IN s ==> ~properly l a x)
          ==> a IN s /\ (!x. x IN s ==> l x a) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [properly]),23,22,21,20,29;
      (?a. a IN s /\ (!x. x IN s ==> ~properly l a x))
      ==> (?a. a IN s /\ (!x. x IN s ==> l x a)) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),23,22,21,20,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [TOSET_IMP_POSET]),23,22,21,20,31;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),19;
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x)))
  ==> (!(l :A->A->bool).
       !s.
           toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
           ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),18;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC POSET_MAX),32;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) /\
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [34]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),17,33;
qed by ACCEPT_TAC,17;
|miz}),(Miz3_inline.theorem "@binding:Library/wo.ml:598:14:TOSET_MAX:0" {miz|(!(l :A->A->bool).
 !s.
     toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
     ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [1]
proof
  !s (l :A->A->bool).
      (poset (l :A->A->bool) /\
       FINITE s /\
       ~(s = {}) /\
       s SUBSET fld (l :A->A->bool)
       ==> (?a.
                a IN s /\
                (!x. x IN s ==> ~properly (l :A->A->bool) x a)))
      ==> toset (l :A->A->bool) /\
          FINITE s /\
          ~(s = {}) /\
          s SUBSET fld (l :A->A->bool)
      ==> (?a. a IN s /\ (!x. x IN s ==> (l :A->A->bool) a x)) [2]
  proof
    let s be A->bool;
    let l be A->A->bool;
    s SUBSET fld l
    ==> ~(s = {})
    ==> FINITE s
    ==> toset l
    ==> (poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a)))
    ==> (?a. a IN s /\ (!x. x IN s ==> l a x)) [3]
    proof
      assume s SUBSET fld l [4];
      assume ~(s = {}) [5];
      assume FINITE s [6];
      assume toset l [7];
      s SUBSET fld l
      ==> ~(s = {})
      ==> FINITE s
      ==> (!x. x IN fld l ==> l x x) /\
          (!x y z. l x y /\ l y z ==> l x z) /\
          (!x y. l x y /\ l y x ==> x = y) /\
          (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
      ==> (!a.
               a IN s /\ (!x. x IN s ==> ~(l x a /\ ~(x = a)))
               ==> a IN s /\ (!x. x IN s ==> l a x)) [8]
      proof
        assume s SUBSET fld l [9];
        assume ~(s = {}) [10];
        assume FINITE s [11];
        assume (!x. x IN fld l ==> l x x) /\
               (!x y z. l x y /\ l y z ==> l x z) /\
               (!x y. l x y /\ l y x ==> x = y) /\
               (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [12];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),12,11,10,9;
      !a.
          a IN s /\ (!x. x IN s ==> ~(l x a /\ ~(x = a)))
          ==> a IN s /\ (!x. x IN s ==> l a x) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [toset])),7,6,5,4,8;
      !a.
          a IN s /\ (!x. x IN s ==> ~properly l x a)
          ==> a IN s /\ (!x. x IN s ==> l a x) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [properly]),7,6,5,4,13;
      (?a. a IN s /\ (!x. x IN s ==> ~properly l x a))
      ==> (?a. a IN s /\ (!x. x IN s ==> l a x)) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,6,5,4,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [TOSET_IMP_POSET]),7,6,5,4,15;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),3;
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l x a)))
  ==> (!(l :A->A->bool).
       !s.
           toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
           ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),2;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC POSET_MIN),16;
  !s (l :A->A->bool).
      (poset (l :A->A->bool) /\
       FINITE s /\
       ~(s = {}) /\
       s SUBSET fld (l :A->A->bool)
       ==> (?a.
                a IN s /\
                (!x. x IN s ==> ~properly (l :A->A->bool) a x)))
      ==> toset (l :A->A->bool) /\
          FINITE s /\
          ~(s = {}) /\
          s SUBSET fld (l :A->A->bool)
      ==> (?a. a IN s /\ (!x. x IN s ==> (l :A->A->bool) x a)) [18]
  proof
    let s be A->bool;
    let l be A->A->bool;
    s SUBSET fld l
    ==> ~(s = {})
    ==> FINITE s
    ==> toset l
    ==> (poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
    ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x)))
    ==> (?a. a IN s /\ (!x. x IN s ==> l x a)) [19]
    proof
      assume s SUBSET fld l [20];
      assume ~(s = {}) [21];
      assume FINITE s [22];
      assume toset l [23];
      s SUBSET fld l
      ==> ~(s = {})
      ==> FINITE s
      ==> (!x. x IN fld l ==> l x x) /\
          (!x y z. l x y /\ l y z ==> l x z) /\
          (!x y. l x y /\ l y x ==> x = y) /\
          (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
      ==> (!a.
               a IN s /\ (!x. x IN s ==> ~(l a x /\ ~(a = x)))
               ==> a IN s /\ (!x. x IN s ==> l x a)) [24]
      proof
        assume s SUBSET fld l [25];
        assume ~(s = {}) [26];
        assume FINITE s [27];
        assume (!x. x IN fld l ==> l x x) /\
               (!x y z. l x y /\ l y z ==> l x z) /\
               (!x y. l x y /\ l y x ==> x = y) /\
               (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) [28];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),28,27,26,25;
      !a.
          a IN s /\ (!x. x IN s ==> ~(l a x /\ ~(a = x)))
          ==> a IN s /\ (!x. x IN s ==> l x a) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [toset])),23,22,21,20,24;
      !a.
          a IN s /\ (!x. x IN s ==> ~properly l a x)
          ==> a IN s /\ (!x. x IN s ==> l x a) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [properly]),23,22,21,20,29;
      (?a. a IN s /\ (!x. x IN s ==> ~properly l a x))
      ==> (?a. a IN s /\ (!x. x IN s ==> l x a)) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),23,22,21,20,30;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [TOSET_IMP_POSET]),23,22,21,20,31;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th))),19;
  (!(l :A->A->bool).
   !s.
       poset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> ~properly l a x)))
  ==> (!(l :A->A->bool).
       !s.
           toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
           ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),18;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC POSET_MAX),32;
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l a x))) /\
  (!(l :A->A->bool).
   !s.
       toset l /\ FINITE s /\ ~(s = {}) /\ s SUBSET fld l
       ==> (?a. a IN s /\ (!x. x IN s ==> l x a))) [34]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),17,33;
qed by ACCEPT_TAC,33;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The trivial relation is every kind of ordered set.                        *)
(* ------------------------------------------------------------------------- *)

let FLD_TRIVIAL = Miz3_inline.prove
 (`fld(\x y:A. F) = {}`,
  ("@binding:Library/wo.ml:616:4:FLD_TRIVIAL:0", {miz|(fld :(A->A->bool)->A->bool) (\x y. false) = {} by REWRITE_TAC [FLD_EQ_EMPTY];
|miz}));;

let WOSET_TRIVIAL = Miz3_inline.prove
 (`woset(\x y:A. F)`,
  ("@binding:Library/wo.ml:620:4:WOSET_TRIVIAL:0", {miz|(woset :(A->A->bool)->bool) (\x y. false) by (REWRITE_TAC [woset; FLD_TRIVIAL; NOT_IN_EMPTY] THEN SET_TAC []);
|miz}));;

let WQOSET_TRIVIAL = Miz3_inline.prove
 (`wqoset(\x y:A. F)`,
  ("@binding:Library/wo.ml:624:4:WQOSET_TRIVIAL:0", {miz|(wqoset :(A->A->bool)->bool) (\x y. false) by SIMP_TAC [WOSET_IMP_WQOSET; WOSET_TRIVIAL];
|miz}));;

let TOSET_TRIVIAL = Miz3_inline.prove
 (`toset(\x y:A. F)`,
  ("@binding:Library/wo.ml:628:4:TOSET_TRIVIAL:0", {miz|(toset :(A->A->bool)->bool) (\x y. false) by SIMP_TAC [WOSET_IMP_TOSET; WOSET_TRIVIAL];
|miz}));;

let POSET_TRIVIAL = Miz3_inline.prove
 (`poset(\x y:A. F)`,
  ("@binding:Library/wo.ml:632:4:POSET_TRIVIAL:0", {miz|(poset :(A->A->bool)->bool) (\x y. false) by SIMP_TAC [WOSET_IMP_POSET; WOSET_TRIVIAL];
|miz}));;

let QOSET_TRIVIAL = Miz3_inline.prove
 (`qoset(\x y:A. F)`,
  ("@binding:Library/wo.ml:636:4:QOSET_TRIVIAL:0", {miz|(qoset :(A->A->bool)->bool) (\x y. false) by SIMP_TAC [WOSET_IMP_QOSET; WOSET_TRIVIAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The natural numbers with the usual <= are every kind of ordered set.      *)
(* ------------------------------------------------------------------------- *)

let FLD_num = Miz3_inline.prove
 (`fld(<=) = (:num)`,
  ("@binding:Library/wo.ml:644:4:FLD_num:0", {miz|fld (<=) = (:num) by (REWRITE_TAC [fld; IN_ELIM_THM; LE_CASES] THEN SET_TAC []);
|miz}));;

let WOSET_num = Miz3_inline.prove
 (`woset((<=):num->num->bool)`,
  ("@binding:Library/wo.ml:648:4:WOSET_num:0", {miz|woset (<=) by REWRITE_TAC [WOSET_WF; fld; IN_ELIM_THM; LE_CASES; properly; GSYM LT_LE; ETA_AX; WF_num];
|miz}));;

let WQOSET_num = Miz3_inline.prove
 (`wqoset((<=):num->num->bool)`,
  ("@binding:Library/wo.ml:653:4:WQOSET_num:0", {miz|wqoset (<=) by SIMP_TAC [WOSET_IMP_WQOSET; WOSET_num];
|miz}));;

let TOSET_num = Miz3_inline.prove
 (`toset((<=):num->num->bool)`,
  ("@binding:Library/wo.ml:657:4:TOSET_num:0", {miz|toset (<=) by SIMP_TAC [WOSET_IMP_TOSET; WOSET_num];
|miz}));;

let POSET_num = Miz3_inline.prove
 (`poset((<=):num->num->bool)`,
  ("@binding:Library/wo.ml:661:4:POSET_num:0", {miz|poset (<=) by SIMP_TAC [WOSET_IMP_POSET; WOSET_num];
|miz}));;

let QOSET_num = Miz3_inline.prove
 (`qoset((<=):num->num->bool)`,
  ("@binding:Library/wo.ml:665:4:QOSET_num:0", {miz|qoset (<=) by SIMP_TAC [WOSET_IMP_QOSET; WOSET_num];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pointwise orders (no domain restriction, a quasi-order in general).       *)
(* Hence Dickson's lemma in the general WQO setting and common special case. *)
(* ------------------------------------------------------------------------- *)

let QOSET_POINTWISE = Miz3_inline.prove
 (`!l s. qoset(\x y:K->A. !i. i IN s ==> l (x i) (y i)) <=>
         s = {} \/ qoset l`,
  ("@binding:Library/wo.ml:674:4:QOSET_POINTWISE:0", {miz|(!(l :A->A->bool).
 !s.
     qoset (\x y. (!(i :K). i IN s ==> l (x i) (y i))) =
     (s = {} \/ qoset l)) [1]
proof
  !s (l :A->A->bool).
      qoset (\x y. (!(i :K). i IN s ==> (l :A->A->bool) (x i) (y i))) =
      (s = {} \/ qoset (l :A->A->bool)) [2]
  proof
    let s be K->bool;
    let l be A->A->bool;
    s = {} ==> qoset (\x y. !i. i IN s ==> l (x i) (y i)) = (s = {} \/ qoset l) [3]
    proof
      assume s = {} [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [NOT_IN_EMPTY; qoset]),4;
    ~(s = {})
    ==> qoset (\x y. !i. i IN s ==> l (x i) (y i)) = (s = {} \/ qoset l) [5]
    proof
      assume ~(s = {}) [6];
      !x.
          ((?y.
                (!i. i IN s ==> l ((\i. x) i) (y i)) \/
                (!i. i IN s ==> l (y i) ((\i. x) i)))
           ==> (!i. i IN s ==> l ((\i. x) i) ((\i. x) i)))
          ==> (?y. l x y \/ l y x)
          ==> l x x [7]
      proof
        let x be A;
        !y.
            l x y \/ l y x
            ==> (?y.
                     (!i. i IN s ==> l x (y i)) \/
                     (!i. i IN s ==> l (y i) x)) [8]
        proof
          let y be A;
          assume l x y \/ l y x [9];
          (!i. i IN s ==> l x ((\i. y) i)) \/
          (!i. i IN s ==> l ((\i. y) i) x) [10]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM SET_TAC [])),6,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(\\i. y):K->A")),6,9,10;
        (?y. l x y \/ l y x)
        ==> (?y.
                 (!i. i IN s ==> l x (y i)) \/
                 (!i. i IN s ==> l (y i) x)) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "y:A"))),6,8;
        (!i. i IN s ==> l x x) ==> l x x [12]
          by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),6;
        ((?y. l x y \/ l y x)
         ==> (?y.
                  (!i. i IN s ==> l x (y i)) \/
                  (!i. i IN s ==> l (y i) x))) /\
        ((!i. i IN s ==> l x x) ==> l x x) [13]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,11,12;
        ((?y. l x y \/ l y x)
         ==> (?y.
                  (!i. i IN s ==> l ((\i. x) i) (y i)) \/
                  (!i. i IN s ==> l (y i) ((\i. x) i)))) /\
        ((!i. i IN s ==> l ((\i. x) i) ((\i. x) i)) ==> l x x) [14]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),6,13;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_IMP)),6,14;
      (!x.
           (?y.
                (!i. i IN s ==> l (x i) (y i)) \/
                (!i. i IN s ==> l (y i) (x i)))
           ==> (!i. i IN s ==> l (x i) (x i)))
      ==> (!x. (?y. l x y \/ l y x) ==> l x x) [15] by MIZ3_HOL_BRANCHES [""] 1 (REPEAT
  (then_
     (MATCH_MP_TAC
        (MESON []
           (parse_term "(!a. P (\\i. a) ==> Q a) ==> (!a. P a) ==> !b. Q b")))
     GEN_TAC)),6,7;
      !y x z.
          ((!i. i IN s ==> l ((\i. x) i) ((\i. y) i)) /\
           (!i. i IN s ==> l ((\i. y) i) ((\i. z) i))
           ==> (!i. i IN s ==> l ((\i. x) i) ((\i. z) i)))
          ==> l x y /\ l y z
          ==> l x z [16]
      proof
        let y x z be A;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (ASM SET_TAC [])),6;
      (!x y z.
           (!i. i IN s ==> l (x i) (y i)) /\
           (!i. i IN s ==> l (y i) (z i))
           ==> (!i. i IN s ==> l (x i) (z i)))
      ==> (!x y z. l x y /\ l y z ==> l x z) [17] by MIZ3_HOL_BRANCHES [""] 1 (REPEAT
  (then_
     (MATCH_MP_TAC
        (MESON []
           (parse_term "(!a. P (\\i. a) ==> Q a) ==> (!a. P a) ==> !b. Q b")))
     GEN_TAC)),6,16;
      ((!x.
            (?y.
                 (!i. i IN s ==> l (x i) (y i)) \/
                 (!i. i IN s ==> l (y i) (x i)))
            ==> (!i. i IN s ==> l (x i) (x i)))
       ==> (!x. (?y. l x y \/ l y x) ==> l x x)) /\
      ((!x y z.
            (!i. i IN s ==> l (x i) (y i)) /\
            (!i. i IN s ==> l (y i) (z i))
            ==> (!i. i IN s ==> l (x i) (z i)))
       ==> (!x y z. l x y /\ l y z ==> l x z)) [18]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),6,15,17;
      (!x.
           (?y.
                (!i. i IN s ==> l (x i) (y i)) \/
                (!i. i IN s ==> l (y i) (x i)))
           ==> (!i. i IN s ==> l (x i) (x i))) /\
      (!x y z.
           (!i. i IN s ==> l (x i) (y i)) /\
           (!i. i IN s ==> l (y i) (z i))
           ==> (!i. i IN s ==> l (x i) (z i)))
      ==> (!x. (?y. l x y \/ l y x) ==> l x x) /\
          (!x y z. l x y /\ l y z ==> l x z) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_AND),6,18;
      (!x. (?y. l x y \/ l y x) ==> l x x) /\
      (!x y z. l x y /\ l y z ==> l x z)
      ==> (!x.
               (?y.
                    (!i. i IN s ==> l (x i) (y i)) \/
                    (!i. i IN s ==> l (y i) (x i)))
               ==> (!i. i IN s ==> l (x i) (x i))) /\
          (!x y z.
               (!i. i IN s ==> l (x i) (y i)) /\
               (!i. i IN s ==> l (y i) (z i))
               ==> (!i. i IN s ==> l (x i) (z i))) [20]
        by MIZ3_HOL_CONTEXT [""] (SET_TAC []),6;
      ((!x.
            (?y.
                 (!i. i IN s ==> l (x i) (y i)) \/
                 (!i. i IN s ==> l (y i) (x i)))
            ==> (!i. i IN s ==> l (x i) (x i))) /\
       (!x y z.
            (!i. i IN s ==> l (x i) (y i)) /\
            (!i. i IN s ==> l (y i) (z i))
            ==> (!i. i IN s ==> l (x i) (z i)))) =
      ((!x. (?y. l x y \/ l y x) ==> l x x) /\
       (!x y z. l x y /\ l y z ==> l x z)) [21]
        by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),6,19,20;
      qoset (\x y. !i. i IN s ==> l (x i) (y i)) = qoset l [22]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [qoset; fld; IN_ELIM_THM]),6,21;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),6,22;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "s:K->bool = {}")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FLD_POINTWISE = Miz3_inline.prove
 (`!l s. qoset l
         ==> fld(\x y:K->A. !i. i IN s ==> l (x i) (y i)) =
             {x | !i. i IN s ==> x i IN fld l}`,
  ("@binding:Library/wo.ml:689:4:FLD_POINTWISE:0", {miz|!(l:A->A->bool) (s:K->bool). (qoset l
==> fld (\x y. forall i. i IN s ==> l (x i) (y i)) =
    {x | forall i. i IN s ==> x i IN fld l})
proof
  (!(l :A->A->bool).
   forall s.
       qoset l
       ==> fld (\x y. (!(i :K). i IN s ==> l (x i) (y i))) =
           {x | (!(i :K). i IN s ==> l (x i) (x i))}) [sufficient]
  proof
    let l be A->A->bool;
    let s be K->bool;
    assume qoset l [hyp];
    qoset l ==> qoset (\x y. forall i. i IN s ==> l (x i) (y i)) [sufficient5] by ASM_SIMP_TAC [QOSET_POINTWISE];
    qoset (\x y. forall i. i IN s ==> l (x i) (y i)) [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
    (qoset (\x y. forall i. i IN s ==> l (x i) (y i))
     ==> fld (\x y. forall i. i IN s ==> l (x i) (y i)) =
         {x | forall i. i IN s ==> l (x i) (x i)})
    ==> fld (\x y. forall i. i IN s ==> l (x i) (y i)) =
        {x | forall i. i IN s ==> l (x i) (x i)} [sufficient3] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient4;
    (qoset (\x y. forall i. i IN s ==> l (x i) (y i))
     ==> fld (\x y. forall i. i IN s ==> l (x i) (y i)) =
         {x | (\x y. forall i. i IN s ==> l (x i) (y i)) x x})
    ==> fld (\x y. forall i. i IN s ==> l (x i) (y i)) =
        {x | forall i. i IN s ==> l (x i) (x i)} [sufficient2] by REWRITE_TAC [], sufficient3;
  qed by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) QOSET_FLD)) lhand) snd), hyp, sufficient2;
qed by SIMP_TAC [QOSET_FLD; IN_ELIM_THM], sufficient;
|miz}));;

let WQOSET_POINTWISE = Miz3_inline.prove
 (`!l s. wqoset l /\ FINITE s
         ==> wqoset(\x y:K->A. !i. i IN s ==> l (x i) (y i))`,
  ("@binding:Library/wo.ml:698:4:WQOSET_POINTWISE:0", {miz|(!(l :A->A->bool).
 (!(s :K->bool).
  wqoset l /\ FINITE s ==> wqoset (\x y. !i. i IN s ==> l (x i) (y i)))) [1]
proof
  (!(l :A->A->bool).
   qoset l
   ==> (!x.
            (!n. x n IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!i j. i <= j ==> l (x (r i)) (x (r j)))))
   ==> (!(s :K->bool).
        FINITE s
        ==> qoset (\x y. !i. i IN s ==> l (x i) (y i)) /\
            (!x.
                 (!n. x n IN fld (\x y. !i. i IN s ==> l (x i) (y i)))
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!i j.
                               i <= j
                               ==> (!i'.
                                        i' IN s
                                        ==> l (x (r i) i') (x (r j) i'))))))) [2]
  proof
    let l be A->A->bool;
    qoset l
    ==> (!x.
    (!n. x n IN fld l)
    ==> (?r.
            (!m n. m < n ==> r m < r n) /\
            (!i j. i <= j ==> l (x (r i)) (x (r j)))))
    ==> (!(s :K->bool).
    FINITE s
    ==> qoset (\x y. !i. i IN s ==> l (x i) (y i)) /\
    (!x.
        (!n. x n IN fld (\x y. !i. i IN s ==> l (x i) (y i)))
        ==> (?r.
                 (!m n. m < n ==> r m < r n) /\
                 (!i j.
                      i <= j
                      ==> (!i'.
                               i' IN s ==> l (x (r i) i') (x (r j) i')))))) [3]
    proof
      assume qoset l [4];
      (!x.
           (!n. x n IN fld l)
           ==> (?r.
                    (!m n. m < n ==> r m < r n) /\
                    (!i j. i <= j ==> l (x (r i)) (x (r j)))))
      ==> (!(s :K->bool).
           FINITE s
           ==> qoset (\x y. !i. i IN s ==> l (x i) (y i)) /\
               (!x.
                    (!n.
                         x n IN
                         fld (\x y. !i. i IN s ==> l (x i) (y i)))
                    ==> (?r.
                             (!m n. m < n ==> r m < r n) /\
                             (!i j.
                                  i <= j
                                  ==> (!i'.
                                           i' IN s
                                           ==> l (x (r i) i')
                                               (x (r j) i')))))) [5]
      proof
        assume !x.
                   (!n. x n IN fld l)
                   ==> (?r.
                            (!m n. m < n ==> r m < r n) /\
                            (!i j. i <= j ==> l (x (r i)) (x (r j)))) [6];
        !m n. m < n ==> (\n. n) m < (\n. n) n [7]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [])),4,6;
        ?r. !m n. m < n ==> r m < r n [8]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. n")),4,6,7;
        !x.
            (!n (i :K). (i :K) IN {} ==> x n (i :K) IN fld l)
            ==> (?r.
                     (!m n. m < n ==> r m < r n) /\
                     (!i j.
                          i <= j
                          ==> (!i'.
                                   i' IN {}
                                   ==> l (x (r i) i') (x (r j) i')))) [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IN_EMPTY]),4,6,8;
        !a s.
            (!x.
                 (!n (i :K). (i :K) IN s ==> x n (i :K) IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!i j.
                               i <= j
                               ==> (!i'.
                                        i' IN s
                                        ==> l (x (r i) i') (x (r j) i'))))) /\
            ~(a IN s) /\
            FINITE s
            ==> (!x.
                     (!n (i :K).
                          (i :K) IN a INSERT s ==> x n (i :K) IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!i j.
                                   i <= j
                                   ==> (!i'.
                                            i' IN a INSERT s
                                            ==> l (x (r i) i')
                                                (x (r j) i'))))) [10]
        proof
          let a be K;
          let s be K->bool;
          FINITE s
          ==> ~(a IN s)
          ==> (!x.
                   (!n i. i IN s ==> x n i IN fld l)
                   ==> (?r.
                            (!m n. m < n ==> r m < r n) /\
                            (!i j.
                                 i <= j
                                 ==> (!i'.
                                          i' IN s
                                          ==> l (x (r i) i')
                                              (x (r j) i')))))
          ==> (!x.
                   (!n. x n a IN fld l) /\
                   (!n i. i IN s ==> x n i IN fld l)
                   ==> (?r.
                            (!m n. m < n ==> r m < r n) /\
                            (!i j.
                                 i <= j
                                 ==> l (x (r i) a) (x (r j) a) /\
                                     (!i'.
                                          i' IN s
                                          ==> l (x (r i) i')
                                              (x (r j) i'))))) [11]
          proof
            assume FINITE s [12];
            assume ~(a IN s) [13];
            !x.
                (!n i. i IN s ==> x n i IN fld l)
                ==> (!n. x n a IN fld l)
                ==> ((!n i. i IN s ==> x n i IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!i j.
                                   i <= j
                                   ==> (!i'.
                                            i' IN s
                                            ==> l (x (r i) i')
                                                (x (r j) i')))))
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!i j.
                              i <= j
                              ==> l (x (r i) a) (x (r j) a) /\
                                  (!i'.
                                       i' IN s
                                       ==> l (x (r i) i') (x (r j) i')))) [14]
            proof
              let x be num->K->A;
              assume !n i. i IN s ==> x n i IN fld l [15];
              assume !n. x n a IN fld l [16];
              !l'.
                  (!m n. m < n ==> l' m < l' n) /\
                  (!i j.
                       i <= j
                       ==> (!i'.
                                i' IN s
                                ==> l (x (l' i) i') (x (l' j) i')))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> l (x (r i) a) (x (r j) a) /\
                                    (!i'.
                                         i' IN s
                                         ==> l (x (r i) i')
                                             (x (r j) i')))) [17]
              proof
                let l be num->num;
                (!i j.
                     i <= j
                     ==> (!i'.
                              i' IN s
                              ==> (l :A->A->bool)
                                  (x ((l :num->num) i) i')
                                  (x ((l :num->num) j) i')))
                ==> (!m n. m < n ==> (l :num->num) m < (l :num->num) n)
                ==> (?r.
                         (!m n. m < n ==> r m < r n) /\
                         (!i j.
                              i <= j
                              ==> (l :A->A->bool) (x (r i) a)
                                  (x (r j) a) /\
                                  (!i'.
                                       i' IN s
                                       ==> (l :A->A->bool) (x (r i) i')
                                           (x (r j) i')))) [18]
                proof
                  assume !i j.
                             i <= j
                             ==> (!i'.
                                      i' IN s
                                      ==> (l :A->A->bool)
                                          (x ((l :num->num) i) i')
                                          (x ((l :num->num) j) i')) [19];
                  assume !m n.
                             m < n
                             ==> (l :num->num) m < (l :num->num) n [20];
                  !r.
                      (!i j.
                           i <= j
                           ==> (l :A->A->bool)
                               (x ((l :num->num) (r i)) a)
                               (x ((l :num->num) (r j)) a))
                      ==> (!m n. m < n ==> r m < r n)
                      ==> (?r.
                               (!m n. m < n ==> r m < r n) /\
                               (!i j.
                                    i <= j
                                    ==> (l :A->A->bool) (x (r i) a)
                                        (x (r j) a) /\
                                        (!i'.
                                             i' IN s
                                             ==> (l :A->A->bool)
                                                 (x (r i) i')
                                                 (x (r j) i')))) [21]
                  proof
                    let r be num->num;
                    assume !i j.
                               i <= j
                               ==> (l :A->A->bool)
                                   (x ((l :num->num) (r i)) a)
                                   (x ((l :num->num) (r j)) a) [22];
                    assume !m n. m < n ==> r m < r n [23];
                    !i j.
                        i <= j
                        ==> (!i'.
                                 i' IN s
                                 ==> (l :A->A->bool)
                                     (x ((l :num->num) (r i)) i')
                                     (x ((l :num->num) (r j)) i')) [24]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_LT]),4,13,12,16,15,20,19,23,22;
                    (!m n.
                         m < n
                         ==> ((l :num->num) o r) m <
                             ((l :num->num) o r) n) /\
                    (!i j.
                         i <= j
                         ==> (l :A->A->bool)
                             (x (((l :num->num) o r) i) a)
                             (x (((l :num->num) o r) j) a) /\
                             (!i'.
                                  i' IN s
                                  ==> (l :A->A->bool)
                                      (x (((l :num->num) o r) i) i')
                                      (x (((l :num->num) o r) j) i'))) [25]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [o_THM]),4,13,12,16,15,20,19,23,22,24;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(l:num->num) o (r:num->num)")),4,13,12,16,15,20,19,23,22,25;
                  (?r.
                       (!m n. m < n ==> r m < r n) /\
                       (!i j.
                            i <= j
                            ==> (l :A->A->bool)
                                (x ((l :num->num) (r i)) a)
                                (x ((l :num->num) (r j)) a)))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> (l :A->A->bool) (x (r i) a)
                                    (x (r j) a) /\
                                    (!i'.
                                         i' IN s
                                         ==> (l :A->A->bool)
                                             (x (r i) i')
                                             (x (r j) i')))) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num->num") STRIP_ASSUME_TAC)),4,13,12,16,15,20,19,21;
                  ((!n.
                        (\i. x ((l :num->num) i) a) n IN
                        fld (l :A->A->bool))
                   ==> (?r.
                            (!m n. m < n ==> r m < r n) /\
                            (!i j.
                                 i <= j
                                 ==> (l :A->A->bool)
                                     ((\i. x ((l :num->num) i) a)
                                     (r i))
                                     ((\i. x ((l :num->num) i) a)
                                     (r j)))))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> (l :A->A->bool) (x (r i) a)
                                    (x (r j) a) /\
                                    (!i'.
                                         i' IN s
                                         ==> (l :A->A->bool)
                                             (x (r i) i')
                                             (x (r j) i')))) [27]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,13,12,16,15,20,19,26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "\\i:num. (x:num->K->A) (l i) a")))),4,6,13,12,16,15,20,19,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,6,13,12,16,15,18;
              !r.
                  (!m n. m < n ==> r m < r n) /\
                  (!i j.
                       i <= j
                       ==> (!i'.
                                i' IN s ==> l (x (r i) i') (x (r j) i')))
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> l (x (r i) a) (x (r j) a) /\
                                    (!i'.
                                         i' IN s
                                         ==> l (x (r i) i')
                                             (x (r j) i')))) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:num->num")),4,6,13,12,16,15,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,6,13,12,16,15,28;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (then_ (X_GEN_TAC (parse_term "x:num->K->A")) STRIP_TAC)
       (MP_TAC (SPEC (parse_term "x:num->K->A") th)))),4,6,13,12,14;
          (!x.
               (!n i. i IN s ==> x n i IN fld l)
               ==> (?r.
                        (!m n. m < n ==> r m < r n) /\
                        (!i j.
                             i <= j
                             ==> (!i'.
                                      i' IN s
                                      ==> l (x (r i) i') (x (r j) i'))))) /\
          ~(a IN s) /\
          FINITE s
          ==> (!x.
                   (!n. x n a IN fld l) /\
                   (!n i. i IN s ==> x n i IN fld l)
                   ==> (?r.
                            (!m n. m < n ==> r m < r n) /\
                            (!i j.
                                 i <= j
                                 ==> l (x (r i) a) (x (r j) a) /\
                                     (!i'.
                                          i' IN s
                                          ==> l (x (r i) i')
                                              (x (r j) i'))))) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),4,6,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT; FORALL_AND_THM]),4,6,29;
        !x s.
            (!x.
                 (!n (i :K). (i :K) IN s ==> x n (i :K) IN fld l)
                 ==> (?r.
                          (!m n. m < n ==> r m < r n) /\
                          (!i j.
                               i <= j
                               ==> (!i'.
                                        i' IN s
                                        ==> l (x (r i) i') (x (r j) i'))))) /\
            ~(x IN s) /\
            FINITE s
            ==> (!x'.
                     (!n (i :K).
                          (i :K) IN x INSERT s ==> x' n (i :K) IN fld l)
                     ==> (?r.
                              (!m n. m < n ==> r m < r n) /\
                              (!i j.
                                   i <= j
                                   ==> (!i'.
                                            i' IN x INSERT s
                                            ==> l (x' (r i) i')
                                                (x' (r j) i'))))) [30]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:K"; parse_term "s:K->bool"]),4,6,10;
        (!x.
             (!n (i :K). (i :K) IN {} ==> x n (i :K) IN fld l)
             ==> (?r.
                      (!m n. m < n ==> r m < r n) /\
                      (!i j.
                           i <= j
                           ==> (!i'.
                                    i' IN {}
                                    ==> l (x (r i) i') (x (r j) i'))))) /\
        (!x s.
             (!x.
                  (!n (i :K). (i :K) IN s ==> x n (i :K) IN fld l)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> (!i'.
                                         i' IN s
                                         ==> l (x (r i) i')
                                             (x (r j) i'))))) /\
             ~(x IN s) /\
             FINITE s
             ==> (!x'.
                      (!n (i :K).
                           (i :K) IN x INSERT s
                           ==> x' n (i :K) IN fld l)
                      ==> (?r.
                               (!m n. m < n ==> r m < r n) /\
                               (!i j.
                                    i <= j
                                    ==> (!i'.
                                             i' IN x INSERT s
                                             ==> l (x' (r i) i')
                                                 (x' (r j) i')))))) [31]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,6,9,30;
        (!(s :K->bool).
         FINITE s
         ==> (!x.
                  (!n i. i IN s ==> x n i IN fld l)
                  ==> (?r.
                           (!m n. m < n ==> r m < r n) /\
                           (!i j.
                                i <= j
                                ==> (!i'.
                                         i' IN s
                                         ==> l (x (r i) i')
                                             (x (r j) i')))))) [32]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),4,6,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [QOSET_POINTWISE; FLD_POINTWISE; IN_UNIV; IN_ELIM_THM]),4,6,32;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; WQOSET_NOBAD_SUBSEQ]),2;
|miz}));;

let DICKSON = Miz3_inline.prove
 (`!n x:num->num->num. ?i j. i < j /\ (!k. k < n ==> x i k <= x j k)`,
  ("@binding:Library/wo.ml:719:4:DICKSON:0", {miz|forall n x. exists i j. i < j /\ (forall k. k < n ==> x i k <= x j k)
proof
  let n be num;
  (wqoset (<=) /\ FINITE {m | m < n}
   ==> (forall x.
            (forall n'.
                 x n' IN
                 {x | forall i. i IN {m | m < n} ==> x i IN fld (<=)})
            ==> (exists i j.
                     i < j /\
                     (forall i'. i' IN {m | m < n} ==> x i i' <= x j i'))))
  ==> (forall x.
           exists i j. i < j /\ (forall k. k < n ==> x i k <= x j k)) [sufficient3] by SIMP_TAC [WOSET_IMP_WQOSET; WOSET_num; FLD_num; IN_UNIV; IN_ELIM_THM; FINITE_NUMSEG_LT];
  (wqoset (<=) /\ FINITE {m | m < n}
   ==> qoset (\x y. forall i. i IN {m | m < n} ==> x i <= y i) /\
       (forall x.
            (forall n'.
                 x n' IN
                 fld (\x y. forall i. i IN {m | m < n} ==> x i <= y i))
            ==> (exists i j.
                     i < j /\
                     (\x y. forall i. i IN {m | m < n} ==> x i <= y i)
                     (x i)
                     (x j))))
  ==> (forall x.
           exists i j. i < j /\ (forall k. k < n ==> x i k <= x j k)) [sufficient2] by SIMP_TAC [FLD_POINTWISE; WQOSET_IMP_QOSET; QOSET_POINTWISE], sufficient3;
  (wqoset (<=) /\ FINITE {m | m < n}
   ==> wqoset (\x y. forall i. i IN {m | m < n} ==> x i <= y i))
  ==> (forall x.
           exists i j. i < j /\ (forall k. k < n ==> x i k <= x j k)) [sufficient] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [WQOSET_NOBAD], sufficient2;
qed by MP_TAC
  (ISPECL [`(<=):num->num->bool`; `{m:num | m < n}`]
     WQOSET_POINTWISE), sufficient;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* General (reflexive) notion of initial segment.                           *)
(* ------------------------------------------------------------------------ *)

parse_as_infix("inseg",(12,"right"));;

let inseg = new_definition
  `(l:A->A->bool) inseg m <=> !x y. l x y <=> m x y /\ fld(l) y`;;

let INSEG_ANTISYM = Miz3_inline.prove
 (`!l m:A->A->bool. l inseg m /\ m inseg l ==> l = m`,
  ("@binding:Library/wo.ml:738:4:INSEG_ANTISYM:0", {miz|!(l:A->A->bool) m. (l inseg m /\ m inseg l ==> l = m)
proof
  (!(l :A->A->bool).
   forall m. l inseg m /\ m inseg l ==> (forall x x'. l x x' <=> m x x')) [sufficient] by (REWRITE_TAC [inseg] THEN MESON_TAC []);
qed by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM], sufficient;
|miz}));;

let INSEG_REFL = Miz3_inline.prove
 (`!l:A->A->bool. l inseg l`,
  ("@binding:Library/wo.ml:743:4:INSEG_REFL:0", {miz|!(l:A->A->bool). (l inseg l) by (REWRITE_TAC [inseg; REWRITE_RULE [IN] IN_FLD] THEN MESON_TAC []);
|miz}));;

let INSEG_TRANS = Miz3_inline.prove
 (`!l m n:A->A->bool. l inseg m /\ m inseg n ==> l inseg n`,
  ("@binding:Library/wo.ml:747:4:INSEG_TRANS:0", {miz|!(l:A->A->bool) m n. (l inseg m /\ m inseg n ==> l inseg n) by (REWRITE_TAC [inseg; REWRITE_RULE [IN] IN_FLD] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Specific form of initial segment: `all elements in fld(l) less than a`.  *)
(* ------------------------------------------------------------------------ *)

let linseg = new_definition
  `linseg (l:A->A->bool) a = \ x y. l x y /\ (properly l) y a`;;

(* ------------------------------------------------------------------------ *)
(* `Ordinals`, i.e. canonical wosets using choice operator.                 *)
(* ------------------------------------------------------------------------ *)

let ordinal = new_definition
  `ordinal(l:A->A->bool) <=>
    woset(l) /\ (!x. fld(l) x ==> (x = (@) (\y. ~(properly l) y x)))`;;

(* ------------------------------------------------------------------------ *)
(* Now useful things about the orderings                                    *)
(* ------------------------------------------------------------------------ *)

let [POSET_REFL; POSET_TRANS; POSET_ANTISYM] =
  [(Miz3_inline.theorem "@binding:Library/wo.ml:770:5:POSET_REFL:0" {miz|(!(l :A->A->bool). poset l ==> (!x. fld l x ==> l x x)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [poset; IN]\n           (ASSUME (parse_term \"poset (l:A->A->bool)\"))))) 0)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:770:17:POSET_TRANS:0" {miz|(!(l :A->A->bool). poset l ==> (!x y z. l x y /\ l y z ==> l x z)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [poset; IN]\n           (ASSUME (parse_term \"poset (l:A->A->bool)\"))))) 1)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:770:30:POSET_ANTISYM:0" {miz|(!(l :A->A->bool). poset l ==> (!x y. l x y /\ l y x ==> x = y)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [poset; IN]\n           (ASSUME (parse_term \"poset (l:A->A->bool)\"))))) 2)";
|miz})];;

let POSET_FLDEQ = Miz3_inline.prove
 (`!l:A->A->bool. poset l ==> (!x. fld(l) x <=> l x x)`,
  ("@binding:Library/wo.ml:774:4:POSET_FLDEQ:0", {miz|!(l:A->A->bool). (poset l ==> (forall x. fld l x <=> l x x)) by MESON_TAC [POSET_REFL; REWRITE_RULE [IN] IN_FLD];
|miz}));;

let [WOSET_REFL; WOSET_TRANS; WOSET_ANTISYM; WOSET_TOTAL; WOSET_WELL] =
  [(Miz3_inline.theorem "@binding:Library/wo.ml:778:5:WOSET_REFL:0" {miz|(!(l :A->A->bool). woset l ==> (!x. fld l x ==> l x x)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]\n           (ASSUME (parse_term \"woset (l:A->A->bool)\"))))) 0)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:778:17:WOSET_TRANS:0" {miz|(!(l :A->A->bool). woset l ==> (!x y z. l x y /\ l y z ==> l x z)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]\n           (ASSUME (parse_term \"woset (l:A->A->bool)\"))))) 1)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:778:30:WOSET_ANTISYM:0" {miz|(!(l :A->A->bool). woset l ==> (!x y. l x y /\ l y x ==> x = y)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]\n           (ASSUME (parse_term \"woset (l:A->A->bool)\"))))) 2)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:778:45:WOSET_TOTAL:0" {miz|(!(l :A->A->bool).
 woset l ==> (!x y. fld l x /\ fld l y ==> l x y \/ l y x)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]\n           (ASSUME (parse_term \"woset (l:A->A->bool)\"))))) 3)";
|miz});(Miz3_inline.theorem "@binding:Library/wo.ml:778:58:WOSET_WELL:0" {miz|(!(l :A->A->bool).
 woset l
 ==> (!s.
          (!x. s x ==> fld l x) /\ (?x. s x)
          ==> (?x. s x /\ (!y. s y ==> l x y)))) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (map ((o) (GEN (parse_term \"l:A->A->bool\")) DISCH_ALL)\n     (CONJUNCTS\n        (REWRITE_RULE [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]\n           (ASSUME (parse_term \"woset (l:A->A->bool)\"))))) 4)";
|miz})];;

let WOSET_FLDEQ = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==> (!x. fld(l) x <=> l x x)`,
  ("@binding:Library/wo.ml:783:4:WOSET_FLDEQ:0", {miz|!(l:A->A->bool). (woset l ==> (forall x. fld l x <=> l x x)) by MESON_TAC [WOSET_IMP_POSET; POSET_FLDEQ];
|miz}));;

let WOSET_TRANS_LESS = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==>
       !x y z. (properly l) x y /\ l y z ==> (properly l) x z`,
  ("@binding:Library/wo.ml:787:4:WOSET_TRANS_LESS:0", {miz|!(l:A->A->bool). (woset l ==> (forall x y z. properly l x y /\ l y z ==> properly l x z)) by (REWRITE_TAC [woset; properly] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Misc lemmas.                                                             *)
(* ------------------------------------------------------------------------ *)

let PAIRED_EXT = Miz3_inline.prove
 (`!(l:A->B->C) m. (!x y. l x y = m x y) <=> (l = m)`,
  ("@binding:Library/wo.ml:796:4:PAIRED_EXT:0", {miz|!(l:A->B->C) m. ((forall x y. l x y = m x y) <=> l = m) by REWRITE_TAC [FUN_EQ_THM];
|miz}));;

let WOSET_TRANS_LE = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==>
       !x y z. l x y /\ (properly l) y z ==> (properly l) x z`,
  ("@binding:Library/wo.ml:800:4:WOSET_TRANS_LE:0", {miz|!(l:A->A->bool). (woset l ==> (forall x y z. l x y /\ properly l y z ==> properly l x z)) by (REWRITE_TAC [properly] THEN MESON_TAC [WOSET_TRANS; WOSET_ANTISYM]);
|miz}));;

let WOSET_WELL_CONTRAPOS = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==>
                (!P. (!x. P x ==> fld(l) x) /\ (?x. P x) ==>
                     (?y. P y /\ (!z. (properly l) z y ==> ~P z)))`,
  ("@binding:Library/wo.ml:805:4:WOSET_WELL_CONTRAPOS:0", {miz|!(l:A->A->bool). (woset l
==> (forall P.
         (forall x. P x ==> fld l x) /\ (exists x. P x)
         ==> (exists y. P y /\ (forall z. properly l z y ==> ~P z))))
proof
  let l be A->A->bool;
  assume woset l [hyp];
  let P be A->bool;
qed by (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC `P:A->bool`)) (MATCH_MP WOSET_WELL)) THEN ASM_MESON_TAC [WOSET_TRANS_LE; properly]), hyp;
|miz}));;

let WOSET_TOTAL_LE = Miz3_inline.prove
 (`!l:A->A->bool. woset l
                 ==> !x y. fld(l) x /\ fld(l) y ==> l x y \/ (properly l) y x`,
  ("@binding:Library/wo.ml:813:4:WOSET_TOTAL_LE:0", {miz|!(l:A->A->bool). (woset l
==> (forall x y. fld l x /\ fld l y ==> l x y \/ properly l y x)) by (REWRITE_TAC [properly] THEN MESON_TAC [WOSET_REFL; WOSET_TOTAL]);
|miz}));;

let WOSET_TOTAL_LT = Miz3_inline.prove
 (`!l:A->A->bool. woset l ==>
     !x y. fld(l) x /\ fld(l) y
           ==> x = y \/ (properly l) x y \/ (properly l) y x`,
  ("@binding:Library/wo.ml:818:4:WOSET_TOTAL_LT:0", {miz|!(l:A->A->bool). (woset l
==> (forall x y.
         fld l x /\ fld l y
         ==> x = y \/ properly l x y \/ properly l y x)) by (REWRITE_TAC [properly] THEN MESON_TAC [WOSET_TOTAL]);
|miz}));;

let ORDINAL_IMP_WOSET = Miz3_inline.prove
 (`!l:A->A->bool. ordinal l ==> woset l`,
  ("@binding:Library/wo.ml:824:4:ORDINAL_IMP_WOSET:0", {miz|!(l:A->A->bool). (ordinal l ==> woset l) by SIMP_TAC [ordinal];
|miz}));;

let WOSET_FINITE_TOSET = Miz3_inline.prove
 (`!l:A->A->bool. toset l /\ FINITE {(x,y) | l x y} ==> woset l`,
  ("@binding:Library/wo.ml:828:4:WOSET_FINITE_TOSET:0", {miz|!(l:A->A->bool). (toset l /\ FINITE {x,y | l x y} ==> woset l)
proof
  (!(l :A->A->bool).
   (((forall x. fld l x ==> l x x) /\
     (forall x y z. l x y /\ l y z ==> l x z) /\
     (forall x y. l x y /\ l y x ==> x = y)) /\
    (forall x y. fld l x /\ fld l y ==> l x y \/ l y x)) /\
   FINITE (fld l)
   ==> WF (\x y. l x y /\ ~(x = y))) [sufficient2]
  proof
    let l be A->A->bool;
    assume (((forall x. fld l x ==> l x x) /\
      (forall x y z. l x y /\ l y z ==> l x z) /\
      (forall x y. l x y /\ l y x ==> x = y)) /\
     (forall x y. fld l x /\ fld l y ==> l x y \/ l y x)) /\
    FINITE (fld l) [hyp];
    forall x. fld l x ==> l x x [part] by MESON_TAC, hyp;
    forall x y z. l x y /\ l y z ==> l x z [part2] by MESON_TAC, hyp;
    forall x y. l x y /\ l y x ==> x = y [part3] by MESON_TAC, hyp;
    forall x y. fld l x /\ fld l y ==> l x y \/ l y x [part4] by MESON_TAC, hyp;
    FINITE (fld l) [part5] by MESON_TAC, hyp;
    (forall x y z.
         (l x y /\ ~(x = y)) /\ l y z /\ ~(y = z) ==> l x z /\ ~(x = z)) /\
    (forall x. FINITE {y | l y x /\ ~(y = x)}) [sufficient4]
    proof
      thus forall x y z.
          (l x y /\ ~(x = y)) /\ l y z /\ ~(y = z) ==> l x z /\ ~(x = z) by ASM_MESON_TAC [], part, part2, part3, part4, part5;
      thus forall x. FINITE {y | l y x /\ ~(y = x)}
      proof
        now [sufficient5]
          let a be A;
          thus FINITE {y | l y a /\ ~(y = a)}
          proof
            forall x. l x a /\ ~(x = a) ==> x IN fld l [sufficient7] by (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD; IN] THEN ASM_MESON_TAC []), part, part2, part3, part4;
            {y | l y a /\ ~(y = a)} SUBSET fld l [sufficient6] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient7;
          qed by FIRST_X_ASSUM
            ((o) MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), part, part2, part3, part4, part5, sufficient6;
        end;
      qed by X_GEN_TAC `a:A`, part, part2, part3, part4, part5, sufficient5;
    end;
    (forall x. ~(\x y. l x y /\ ~(x = y)) x x) /\
    (forall x y z.
         (\x y. l x y /\ ~(x = y)) x y /\ (\x y. l x y /\ ~(x = y)) y z
         ==> (\x y. l x y /\ ~(x = y)) x z) /\
    (forall x. FINITE {y | (\x y. l x y /\ ~(x = y)) y x}) [sufficient3] by REWRITE_TAC [], sufficient4;
  qed by MATCH_MP_TAC WF_FINITE, sufficient3;
  (!(l :A->A->bool). toset l /\ FINITE (fld l) ==> woset l) [sufficient] by SIMP_TAC [TOSET_POSET; WOSET_WF; properly; poset; IN], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM FINITE_FLD], sufficient;
|miz}));;

(* ======================================================================== *)
(* (2) AXIOM OF CHOICE ==> CANTOR-ZERMELO WELLORDERING THEOREM              *)
(* ======================================================================== *)

(* ------------------------------------------------------------------------ *)
(* UNIONS of initial segments is an initial segment.                        *)
(* ------------------------------------------------------------------------ *)

let UNION_FLD = Miz3_inline.prove
 (`!P. fld(\x y:A. ?l. P l /\ l x y) x <=> ?l. P l /\ fld(l) x`,
  ("@binding:Library/wo.ml:849:4:UNION_FLD:0", {miz|parameter x be A;
forall P.
    fld (\x y. exists l. P l /\ l x y) x <=> (exists l. P l /\ fld l x)
proof
  let P be (A->A->bool)->bool;
qed by (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD] THEN MESON_TAC []);
|miz}));;

let UNION_INSEG = Miz3_inline.prove
 (`!P (l:A->A->bool).
        (!m. P m ==> m inseg l)
        ==> (\x y. ?l. P l /\ l x y) inseg l`,
  ("@binding:Library/wo.ml:853:4:UNION_INSEG:0", {miz|!(P:(A->A->bool)->bool) l. ((forall m. P m ==> m inseg l)
==> (\x y. exists l. P l /\ l x y) inseg l) by (REWRITE_TAC [inseg; UNION_FLD; UNIONS_PRED] THEN ASM_MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Initial segment of a woset is a woset.                                   *)
(* ------------------------------------------------------------------------ *)

let INSEG_SUBSET = Miz3_inline.prove
 (`!(l:A->A->bool) m. m inseg l ==> !x y. m x y ==> l x y`,
  ("@binding:Library/wo.ml:863:4:INSEG_SUBSET:0", {miz|!(l:A->A->bool) m. (m inseg l ==> (forall x y. m x y ==> l x y))
proof
  let l m be A->A->bool;
qed by (REWRITE_TAC [inseg] THEN MESON_TAC []);
|miz}));;

let INSEG_SUBSET_FLD = Miz3_inline.prove
 (`!(l:A->A->bool) m. m inseg l ==> !x. fld(m) x ==> fld(l) x`,
  ("@binding:Library/wo.ml:867:4:INSEG_SUBSET_FLD:0", {miz|!(l:A->A->bool) m. (m inseg l ==> (forall x. fld m x ==> fld l x)) by (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD] THEN MESON_TAC [INSEG_SUBSET]);
|miz}));;

let INSEG_FLD_SUBSET = Miz3_inline.prove
 (`!l m:A->A->bool. l inseg m ==> fld l SUBSET fld m`,
  ("@binding:Library/wo.ml:871:4:INSEG_FLD_SUBSET:0", {miz|!(l:A->A->bool) m. (l inseg m ==> fld l SUBSET fld m)
proof
  let l m be A->A->bool;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP INSEG_SUBSET_FLD)) THEN SET_TAC []);
|miz}));;

let INSEG_WOSET = Miz3_inline.prove
 (`!(l:A->A->bool) m. m inseg l /\ woset l ==> woset m`,
  ("@binding:Library/wo.ml:876:4:INSEG_WOSET:0", {miz|!(l:A->A->bool) m. (m inseg l /\ woset l ==> woset m)
proof
  forall l (m :A->A->bool).
      (forall x y.
           (m :A->A->bool) x y <=> l x y /\ fld (m :A->A->bool) y) /\
      woset l
      ==> woset (m :A->A->bool) [sufficient]
  proof
    let l m be A->A->bool;
    assume (forall x y. m x y <=> l x y /\ fld m y) /\ woset l [hyp];
    forall x y. m x y <=> l x y /\ fld m y [part] by MESON_TAC, hyp;
    woset l [part2] by MESON_TAC, hyp;
    (forall x y. m x y /\ m y x ==> x = y) /\
    (forall s.
         (forall x. s x ==> fld m x) /\ (exists x. s x)
         ==> (exists x. s x /\ (forall y. s y ==> m x y))) [sufficient2]
    proof
      thus forall x y. m x y /\ m y x ==> x = y by ASM_MESON_TAC [WOSET_ANTISYM], part, part2;
      thus forall s.
          (forall x. s x ==> fld m x) /\ (exists x. s x)
          ==> (exists x. s x /\ (forall y. s y ==> m x y))
      proof
        now [sufficient3]
          let P be A->bool;
          thus (forall x. P x ==> fld m x) /\ (exists x. P x)
          ==> (exists x. P x /\ (forall y. P y ==> m x y))
          proof
            ((forall x. P x ==> fld l x) /\ (exists x. P x)
             ==> (exists x. P x /\ (forall y. P y ==> l x y)))
            ==> (forall x. P x ==> fld m x) /\ (exists x. P x)
            ==> (exists x. P x /\ (forall y. P y ==> m x y)) [sufficient4] by (REWRITE_TAC [fld; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]), part, part2;
          qed by FIRST_ASSUM
            ((o) ((o) MP_TAC (SPEC `P:A->bool`)) (MATCH_MP WOSET_WELL)), part, part2, sufficient4;
        end;
      qed by X_GEN_TAC `P:A->bool`, part, part2, sufficient3;
    end;
  qed by REWRITE_TAC [WOSET; SUBSET; GSYM MEMBER_NOT_EMPTY; IN], sufficient2;
qed by REWRITE_TAC [inseg], sufficient;
|miz}));;

let INSEG_ORDINAL = Miz3_inline.prove
 (`!l m:A->A->bool. m inseg l /\ ordinal l ==> ordinal m`,
  ("@binding:Library/wo.ml:886:4:INSEG_ORDINAL:0", {miz|!(l:A->A->bool) m. (m inseg l /\ ordinal l ==> ordinal m)
proof
  let l m be A->A->bool;
  m inseg l /\
  woset l /\
  (forall x. fld l x ==> x = (@y. ~properly l y x))
  ==> woset m /\ (forall x. fld m x ==> x = (@y. ~properly m y x)) [sufficient]
  proof
    assume m inseg l /\
    woset l /\
    (forall x. fld l x ==> x = (@y. ~properly l y x)) [hyp];
    m inseg l [part] by MESON_TAC, hyp;
    woset l [part2] by MESON_TAC, hyp;
    forall x. fld l x ==> x = (@y. ~properly l y x) [part3] by MESON_TAC, hyp;
    thus woset m by ASM_MESON_TAC [INSEG_WOSET], part, part2, part3;
    thus forall x. fld m x ==> x = (@y. ~properly m y x)
    proof
      let x be A;
      assume fld m x [hyp2];
      fld l x ==> x = (@y. ~properly l y x) [fact] by SPEC `x:A`, part3;
      forall x. fld m x ==> fld l x [fact2] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP INSEG_SUBSET_FLD)) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, hyp2;
      now [sufficient7]
        let y be A;
        thus ~properly l y x <=> ~properly m y x
        proof
          now [sufficient9]
            assume forall x y. m x y <=> l x y /\ fld m y [hyp3];
            thus properly l y x <=> properly m y x by ASM_REWRITE_TAC [properly], hyp3, hyp2;
          end;
          properly l y x <=> properly m y x [sufficient8] by RULE_ASSUM_TAC (REWRITE_RULE [inseg]), part, part2, hyp2, fact2, sufficient9;
        qed by AP_TERM_TAC, sufficient8;
      end;
      (\y. ~properly l y x) = (\y. ~properly m y x) [sufficient6] by ABS_TAC, part, part2, hyp2, fact2, sufficient7;
      (@y. ~properly l y x) = (@y. ~properly m y x) [sufficient5] by AP_TERM_TAC, sufficient6;
      x = (@y. ~properly l y x) <=> x = (@y. ~properly m y x) [sufficient4] by AP_TERM_TAC, sufficient5;
      x = (@y. ~properly l y x) ==> x = (@y. ~properly m y x) [sufficient3] by MATCH_MP_TAC EQ_IMP, sufficient4;
      (fld l x ==> x = (@y. ~properly l y x)) ==> x = (@y. ~properly m y x) [sufficient2] by ASM_SIMP_TAC [], part, part2, hyp2, fact2, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by REWRITE_TAC [ordinal], sufficient;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Properties of segments of the `linseg` form.                             *)
(* ------------------------------------------------------------------------ *)

let LINSEG_INSEG = Miz3_inline.prove
 (`!(l:A->A->bool) a. woset l ==> (linseg l a) inseg l`,
  ("@binding:Library/wo.ml:901:4:LINSEG_INSEG:0", {miz|!(l:A->A->bool) a. (woset l ==> linseg l a inseg l)
proof
  let l be A->A->bool;
  let a be A;
  assume woset l [hyp];
  forall x y.
      l x y /\ properly l y a <=>
      l x y /\
      (exists y'. l y y' /\ properly l y' a \/ l y' y /\ properly l y a) [sufficient] by ASM_MESON_TAC [WOSET_TRANS_LE], hyp;
qed by REWRITE_TAC [inseg; linseg; REWRITE_RULE [IN] IN_FLD], sufficient;
|miz}));;

let LINSEG_WOSET = Miz3_inline.prove
 (`!(l:A->A->bool) a. woset l ==> woset(linseg l a)`,
  ("@binding:Library/wo.ml:907:4:LINSEG_WOSET:0", {miz|!(l:A->A->bool) a. (woset l ==> woset (linseg l a)) by MESON_TAC [INSEG_WOSET; LINSEG_INSEG];
|miz}));;

let LINSEG_FLD = Miz3_inline.prove
 (`!(l:A->A->bool) a x. woset l ==> (fld (linseg l a) x <=> (properly l) x a)`,
  ("@binding:Library/wo.ml:911:4:LINSEG_FLD:0", {miz|!(l:A->A->bool) a x. (woset l ==> (fld (linseg l a) x <=> properly l x a))
proof
  (!(l :A->A->bool).
   forall a x.
       woset l
       ==> ((exists y.
                 l x y /\ l y a /\ ~(y = a) \/ l y x /\ l x a /\ ~(x = a)) <=>
            l x a /\ ~(x = a))) [sufficient] by MESON_TAC [WOSET_REFL; WOSET_TRANS; WOSET_ANTISYM; REWRITE_RULE [IN] IN_FLD];
qed by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD; linseg; properly], sufficient;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Key fact: a proper initial segment is of the special form.               *)
(* ------------------------------------------------------------------------ *)

let INSEG_PROPER_SUBSET = Miz3_inline.prove
 (`!(l:A->A->bool) m. m inseg l /\ ~(l = m) ==>
                   ?x y. l x y /\ ~m x y`,
  ("@binding:Library/wo.ml:920:4:INSEG_PROPER_SUBSET:0", {miz|!(l:A->A->bool) m. (m inseg l /\ ~(l = m) ==> (exists x y. l x y /\ ~m x y)) by (REWRITE_TAC [GSYM PAIRED_EXT] THEN MESON_TAC [INSEG_SUBSET]);
|miz}));;

let INSEG_PROPER_SUBSET_FLD = Miz3_inline.prove
 (`!(l:A->A->bool) m. m inseg l /\ ~(l = m) ==>
                   ?a. fld(l) a /\ ~fld(m) a`,
  ("@binding:Library/wo.ml:925:4:INSEG_PROPER_SUBSET_FLD:0", {miz|!(l:A->A->bool) m. (m inseg l /\ ~(l = m) ==> (exists a. fld l a /\ ~fld m a)) by MESON_TAC [INSEG_PROPER_SUBSET; REWRITE_RULE [IN] IN_FLD; inseg];
|miz}));;

let INSEG_LINSEG = Miz3_inline.prove
 (`!(l:A->A->bool) m. woset l ==>
      (m inseg l <=> (m = l) \/ (?a. fld(l) a /\ (m = linseg l a)))`,
  ("@binding:Library/wo.ml:930:4:INSEG_LINSEG:0", {miz|(!(l :A->A->bool).
 !m.
     woset l
     ==> (m inseg l) = (m = l \/ (?a. fld l a /\ m = linseg l a))) [1]
proof
  !m (l :A->A->bool).
      woset (l :A->A->bool)
      ==> (m inseg (l :A->A->bool)) =
          (m = (l :A->A->bool) \/
           (?a. fld (l :A->A->bool) a /\ m = linseg (l :A->A->bool) a)) [2]
  proof
    let m l be A->A->bool;
    assume woset l [3];
    m = l ==> (m inseg l) = (m = l \/ (?a. fld l a /\ m = linseg l a)) [4]
    proof
      assume m = l [5];
      !x y. l x y = (l x y /\ (?y'. l y y' \/ l y' y)) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),3,5;
      l inseg l [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [inseg; REWRITE_RULE [IN] IN_FLD]),3,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,7;
    ~(m = l) ==> (m inseg l) = (m = l \/ (?a. fld l a /\ m = linseg l a)) [8]
    proof
      assume ~(m = l) [9];
      m inseg l ==> (?a. fld l a /\ m = linseg l a) [10]
      proof
        assume m inseg l [11];
        (!x. fld l x /\ ~fld m x ==> fld l x) /\
        (?x. fld l x /\ ~fld m x) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [INSEG_PROPER_SUBSET_FLD]),3,9,11;
        !a.
            (!z. properly l z a ==> ~(fld l z /\ ~fld m z))
            ==> ~fld m a
            ==> fld l a
            ==> (?a.
                     fld l a /\
                     (!x y. m x y = (l x y /\ properly l y a))) [13]
        proof
          let a be A;
          assume !z. properly l z a ==> ~(fld l z /\ ~fld m z) [14];
          assume ~fld m a [15];
          assume fld l a [16];
          !x y. m x y = (l x y /\ properly l y a) [17] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [INSEG_SUBSET;
  INSEG_SUBSET_FLD;
  REWRITE_RULE [IN] IN_FLD;
  WOSET_TOTAL_LE;
  properly;
  inseg]),3,9,11,16,15,14;
          fld l a /\ (!x y. m x y = (l x y /\ properly l y a)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,11,16,15,14,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),3,9,11,16,15,14,18;
        (?y.
             (fld l y /\ ~fld m y) /\
             (!z. properly l z y ==> ~(fld l z /\ ~fld m z)))
        ==> (?a. fld l a /\ (!x y. m x y = (l x y /\ properly l y a))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)),3,9,11,13;
        ((!x. fld l x /\ ~fld m x ==> fld l x) /\
         (?x. fld l x /\ ~fld m x)
         ==> (?y.
                  (fld l y /\ ~fld m y) /\
                  (!z. properly l z y ==> ~(fld l z /\ ~fld m z))))
        ==> (?a. fld l a /\ (!x y. m x y = (l x y /\ properly l y a))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),3,9,11,12,19;
        ((!x. fld l x /\ ~fld m x ==> fld l x) /\
         (?x. fld l x /\ ~fld m x)
         ==> (?y.
                  (fld l y /\ ~fld m y) /\
                  (!z. properly l z y ==> ~(fld l z /\ ~fld m z))))
        ==> (?a. fld l a /\ m = linseg l a) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [linseg; GSYM PAIRED_EXT]),3,9,11,20;
        ((!x. (\x. fld l x /\ ~fld m x) x ==> fld l x) /\
         (?x. (\x. fld l x /\ ~fld m x) x)
         ==> (?y.
                  (\x. fld l x /\ ~fld m x) y /\
                  (!z. properly l z y ==> ~(\x. fld l x /\ ~fld m x) z)))
        ==> (?a. fld l a /\ m = linseg l a) [22]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),3,9,11,21;
        (!P.
             (!x. P x ==> fld l x) /\ (?x. P x)
             ==> (?y. P y /\ (!z. properly l z y ==> ~P z)))
        ==> (?a. fld l a /\ m = linseg l a) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. fld(l) x /\\ ~fld(m) x")))),3,9,11,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP WOSET_WELL_CONTRAPOS))),3,9,11,23;
      !a. m = linseg l a ==> fld l a ==> m inseg l [24]
      proof
        let a be A;
        assume m = linseg l a [25];
        assume fld l a [26];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LINSEG_INSEG]),3,9,26,25;
      (?a. fld l a /\ m = linseg l a) ==> m inseg l [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),3,9,24;
      (m inseg l) = (?a. fld l a /\ m = linseg l a) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),3,9,10,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,9,28;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m:A->A->bool = l")),3,4,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* A proper initial segment can be extended by its bounding element.        *)
(* ------------------------------------------------------------------------ *)

let EXTEND_FLD = Miz3_inline.prove
 (`!(l:A->A->bool) x. woset l ==> (fld (\ x y. l x y /\ l y a) x <=> l x a)`,
  ("@binding:Library/wo.ml:951:4:EXTEND_FLD:0", {miz|parameter a be A;
forall l x. woset l ==> (fld (\x y. l x y /\ l y a) x <=> l x a)
proof
  let l be A->A->bool;
  let x be A;
  assume woset l [hyp];
  (exists y. l x y /\ l y a \/ l y x /\ l x a) <=> l x a [sufficient] by ASM_MESON_TAC [WOSET_TRANS; WOSET_REFL; REWRITE_RULE [IN] IN_FLD], hyp;
qed by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient;
|miz}));;

let EXTEND_INSEG = Miz3_inline.prove
 (`!(l:A->A->bool) a. woset l /\ fld(l) a ==> (\ x y. l x y /\ l y a) inseg l`,
  ("@binding:Library/wo.ml:956:4:EXTEND_INSEG:0", {miz|!(l:A->A->bool) a. (woset l /\ fld l a ==> (\x y. l x y /\ l y a) inseg l)
proof
  let l be A->A->bool;
  let a be A;
  assume woset l /\ fld l a [hyp];
  woset l [part] by MESON_TAC, hyp;
  fld l a [part2] by MESON_TAC, hyp;
  forall x y. l x y /\ l y a <=> l x y /\ fld (\x y. l x y /\ l y a) y [sufficient]
  proof
    let x y be A;
  qed by IMP_RES_THEN (fun t -> REWRITE_TAC [t]) EXTEND_FLD, part, part2;
qed by REWRITE_TAC [inseg], sufficient;
|miz}));;

let EXTEND_LINSEG = Miz3_inline.prove
 (`!(l:A->A->bool) a. woset l /\ fld(l) a ==>
       (\ x y. linseg l a  x y \/ (y = a) /\ (fld(linseg l a) x \/ (x = a)))
                inseg l`,
  ("@binding:Library/wo.ml:961:4:EXTEND_LINSEG:0", {miz|!(l:A->A->bool) a. (woset l /\ fld l a
==> (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
    l)
proof
  let l be A->A->bool;
  let a be A;
  now [sufficient]
    assume woset l [hyp];
    assume fld l a [hyp2];
    thus (\x y. l x y /\ l y a) inseg l
    ==> (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
        l
    proof
      forall x y.
          (\y. l x y /\ l y a) y <=>
          (\y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) y [sufficient6]
      proof
        let x y be A;
        l x y /\ l y a <=> linseg l a x y \/ y = a /\ (properly l x a \/ x = a) [sufficient7] by (REWRITE_TAC [linseg; properly] THEN ASM_MESON_TAC [WOSET_REFL]), hyp, hyp2;
      qed by IMP_RES_THEN (fun th -> REWRITE_TAC [th]) LINSEG_FLD, hyp, hyp2, sufficient7;
      forall x y.
          (\x y. l x y /\ l y a) x y <=>
          (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) x
          y [sufficient5] by PBETA_TAC, hyp, hyp2, sufficient6;
      (\x y. l x y /\ l y a) =
      (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) [sufficient4] by ONCE_REWRITE_TAC [GSYM PAIRED_EXT], sufficient5;
      (inseg) (\x y. l x y /\ l y a) =
      (inseg)
      (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) [sufficient3] by AP_TERM_TAC, sufficient4;
      (\x y. l x y /\ l y a) inseg l <=>
      (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
      l [sufficient2] by AP_THM_TAC, hyp, hyp2, sufficient3;
    qed by MATCH_MP_TAC EQ_IMP, sufficient2;
  end;
qed by DISCH_THEN
  (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC (MATCH_MP EXTEND_INSEG th))), sufficient;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Key canonicality property of ordinals.                                   *)
(* ------------------------------------------------------------------------ *)

let ORDINAL_CHAINED_LEMMA = Miz3_inline.prove
 (`!(k:A->A->bool) l m.
        ordinal(l) /\ ordinal(m)
        ==> k inseg l /\ k inseg m
            ==> k = l \/ k = m \/ ?a. fld(l) a /\ fld(m) a /\
                                      k = linseg l a /\
                                      k = linseg m a`,
  ("@binding:Library/wo.ml:976:4:ORDINAL_CHAINED_LEMMA:0", {miz|!k (l :A->A->bool) m.
    ordinal (l :A->A->bool) /\ ordinal m
    ==> k inseg (l :A->A->bool) /\ k inseg m
    ==> k = (l :A->A->bool) \/
        k = m \/
        (?a.
             fld (l :A->A->bool) a /\
             fld m a /\
             k = linseg (l :A->A->bool) a /\
             k = linseg m a) [1]
proof
  (!(l :A->A->bool).
   !k m.
       ordinal l /\ ordinal m
       ==> k inseg l /\ k inseg m
       ==> k = l \/
           k = m \/
           (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a)) [2]
  proof
    let l k m be A->A->bool;
    (!x. fld m x ==> x = (@y. ~properly m y x))
    ==> woset m
    ==> (!x. fld l x ==> x = (@y. ~properly l y x))
    ==> woset l
    ==> k inseg l /\ k inseg m
    ==> k = l \/
    k = m \/
    (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [3]
    proof
      assume !x. fld m x ==> x = (@y. ~properly m y x) [4];
      assume woset m [5];
      assume !x. fld l x ==> x = (@y. ~properly l y x) [6];
      assume woset l [7];
      k = l
      ==> (k = l \/ (?a. fld l a /\ k = linseg l a)) /\
          (k = m \/ (?a. fld m a /\ k = linseg m a))
      ==> k = l \/
          k = m \/
          (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [8]
      proof
        assume k = l [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,9;
      ~(k = l)
      ==> (k = l \/ (?a. fld l a /\ k = linseg l a)) /\
          (k = m \/ (?a. fld m a /\ k = linseg m a))
      ==> k = l \/
          k = m \/
          (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [10]
      proof
        assume ~(k = l) [11];
        k = m
        ==> (?a. fld l a /\ k = linseg l a) /\
            (k = m \/ (?a. fld m a /\ k = linseg m a))
        ==> k = m \/
            (?a.
                 fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [12]
        proof
          assume k = m [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),7,6,5,4,11,13;
        ~(k = m)
        ==> (?a. fld l a /\ k = linseg l a) /\
            (k = m \/ (?a. fld m a /\ k = linseg m a))
        ==> k = m \/
            (?a.
                 fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [14]
        proof
          assume ~(k = m) [15];
          !b a.
              k = linseg m b
              ==> fld m b
              ==> k = linseg l a
              ==> fld l a
              ==> (?a.
                       fld l a /\
                       fld m a /\
                       k = linseg l a /\
                       k = linseg m a) [16]
          proof
            let b a be A;
            assume k = linseg m b [17];
            assume fld m b [18];
            assume k = linseg l a [19];
            assume fld l a [20];
            !y. ~properly l y a = ~properly m y b [21]
            proof
              let y be A;
              (!x y.
                   (l x y /\ properly l y a) =
                   (m x y /\ properly m y b))
              ==> properly l y a = properly m y b [22]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [WOSET_REFL; properly; REWRITE_RULE [IN] IN_FLD]),7,6,5,4,11,15,20,19,18;
              linseg l a = linseg m b
              ==> properly l y a = properly m y b [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [linseg; GSYM PAIRED_EXT]),7,6,5,4,11,15,20,19,18,22;
              k = linseg m b ==> properly l y a = properly m y b [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11,15,20,19,18,23;
              properly l y a = properly m y b [25]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "k = linseg m (b:A)")),7,6,5,4,11,15,20,19,18,17,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,11,15,20,19,18,17,25;
            (\y. ~properly l y a) = (\y. ~properly m y b) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),7,6,5,4,11,15,20,19,18,17,21;
            (@y. ~properly l y a) = (@y. ~properly m y b) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),7,6,5,4,11,15,20,19,18,17,26;
            (@y. ~properly l y a) = b [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th -> SUBST1_TAC (MATCH_MP th (ASSUME (parse_term "fld(m) (b:A)"))))),7,6,5,4,11,15,20,19,18,17,27;
            a = b [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th -> SUBST1_TAC (MATCH_MP th (ASSUME (parse_term "fld(l) (a:A)"))))),7,6,5,4,11,15,20,19,18,17,28;
            fld m a /\ linseg l a = linseg m a [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "a:A = b") (fun th -> ASM_MESON_TAC [th])),7,6,5,4,11,15,20,19,18,17,29;
            fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11,15,20,19,18,17,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),7,6,5,4,11,15,20,19,18,17,31;
          (?a. fld l a /\ k = linseg l a) /\
          (?a. fld m a /\ k = linseg m a)
          ==> (?a.
                   fld l a /\
                   fld m a /\
                   k = linseg l a /\
                   k = linseg m a) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC))),7,6,5,4,11,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11,15,32;
        (?a. fld l a /\ k = linseg l a) /\
        (k = m \/ (?a. fld m a /\ k = linseg m a))
        ==> k = m \/
            (?a.
                 fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:A->A->bool = m")),7,6,5,4,11,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11,33;
      (k = l \/ (?a. fld l a /\ k = linseg l a)) /\
      (k = m \/ (?a. fld m a /\ k = linseg m a))
      ==> k = l \/
          k = m \/
          (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k:A->A->bool = l")),7,6,5,4,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM
  (fun th -> TRY (fun g -> REWRITE_TAC [MATCH_MP INSEG_LINSEG th] g))),7,6,5,4,34;
    (woset l /\ (!x. fld l x ==> x = (@y. ~properly l y x))) /\
    woset m /\
    (!x. fld m x ==> x = (@y. ~properly m y x))
    ==> k inseg l /\ k inseg m
    ==> k = l \/
    k = m \/
    (?a. fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [35]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ordinal]),35;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let ORDINAL_CHAINED = Miz3_inline.prove
 (`!(l:A->A->bool) m. ordinal(l) /\ ordinal(m) ==> m inseg l \/ l inseg m`,
  ("@binding:Library/wo.ml:999:4:ORDINAL_CHAINED:0", {miz|!(l:A->A->bool) m. (ordinal l /\ ordinal m ==> m inseg l \/ l inseg m)
proof
  let l m be A->A->bool;
  now [sufficient]
    assume woset l [hyp];
    assume forall x. fld l x ==> x = (@y. ~properly l y x) [hyp2];
    assume woset m [hyp3];
    assume forall x. fld m x ==> x = (@y. ~properly m y x) [hyp4];
    assume forall k.
        k inseg l /\ k inseg m
        ==> k = l \/
            k = m \/
            (exists a.
                 fld l a /\ fld m a /\ k = linseg l a /\ k = linseg m a) [hyp5];
    thus m inseg l \/ l inseg m
    proof
      now [branch]
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg l [hyp6];
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg m [hyp7];
        thus (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) = l
        ==> m inseg l \/ l inseg m by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
      end;
      now [branch2]
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg l [hyp8];
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg m [hyp9];
        thus (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) = m
        ==> m inseg l \/ l inseg m by ASM_MESON_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp8, hyp9;
      end;
      now [branch3]
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg l [hyp10];
        assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg m [hyp11];
        thus (exists a.
             fld l a /\
             fld m a /\
             (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) =
             linseg l a /\
             (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) =
             linseg m a)
        ==> m inseg l \/ l inseg m
        proof
          now [sufficient5]
            let a be A;
            assume fld l a [hyp12];
            assume fld m a [hyp13];
            assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) = linseg l a [hyp14];
            assume (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) = linseg m a [hyp15];
            thus m inseg l \/ l inseg m
            proof
              exists k. (k inseg l /\ k inseg m) /\ k a a [sufficient12]
              proof
                take \x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a);
                (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                l /\
                (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                m [sufficient14]
                proof
                  thus (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                  l
                  proof
                    woset l /\ fld l a [sufficient19] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15;
                  qed by MATCH_MP_TAC EXTEND_LINSEG, sufficient19;
                  thus (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                  m
                  proof
                    woset m /\ fld m a [sufficient18] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp15;
                    (\x y. linseg m a x y \/ y = a /\ (fld (linseg m a) x \/ x = a)) inseg
                    m [sufficient17] by MATCH_MP_TAC EXTEND_LINSEG, sufficient18;
                    linseg m a = linseg l a
                    ==> (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                        m [sufficient16] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp15, sufficient17;
                    (\x y. exists k. (k inseg l /\ k inseg m) /\ k x y) = linseg l a
                    ==> (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                        m [sufficient15] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp15, sufficient16;
                  qed by MATCH_MP_TAC, sufficient15, hyp14;
                end;
                ((\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                 l /\
                 (\x y. linseg l a x y \/ y = a /\ (fld (linseg l a) x \/ x = a)) inseg
                 m) /\
                (\y. linseg l a a y \/ y = a /\ (fld (linseg l a) a \/ a = a)) a [sufficient13] by REWRITE_TAC [], sufficient14;
              qed by PBETA_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient13;
              ~((exists k. (k inseg l /\ k inseg m) /\ k a a) <=>
                l a a /\ properly l a a) [sufficient11] by REWRITE_TAC [properly], sufficient12;
              ((exists k. (k inseg l /\ k inseg m) /\ k a a) <=> linseg l a a a)
              ==> false [sufficient10] by REWRITE_TAC [linseg], sufficient11;
              ~(forall x x'.
                    (exists k. (k inseg l /\ k inseg m) /\ k x x') <=>
                    linseg l a x x') [sufficient9] by DISCH_THEN ((o) MP_TAC (SPECL [`a:A`; `a:A`])), hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient10;
              ~((\x y. exists k. (k inseg l /\ k inseg m) /\ k x y) = linseg l a) [sufficient8] by REWRITE_TAC [FUN_EQ_THM], sufficient9;
              ~(m inseg l \/ l inseg m)
              ==> ~((\x y. exists k. (k inseg l /\ k inseg m) /\ k x y) = linseg l a) [sufficient7] by DISCH_THEN (K ALL_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient8;
              (\x y. exists k. (k inseg l /\ k inseg m) /\ k x y) = linseg l a
              ==> m inseg l \/ l inseg m [sufficient6] by CONV_TAC CONTRAPOS_CONV, hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient7;
            qed by MP_TAC
              (ASSUME
                 `(\x y. ?k. (k inseg l /\ k inseg m) /\ k x y) = linseg l (a:A)`), hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient6;
          end;
        qed by DISCH_THEN (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, hyp4, hyp5, hyp10, hyp11, sufficient5;
      end;
      (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg l /\
      (\x y. exists l'. (l' inseg l /\ l' inseg m) /\ l' x y) inseg m
      ==> m inseg l \/ l inseg m [sufficient4] by DISCH_THEN
        (fun th ->
           then_ (STRIP_ASSUME_TAC th)
             (FIRST_ASSUM ((o) (REPEAT_TCL DISJ_CASES_THEN MP_TAC) (C MATCH_MP th)))), hyp, hyp2, hyp3, hyp4, hyp5, branch, branch2, branch3;
      ((forall m'. (\k. k inseg l /\ k inseg m) m' ==> m' inseg l)
       ==> (\x y. exists l'. (\k. k inseg l /\ k inseg m) l' /\ l' x y) inseg
           l) /\
      ((forall m'. (\k. k inseg l /\ k inseg m) m' ==> m' inseg m)
       ==> (\x y. exists l'. (\k. k inseg l /\ k inseg m) l' /\ l' x y) inseg
           m)
      ==> m inseg l \/ l inseg m [sufficient3] by REWRITE_TAC [TAUT `(a /\ b ==> a) /\ (a /\ b ==> b)`], sufficient4;
      (forall l'.
           (forall m'. (\k. k inseg l /\ k inseg m) m' ==> m' inseg l')
           ==> (\x y. exists l'. (\k. k inseg l /\ k inseg m) l' /\ l' x y) inseg
               l')
      ==> m inseg l \/ l inseg m [sufficient2] by DISCH_THEN
        (fun th ->
           MP_TAC
             (CONJ (SPEC `l:A->A->bool` th)
                (SPEC `m:A->A->bool` th))), hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
    qed by MP_TAC
      (SPEC `\k:A->A->bool. k inseg l /\ k inseg m` UNION_INSEG), hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
  end;
qed by DISCH_THEN
  (fun th ->
     then_ (STRIP_ASSUME_TAC (REWRITE_RULE [ordinal] th))
       (ASSUME_TAC (MATCH_MP ORDINAL_CHAINED_LEMMA th))), sufficient;
|miz}));;

let ORDINAL_FLD_UNIQUE = Miz3_inline.prove
 (`!l m:A->A->bool.
        ordinal l /\ ordinal m /\ fld l = fld m ==> l = m`,
  ("@binding:Library/wo.ml:1027:4:ORDINAL_FLD_UNIQUE:0", {miz|!(l:A->A->bool) m. (ordinal l /\ ordinal m /\ fld l = fld m ==> l = m)
proof
  let l m be A->A->bool;
  assume ordinal l /\ ordinal m /\ fld l = fld m [hyp];
  (ordinal l /\ ordinal m ==> m inseg l \/ l inseg m) ==> l = m [sufficient] by (REWRITE_TAC [inseg; FUN_EQ_THM; FORALL_PAIR_THM] THEN ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]), hyp;
qed by MP_TAC
  (ISPECL [`l:A->A->bool`; `m:A->A->bool`]
     ORDINAL_CHAINED), hyp, sufficient;
|miz}));;

let ORDINAL_FLD_SUBSET = Miz3_inline.prove
 (`!l m:A->A->bool.
        ordinal l /\ ordinal m /\ fld l SUBSET fld m ==> l inseg m`,
  ("@binding:Library/wo.ml:1036:4:ORDINAL_FLD_SUBSET:0", {miz|!(l:A->A->bool) m. (ordinal l /\ ordinal m /\ fld l SUBSET fld m ==> l inseg m)
proof
  let l m be A->A->bool;
  assume ordinal l /\ ordinal m /\ fld l SUBSET fld m [hyp];
  now [sufficient3]
    assume m inseg l [hyp2];
    thus l inseg m
    proof
      forall x. fld m x ==> fld l x [fact] by MATCH_MP INSEG_SUBSET_FLD, hyp2;
      (forall x. fld m x ==> fld l x)
      ==> ordinal l /\ ordinal m /\ fld l = fld m [sufficient6] by ASM SET_TAC [], hyp, hyp2;
      ordinal l /\ ordinal m /\ fld l = fld m [sufficient5] by MATCH_MP_TAC, sufficient6, fact;
      l = m [sufficient4] by MATCH_MP_TAC ORDINAL_FLD_UNIQUE, sufficient5;
    qed by MATCH_MP_TAC (MESON [INSEG_REFL] `x = y ==> x inseg y`), sufficient4;
  end;
  m inseg l \/ l inseg m ==> l inseg m [sufficient2] by STRIP_TAC, hyp, sufficient3;
  (ordinal l /\ ordinal m ==> m inseg l \/ l inseg m) ==> l inseg m [sufficient] by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MP_TAC
  (ISPECL [`l:A->A->bool`; `m:A->A->bool`]
     ORDINAL_CHAINED), hyp, sufficient;
|miz}));;

let ORDINAL_FLD_SUBSET_EQ = Miz3_inline.prove
 (`!l m:A->A->bool.
        ordinal l /\ ordinal m ==> (fld l SUBSET fld m <=> l inseg m)`,
  ("@binding:Library/wo.ml:1047:4:ORDINAL_FLD_SUBSET_EQ:0", {miz|!(l:A->A->bool) m. (ordinal l /\ ordinal m ==> (fld l SUBSET fld m <=> l inseg m)) by MESON_TAC [ORDINAL_FLD_SUBSET; INSEG_FLD_SUBSET];
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Proof that any non-universe ordinal can be extended to its "successor".  *)
(* ------------------------------------------------------------------------ *)

let FLD_SUC = Miz3_inline.prove
 (`!(l:A->A->bool) a.
     fld(\ x y. l x y \/ (y = a) /\ (fld(l) x \/ (x = a))) x <=>
     fld(l) x \/ (x = a)`,
  ("@binding:Library/wo.ml:1056:4:FLD_SUC:0", {miz|parameter x be A;
!l a.
    fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x =
    (fld l x \/ x = a) [1]
proof
  let l be A->A->bool;
  let a be A;
  !y. l x y ==> (?y. l x y \/ l y x) \/ x = a [2]
  proof
    let y be A;
    assume l x y [3];
    ?y. l x y \/ l y x [4] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
  qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISJ1_TAC),3,4;
  !y' y. l x y' ==> y = a ==> (?y. l x y \/ l y x) \/ x = a [5]
  proof
    let y' y be A;
    assume l x y' [6];
    assume y = a [7];
    ?y. l x y \/ l y x [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),7,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY DISJ1_TAC),7,6,8;
  !y' y. l y' x ==> y = a ==> (?y. l x y \/ l y x) \/ x = a [9]
  proof
    let y' y be A;
    assume l y' x [10];
    assume y = a [11];
    ?y. l x y \/ l y x [12]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),11,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY DISJ1_TAC),11,10,12;
  !y. x = a ==> y = a ==> (?y. l x y \/ l y x) \/ x = a [13]
  proof
    let y be A;
    assume x = a [14];
    assume y = a [15];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),15,14;
  !y. l y x ==> (?y. l x y \/ l y x) \/ x = a [16]
  proof
    let y be A;
    assume l y x [17];
    ?y. l x y \/ l y x [18]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (TRY DISJ1_TAC),17,18;
  !y y'. l y y' ==> x = a ==> (?y. l x y \/ l y x) \/ x = a [19]
  proof
    let y y' be A;
    assume l y y' [20];
    assume x = a [21];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),21,20;
  !y' y. l y' y ==> x = a ==> (?y. l x y \/ l y x) \/ x = a [22]
  proof
    let y' y be A;
    assume l y' y [23];
    assume x = a [24];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),24,23;
  !y. y = a ==> x = a ==> (?y. l x y \/ l y x) \/ x = a [25]
  proof
    let y be A;
    assume y = a [26];
    assume x = a [27];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),27,26;
  (?y.
       (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
       l y x \/
       x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a))
  ==> (?y. l x y \/ l y x) \/ x = a [28]
    by MIZ3_HOL_BRANCHES [] 8 (REPEAT STRIP_TAC),2,5,9,13,16,19,22,25;
  !y.
      l x y
      ==> (?y.
               (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
               l y x \/
               x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a)) [29]
  proof
    let y be A;
    assume l x y [30];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),30;
  !y.
      l y x
      ==> (?y.
               (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
               l y x \/
               x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a)) [31]
  proof
    let y be A;
    assume l y x [32];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),32;
  x = a
  ==> (?y.
           (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
           l y x \/
           x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a)) [33]
  proof
    assume x = a [34];
    ?y. (l a y \/ y = a) \/ l y a \/ (?y'. l y y' \/ l y' y) \/ y = a [35]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),34;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),34,35;
  (?y. l x y \/ l y x) \/ x = a
  ==> (?y.
           (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
           l y x \/
           x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a)) [36]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),29,31,33;
  (?y.
       (l x y \/ y = a /\ ((?y. l x y \/ l y x) \/ x = a)) \/
       l y x \/
       x = a /\ ((?y'. l y y' \/ l y' y) \/ y = a)) =
  ((?y. l x y \/ l y x) \/ x = a) [37]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),28,36;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),37;
|miz}));;

let ORDINAL_SUC = Miz3_inline.prove
 (`!l:A->A->bool. ordinal(l) /\ (?x. ~(fld(l) x)) ==>
                 ordinal(\x y. l x y \/ (y = @y. ~fld(l) y) /\
                                           (fld(l) x \/ (x = @y. ~fld(l) y)))`,
  ("@binding:Library/wo.ml:1064:4:ORDINAL_SUC:0", {miz|(!(l :A->A->bool).
 ordinal l /\ (?x. ~fld l x)
 ==> ordinal
     (\x y.
          l x y \/
          y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y)))) [1]
proof
  let l be A->A->bool;
  (?x. ~fld l x)
  ==> (!x. fld l x ==> x = (@y. ~properly l y x))
  ==> woset l
  ==> woset
      (\x y.
           l x y \/
           y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y))) /\
      (!x.
           fld
           (\x y.
                l x y \/
                y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y)))
           x
           ==> x =
               (@y.
                    ~properly
                     (\x y.
                          l x y \/
                          y = (@y. ~fld l y) /\
                          (fld l x \/ x = (@y. ~fld l y)))
                     y
                     x)) [2]
  proof
    assume ?x. ~fld l x [3];
    assume !x. fld l x ==> x = (@y. ~properly l y x) [4];
    assume woset l [5];
    !a.
    (@y. ~fld l y) = a
    ==> woset (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) /\
    (!x.
       fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x
       ==> x =
           (@y.
                ~properly (\x y. l x y \/ y = a /\ (fld l x \/ x = a))
                 y
                 x)) [6]
    proof
      let a be A;
      assume (@y. ~fld l y) = a [7];
      ?y. ~fld l y [8] by ACCEPT_TAC,3;
      ~fld l (@y. ~fld l y) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,7,8;
      ~fld l a [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "a"),5,4,3,7,9;
      ~fld l a
      ==> woset (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) /\
          (!x.
               fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x
               ==> x =
                   (@y.
                        ~properly
                         (\x y. l x y \/ y = a /\ (fld l x \/ x = a))
                         y
                         x)) [11]
      proof
        assume ~fld l a [12];
        !x y.
            (l x y \/ y = a /\ (fld l x \/ x = a)) /\
            (l y x \/ x = a /\ (fld l y \/ y = a))
            ==> x = y [13]
        proof
          let x y be A;
          l y x ==> l x y ==> x = y [14]
          proof
            assume l y x [15];
            assume l x y [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [WOSET_ANTISYM]),5,4,3,7,12,16,15;
          fld l y ==> x = a ==> l x y ==> x = y [17]
          proof
            assume fld l y [18];
            assume x = a [19];
            assume l x y [20];
            ~(a = y) ==> ~ ~fld l a [21]
            proof
              assume ~(a = y) [22];
              ~(a = y) ==> fld l y ==> l a y ==> ~ ~fld l a [23]
              proof
                assume ~(a = y) [24];
                assume fld l y [25];
                assume l a y [26];
                l a y \/ l y a [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,26,25,24;
                ?y. l a y \/ l y a [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:A")),5,4,3,7,26,25,24,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),5,4,3,7,26,25,24,28;
              x = a ==> ~ ~fld l a [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,3,7,20,18,22,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),5,4,3,7,20,19,18,22,29;
            ~fld l a ==> a = y [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,4,3,7,20,19,18,21;
            a = y [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~fld(l:A->A->bool) a")),5,4,3,7,12,20,19,18,30;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,20,19,18,31;
          y = a ==> x = a ==> l x y ==> x = y [32]
          proof
            assume y = a [33];
            assume x = a [34];
            assume l x y [35];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,35,34,33;
          l y x ==> fld l x ==> y = a ==> x = y [36]
          proof
            assume l y x [37];
            assume fld l x [38];
            assume y = a [39];
            ~(x = a) ==> ~ ~fld l a [40]
            proof
              assume ~(x = a) [41];
              ~(x = a) ==> l a x ==> ~ ~fld l a [42]
              proof
                assume ~(x = a) [43];
                assume l a x [44];
                l a x \/ l x a [45]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,38,44,43;
                ?y. l a y \/ l y a [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:A")),5,4,3,7,38,44,43,45;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),5,4,3,7,38,44,43,46;
              y = a ==> ~ ~fld l a [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,3,7,38,37,41,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),5,4,3,7,39,38,37,41,47;
            ~fld l a ==> x = a [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,4,3,7,39,38,37,40;
            x = a [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~fld(l:A->A->bool) a")),5,4,3,7,12,39,38,37,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,39,38,37,49;
          fld l y ==> x = a ==> fld l x ==> y = a ==> x = y [50]
          proof
            assume fld l y [51];
            assume x = a [52];
            assume fld l x [53];
            assume y = a [54];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,54,53,52,51;
          x = a ==> fld l x ==> y = a ==> x = y [55]
          proof
            assume x = a [56];
            assume fld l x [57];
            assume y = a [58];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,58,57,56;
          l y x ==> x = a ==> y = a ==> x = y [59]
          proof
            assume l y x [60];
            assume x = a [61];
            assume y = a [62];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,62,61,60;
          fld l y ==> x = a ==> y = a ==> x = y [63]
          proof
            assume fld l y [64];
            assume x = a [65];
            assume y = a [66];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,66,65,64;
          x = a ==> y = a ==> x = y [67]
          proof
            assume x = a [68];
            assume y = a [69];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,69,68;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 9 (STRIP_TAC),5,4,3,7,12,14,17,32,36,50,55,59,63,67;
        !P.
            (!x.
                 P x
                 ==> fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x) /\
            (?x. P x)
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [70]
        proof
          let P be A->bool;
          !w.
              P w
              ==> (!x. P x ==> fld l x \/ x = a)
              ==> (?x.
                       P x /\
                       (!y.
                            P y
                            ==> l x y \/ y = a /\ (fld l x \/ x = a))) [71]
          proof
            let w be A;
            assume P w [72];
            assume !x. P x ==> fld l x \/ x = a [73];
            (?x. P x /\ fld l x)
            ==> ((?x. P x /\ fld l x)
                 ==> (?x.
                          (P x /\ fld l x) /\
                          (!y. P y /\ fld l y ==> l x y)))
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [74]
            proof
              assume ?x. P x /\ fld l x [75];
              (?x. (P x /\ fld l x) /\ (!y. P y /\ fld l y ==> l x y))
              ==> (?x.
                       P x /\
                       (!y.
                            P y
                            ==> l x y \/ y = a /\ (fld l x \/ x = a))) [76]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,12,73,72,75;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,73,72,75,76;
            ~(?x. P x /\ fld l x)
            ==> ((?x. P x /\ fld l x)
                 ==> (?x.
                          (P x /\ fld l x) /\
                          (!y. P y /\ fld l y ==> l x y)))
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [77]
            proof
              assume ~(?x. P x /\ fld l x) [78];
              ~fld l w
              ==> (?x.
                       P x /\
                       (!y.
                            P y
                            ==> l x y \/ y = a /\ (fld l x \/ x = a))) [79]
              proof
                assume ~fld l w [80];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,7,12,73,72,78,80;
              ~(P w /\ fld l w)
              ==> (?x.
                       P x /\
                       (!y.
                            P y
                            ==> l x y \/ y = a /\ (fld l x \/ x = a))) [81]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,73,72,78,79;
              ?x.
                  P x /\
                  (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a)) [82] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "w:A")))
     (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),5,4,3,7,12,73,72,78,81;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,73,72,78,82;
            ((?x. P x /\ fld l x)
             ==> (?x.
                      (P x /\ fld l x) /\
                      (!y. P y /\ fld l y ==> l x y)))
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x:A. P x /\\ fld(l) x")),5,4,3,7,12,73,72,74,77;
            ((!x. P x /\ fld l x ==> fld l x) /\ (?x. P x /\ fld l x)
             ==> (?x.
                      (P x /\ fld l x) /\
                      (!y. P y /\ fld l y ==> l x y)))
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ b ==> b")]),5,4,3,7,12,73,72,83;
            ((!x. (\x. P x /\ fld l x) x ==> fld l x) /\
             (?x. (\x. P x /\ fld l x) x)
             ==> (?x.
                      (\x. P x /\ fld l x) x /\
                      (!y. (\x. P x /\ fld l x) y ==> l x y)))
            ==> (?x.
                     P x /\
                     (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [85]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,7,12,73,72,84;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. P x /\\ fld(l) x")))
  WOSET_WELL),5,4,3,7,12,73,72,85;
          (!x. P x ==> fld l x \/ x = a) /\ (?x. P x)
          ==> (?x.
                   P x /\
                   (!y. P y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "w:A")))),5,4,3,7,12,71;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FLD_SUC]),5,4,3,7,12,86;
        !s.
            (!x.
                 s x
                 ==> fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x) /\
            (?x. s x)
            ==> (?x.
                     s x /\
                     (!y. s y ==> l x y \/ y = a /\ (fld l x \/ x = a))) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "P:A->bool")),5,4,3,7,12,70;
        (!x y.
             (l x y \/ y = a /\ (fld l x \/ x = a)) /\
             (l y x \/ x = a /\ (fld l y \/ y = a))
             ==> x = y) /\
        (!s.
             (!x.
                  s x
                  ==> fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a))
                      x) /\
             (?x. s x)
             ==> (?x.
                      s x /\
                      (!y.
                           s y ==> l x y \/ y = a /\ (fld l x \/ x = a)))) [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,13,87;
        woset (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [WOSET; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]),5,4,3,7,12,88;
        !z.
            fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) z
            ==> z =
                (@y.
                     ~properly
                      (\x y. l x y \/ y = a /\ (fld l x \/ x = a))
                      y
                      z) [90]
        proof
          let z be A;
          fld l z
          ==> z =
              (@y.
                   ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                     ~(y = z))) [91]
          proof
            assume fld l z [92];
            !y.
                (\y. ~properly l y z) y =
                (\y.
                     ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                       ~(y = z)))
                y [93]
            proof
              let y be A;
              y = z
              ==> (l y z /\ ~(y = z)) =
                  ((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z)) [94]
              proof
                assume y = z [95];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,3,7,12,92,95;
              ~(y = z)
              ==> (l y z /\ ~(y = z)) =
                  ((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z)) [96]
              proof
                assume ~(y = z) [97];
                l y z ==> l y z \/ z = a /\ (fld l y \/ y = a) [98]
                proof
                  assume l y z [99];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,3,7,12,92,97,99;
                fld l y ==> z = a ==> l y z [100]
                proof
                  assume fld l y [101];
                  assume z = a [102];
                  fld l z ==> l y a [103]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,3,7,12,97,102,101;
                  l y a [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "fld(l:A->A->bool) z")),5,3,7,12,92,97,102,101,103;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,12,92,97,102,101,104;
                y = a ==> z = a ==> l y z [105]
                proof
                  assume y = a [106];
                  assume z = a [107];
                  fld l z ==> l a a [108]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,3,7,12,97,107,106;
                  l a a [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "fld(l:A->A->bool) z")),5,3,7,12,92,97,107,106,108;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,12,92,97,107,106,109;
                l y z \/ z = a /\ (fld l y \/ y = a) ==> l y z [110]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,3,7,12,92,97,100,105;
                l y z = (l y z \/ z = a /\ (fld l y \/ y = a)) [111]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),5,3,7,12,92,97,98,110;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,3,7,12,92,97,111;
              (l y z /\ ~(y = z)) =
              ((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z)) [112]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = z")),5,3,7,12,92,94,96;
              ~(l y z /\ ~(y = z)) =
              ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z)) [113]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,3,7,12,92,112;
              ~properly l y z =
              ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z)) [114]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [properly]),5,3,7,12,92,113;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),5,3,7,12,92,114;
            !x.
                (\y. ~properly l y z) x =
                (\y.
                     ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                       ~(y = z)))
                x [115]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),5,3,7,12,92,93;
            (\y. ~properly l y z) =
            (\y. ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z))) [116]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),5,3,7,12,92,115;
            (@y. ~properly l y z) =
            (@y. ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\ ~(y = z))) [117]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,3,7,12,92,116;
            z = (@y. ~properly l y z)
            ==> z =
                (@y.
                     ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                       ~(y = z))) [118]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC LAND_CONV [th])),5,3,7,12,92,117;
            (!x. fld l x ==> x = (@y. ~properly l y x))
            ==> z =
                (@y.
                     ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                       ~(y = z))) [119]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (IMP_RES_THEN MP_TAC)),5,3,7,12,92,118;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!x:A. fld l x ==> (x = (@y. ~properly l y x))")),5,4,3,7,12,92,119;
          z = a
          ==> z =
              (@y.
                   ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                     ~(y = z))) [120]
          proof
            assume z = a [121];
            !y.
                (\y. ~fld l y) y =
                (\y.
                     ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\
                       ~(y = a)))
                y [122]
            proof
              let y be A;
              y = a
              ==> fld l y = ((l y a \/ fld l y \/ y = a) /\ ~(y = a)) [123]
              proof
                assume y = a [124];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,124;
              ~(y = a)
              ==> fld l y = ((l y a \/ fld l y \/ y = a) /\ ~(y = a)) [125]
              proof
                assume ~(y = a) [126];
                fld l y ==> l y a \/ fld l y [127]
                proof
                  assume fld l y [128];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,126,128;
                l y a ==> fld l y [129]
                proof
                  assume l y a [130];
                  l y a \/ l a y [131]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,7,12,126,130;
                  ?y'. l y y' \/ l y' y [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),5,4,3,7,12,126,130,131;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),5,4,3,7,12,126,130,132;
                l y a \/ fld l y ==> fld l y [133]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,7,12,126,129;
                fld l y = (l y a \/ fld l y) [134]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (EQ_TAC),5,4,3,7,12,126,127,133;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7,12,126,134;
              fld l y = ((l y a \/ fld l y \/ y = a) /\ ~(y = a)) [135]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = a")),5,4,3,7,12,123,125;
              fld l y =
              ((l y a \/ a = a /\ (fld l y \/ y = a)) /\ ~(y = a)) [136]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,7,12,135;
              ~fld l y =
              ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\ ~(y = a)) [137]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,12,136;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,7,12,137;
            !x.
                (\y. ~fld l y) x =
                (\y.
                     ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\
                       ~(y = a)))
                x [138]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),5,4,3,7,12,122;
            (\y. ~fld l y) =
            (\y. ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\ ~(y = a))) [139]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),5,4,3,7,12,138;
            (@y. ~fld l y) =
            (@y. ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\ ~(y = a))) [140]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,7,12,139;
            a =
            (@y. ~((l y a \/ a = a /\ (fld l y \/ y = a)) /\ ~(y = a))) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SYM (ASSUME (parse_term "(@y:A. ~fld(l) y) = a"))]),5,4,3,7,12,140;
            z = a
            ==> z =
                (@y.
                     ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                       ~(y = z))) [142]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,3,7,12,141;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "z:A = a")),5,4,3,7,12,121,142;
          fld l z \/ z = a
          ==> z =
              (@y.
                   ~((l y z \/ z = a /\ (fld l y \/ y = a)) /\
                     ~(y = z))) [143]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),5,4,3,7,12,91,120;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FLD_SUC; properly]),5,4,3,7,12,143;
        !x.
            fld (\x y. l x y \/ y = a /\ (fld l x \/ x = a)) x
            ==> x =
                (@y.
                     ~properly
                      (\x y. l x y \/ y = a /\ (fld l x \/ x = a))
                      y
                      x) [144]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A")),5,4,3,7,12,90;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,7,12,89,144;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~fld(l:A->A->bool) a") ASSUME_TAC),5,4,3,7,10,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "a:A = @y. ~fld(l) y")),5,4,3,6;
  (woset l /\ (!x. fld l x ==> x = (@y. ~properly l y x))) /\
  (?x. ~fld l x)
  ==> woset
      (\x y.
           l x y \/
           y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y))) /\
      (!x.
           fld
           (\x y.
                l x y \/
                y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y)))
           x
           ==> x =
               (@y.
                    ~properly
                     (\x y.
                          l x y \/
                          y = (@y. ~fld l y) /\
                          (fld l x \/ x = (@y. ~fld l y)))
                     y
                     x)) [145]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ordinal]),145;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* The union of a set of ordinals is an ordinal.                            *)
(* ------------------------------------------------------------------------ *)

let ORDINAL_UNION = Miz3_inline.prove
 (`!P. (!l:A->A->bool. P l ==> ordinal(l))
       ==> ordinal(\x y. ?l. P l /\ l x y)`,
  ("@binding:Library/wo.ml:1118:4:ORDINAL_UNION:0", {miz|(!(P :(A->A->bool)->bool).
 (!l. P l ==> ordinal l) ==> ordinal (\x y. ?l. P l /\ l x y)) [1]
proof
  let P be (A->A->bool)->bool;
  (!l. P l ==> ordinal l) ==> ordinal (\x y. ?l. P l /\ l x y) [2]
  proof
    assume !l. P l ==> ordinal l [3];
    !x y. (?l. P l /\ l x y) /\ (?l. P l /\ l y x) ==> x = y [4]
    proof
      let x y be A;
      !m l. m y x ==> ordinal m ==> l x y ==> ordinal l ==> x = y [5]
      proof
        let m l be A->A->bool;
        assume m y x [6];
        assume ordinal m [7];
        assume l x y [8];
        assume ordinal l [9];
        m inseg l ==> x = y [10]
        proof
          assume m inseg l [11];
          m inseg l
          ==> m y x
          ==> woset m /\ (!x. fld m x ==> x = (@y. ~properly m y x))
          ==> l x y
          ==> woset l /\ (!x. fld l x ==> x = (@y. ~properly l y x))
          ==> (!l.
                   P l
                   ==> woset l /\
                       (!x. fld l x ==> x = (@y. ~properly l y x)))
          ==> (woset l ==> (!x y. l x y /\ l y x ==> x = y))
          ==> x = y [12]
          proof
            assume m inseg l [13];
            assume m y x [14];
            assume woset m /\
                   (!x. fld m x ==> x = (@y. ~properly m y x)) [15];
            assume l x y [16];
            assume woset l /\
                   (!x. fld l x ==> x = (@y. ~properly l y x)) [17];
            assume !l.
                       P l
                       ==> woset l /\
                           (!x. fld l x ==> x = (@y. ~properly l y x)) [18];
            l y x [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC INSEG_SUBSET),18,17,16,15,14,13,14;
            l x y /\ l y x [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),18,17,16,15,14,13,19;
            (!x y. l x y /\ l y x ==> x = y) ==> x = y [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),18,17,16,15,14,13,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),18,17,16,15,14,13,21;
          (woset l ==> (!x y. l x y /\ l y x ==> x = y)) ==> x = y [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ordinal])),3,9,8,7,6,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "l:A->A->bool") WOSET_ANTISYM)),3,9,8,7,6,11,22;
        l inseg m ==> x = y [23]
        proof
          assume l inseg m [24];
          l inseg m
          ==> m y x
          ==> woset m /\ (!x. fld m x ==> x = (@y. ~properly m y x))
          ==> l x y
          ==> woset l /\ (!x. fld l x ==> x = (@y. ~properly l y x))
          ==> (!l.
                   P l
                   ==> woset l /\
                       (!x. fld l x ==> x = (@y. ~properly l y x)))
          ==> (woset m ==> (!x y. m x y /\ m y x ==> x = y))
          ==> x = y [25]
          proof
            assume l inseg m [26];
            assume m y x [27];
            assume woset m /\
                   (!x. fld m x ==> x = (@y. ~properly m y x)) [28];
            assume l x y [29];
            assume woset l /\
                   (!x. fld l x ==> x = (@y. ~properly l y x)) [30];
            assume !l.
                       P l
                       ==> woset l /\
                           (!x. fld l x ==> x = (@y. ~properly l y x)) [31];
            m x y [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC INSEG_SUBSET),31,30,29,28,27,26,29;
            m x y /\ m y x [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),31,30,29,28,27,26,32;
            (!x y. m x y /\ m y x ==> x = y) ==> x = y [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),31,30,29,28,27,26,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),31,30,29,28,27,26,34;
          (woset m ==> (!x y. m x y /\ m y x ==> x = y)) ==> x = y [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ordinal])),3,9,8,7,6,24,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "m:A->A->bool") WOSET_ANTISYM)),3,9,8,7,6,24,35;
        m inseg l \/ l inseg m ==> x = y [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),3,9,8,7,6,10,23;
        (ordinal l /\ ordinal m ==> m inseg l \/ l inseg m) ==> x = y [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,9,8,7,6,36;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "l:A->A->bool"; parse_term "m:A->A->bool"]
     ORDINAL_CHAINED)),3,9,8,7,6,37;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "l:A->A->bool")
        (CONJUNCTS_THEN2 (ANTE_RES_THEN ASSUME_TAC) ASSUME_TAC))
     (X_CHOOSE_THEN (parse_term "m:A->A->bool")
        (CONJUNCTS_THEN2 (ANTE_RES_THEN ASSUME_TAC) ASSUME_TAC)))),3,5;
    !Q.
    (!x. Q x ==> fld (\x y. ?l. P l /\ l x y) x) /\ (?x. Q x)
    ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [38]
    proof
      let Q be A->bool;
      !a.
          Q a
          ==> (!x. Q x ==> (?l. P l /\ fld l x))
          ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [39]
      proof
        let a be A;
        assume Q a [40];
        assume !x. Q x ==> (?l. P l /\ fld l x) [41];
        !l.
            fld l a
            ==> P l
            ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [42]
        proof
          let l be A->A->bool;
          assume fld l a [43];
          assume P l [44];
          ordinal l ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [45]
          proof
            assume ordinal l [46];
            woset l ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [47]
            proof
              assume woset l [48];
              fld l a /\ Q a [49]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,41,40,44,43,46,48;
              ?x. fld l x /\ Q x [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "a:A")),3,41,40,44,43,46,48,49;
              !b.
                  (!y. fld l y /\ Q y ==> l b y)
                  ==> Q b
                  ==> fld l b
                  ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [51]
              proof
                let b be A;
                assume !y. fld l y /\ Q y ==> l b y [52];
                assume Q b [53];
                assume fld l b [54];
                !x. Q x ==> (?l. P l /\ l b x) [55]
                proof
                  let x be A;
                  Q x ==> (?l. P l /\ l b x) [56]
                  proof
                    assume Q x [57];
                    !m. fld m x ==> P m ==> (?l. P l /\ l b x) [58]
                    proof
                      let m be A->A->bool;
                      assume fld m x [59];
                      assume P m [60];
                      ordinal m ==> (?l. P l /\ l b x) [61]
                      proof
                        assume ordinal m [62];
                        m inseg l ==> (?l. P l /\ l b x) [63]
                        proof
                          assume m inseg l [64];
                          fld l x [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC INSEG_SUBSET_FLD),3,41,40,44,43,46,48,54,53,52,57,60,59,62,64,59;
                          fld l x /\ Q x [66]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,64,65;
                          l b x [67]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,41,40,44,43,46,48,54,53,52,57,60,59,62,64,66;
                          P l /\ l b x [68]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,64,67;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "l:A->A->bool")),3,41,40,44,43,46,48,54,53,52,57,60,59,62,64,68;
                        l inseg m ==> (?l. P l /\ l b x) [69]
                        proof
                          assume l inseg m [70];
                          m x b = l x b ==> m b x [71]
                          proof
                            assume m x b = l x b [72];
                            fld m b ==> m b x [73]
                            proof
                              assume fld m b [74];
                              m b x ==> m b x [75]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74;
                              l x b ==> m b x [76]
                              proof
                                assume l x b [77];
                                l x b \/ l b x [78]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,77;
                                ?y. l x y \/ l y x [79]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:A")),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,77,78;
                                fld l x /\ Q x [80]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,77,79;
                                l b x [81]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,77,80;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC INSEG_SUBSET),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,77,81;
                              m b x \/ l x b ==> m b x [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,75,76;
                              (fld m b /\ fld m x ==> m b x \/ m x b)
                              ==> m b x [83]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,82;
                              woset m ==> m b x [84]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [parse_term "b:A"; parse_term "x:A"]))
     (MATCH_MP WOSET_TOTAL))),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,83;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (CONJUNCT1
     (REWRITE_RULE [ordinal] (ASSUME (parse_term "ordinal(m:A->A->bool)"))))),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,74,84;
                            (fld l b ==> fld m b) ==> m b x [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,73;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN ((o) MP_TAC (SPEC (parse_term "b:A"))) INSEG_SUBSET_FLD),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,72,85;
                          l x b = m x b ==> m b x [86]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,71;
                          l x b = (m x b /\ fld l b) ==> m b x [87]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,86;
                          m b x [88]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "b:A"]))
     (REWRITE_RULE [inseg]))),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,87;
                          P m /\ m b x [89]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,88;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:A->A->bool")),3,41,40,44,43,46,48,54,53,52,57,60,59,62,70,89;
                        m inseg l \/ l inseg m ==> (?l. P l /\ l b x) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),3,41,40,44,43,46,48,54,53,52,57,60,59,62,63,69;
                        (ordinal l /\ ordinal m
                         ==> m inseg l \/ l inseg m)
                        ==> (?l. P l /\ l b x) [91]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [UNIONS_PRED]),3,41,40,44,43,46,48,54,53,52,57,60,59,62,90;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "l:A->A->bool"; parse_term "m:A->A->bool"]
     ORDINAL_CHAINED)),3,41,40,44,43,46,48,54,53,52,57,60,59,62,91;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ANTE_RES_THEN ASSUME_TAC (ASSUME (parse_term "(P:(A->A->bool)->bool) m"))),3,41,40,44,43,46,48,54,53,52,57,60,59,61;
                    (?l. P l /\ fld l x) ==> (?l. P l /\ l b x) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:A->A->bool") STRIP_ASSUME_TAC)),3,41,40,44,43,46,48,54,53,52,57,58;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ANTE_RES_THEN MP_TAC (ASSUME (parse_term "(Q:A->bool) x"))),3,41,40,44,43,46,48,54,53,52,57,92;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,41,40,44,43,46,48,54,53,52,56;
                !y. Q y ==> (?l. P l /\ l b y) [93]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "x:A")),3,41,40,44,43,46,48,54,53,52,55;
                Q b /\ (!y. Q y ==> (?l. P l /\ l b y)) [94]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,41,40,44,43,46,48,54,53,52,93;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:A")),3,41,40,44,43,46,48,54,53,52,94;
              (?x. (fld l x /\ Q x) /\ (!y. fld l y /\ Q y ==> l x y))
              ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [95]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),3,41,40,44,43,46,48,51;
              ((?x. fld l x /\ Q x)
               ==> (?x.
                        (fld l x /\ Q x) /\
                        (!y. fld l y /\ Q y ==> l x y)))
              ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [96] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?x:A. fld(l) x /\\ Q x")
  (fun th -> REWRITE_TAC [th])),3,41,40,44,43,46,48,50,95;
              ((!x. fld l x /\ Q x ==> fld l x) /\ (?x. fld l x /\ Q x)
               ==> (?x.
                        (fld l x /\ Q x) /\
                        (!y. fld l y /\ Q y ==> l x y)))
              ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [97]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "a /\\ b ==> a")]),3,41,40,44,43,46,48,96;
              ((!x. (\x. fld l x /\ Q x) x ==> fld l x) /\
               (?x. (\x. fld l x /\ Q x) x)
               ==> (?x.
                        (\x. fld l x /\ Q x) x /\
                        (!y. (\x. fld l x /\ Q x) y ==> l x y)))
              ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [98]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),3,41,40,44,43,46,48,97;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. fld(l) x /\\ Q x")))
  WOSET_WELL),3,41,40,44,43,46,48,98;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (CONJUNCT1
     (REWRITE_RULE [ordinal] (ASSUME (parse_term "ordinal(l:A->A->bool)"))))),3,41,40,44,43,46,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (IMP_RES_THEN ASSUME_TAC
  (ASSUME (parse_term "!l:A->A->bool. P l ==> ordinal l"))),3,41,40,44,43,45;
        (!x. Q x ==> (?l. P l /\ fld l x))
        ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [99]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (IMP_RES_THEN (X_CHOOSE_THEN (parse_term "l:A->A->bool") STRIP_ASSUME_TAC))),3,41,40,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "!x:A. Q x ==> (?l. P l /\\ fld l x)"))),3,41,40,99;
      (!x. Q x ==> (?l. P l /\ fld l x)) /\ (?x. Q x)
      ==> (?x. Q x /\ (!y. Q y ==> (?l. P l /\ l x y))) [100]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC (parse_term "a:A")))),3,39;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNION_FLD]),3,100;
    !s.
    (!x. s x ==> fld (\x y. ?l. P l /\ l x y) x) /\ (?x. s x)
    ==> (?x. s x /\ (!y. s y ==> (?l. P l /\ l x y))) [101]
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "Q:A->bool")),3,38;
    !x.
    fld (\x y. ?l. P l /\ l x y) x
    ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [102]
    proof
      let x be A;
      !l.
          fld l x
          ==> P l
          ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [103]
      proof
        let l be A->A->bool;
        assume fld l x [104];
        assume P l [105];
        woset l
        ==> (fld l x ==> x = (@y. ~properly l y x))
        ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [106]
        proof
          assume woset l [107];
          !y.
              (\y. ~properly l y x) y =
              (\y. ~properly (\x y. ?l. P l /\ l x y) y x) y [108]
          proof
            let y be A;
            y = x
            ==> properly l y x = properly (\x y. ?l. P l /\ l x y) y x [109]
            proof
              assume y = x [110];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [properly; UNIONS_PRED]),3,105,104,107,110;
            ~(y = x)
            ==> properly l y x = properly (\x y. ?l. P l /\ l x y) y x [111]
            proof
              assume ~(y = x) [112];
              l y x ==> (?l. P l /\ l y x) [113]
              proof
                assume l y x [114];
                P l /\ l y x [115]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,105,104,107,112,114;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "l:A->A->bool")),3,105,104,107,112,114,115;
              (?l. P l /\ l y x) ==> l y x [116]
              proof
                assume ?l. P l /\ l y x [117];
                !m. m y x ==> P m ==> l y x [118]
                proof
                  let m be A->A->bool;
                  assume m y x [119];
                  assume P m [120];
                  ordinal l [121]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,105,104,107,112,117,120,119,105;
                  ordinal m [122]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),3,105,104,107,112,117,120,119,120;
                  ordinal l /\ ordinal m [123]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,105,104,107,112,117,120,119,121,122;
                  m inseg l ==> l y x [124]
                  proof
                    assume m inseg l [125];
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC INSEG_SUBSET),3,105,104,107,112,117,120,119,125,119;
                  l inseg m ==> l y x [126]
                  proof
                    assume l inseg m [127];
                    (!x y. l x y = (m x y /\ fld l y)) ==> l y x [128]
                    proof
                      assume !x y. l x y = (m x y /\ fld l y) [129];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,105,104,107,112,117,120,119,129;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [inseg])),3,105,104,107,112,117,120,119,127,128;
                  ordinal l /\ ordinal m ==> l y x [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN ((o) DISJ_CASES_TAC (MATCH_MP ORDINAL_CHAINED))),3,105,104,107,112,117,120,119,124,126;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "ordinal(l:A->A->bool) /\\ ordinal(m:A->A->bool)")
  MP_TAC),3,105,104,107,112,117,120,119,123,130;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (X_CHOOSE_THEN (parse_term "m:A->A->bool") STRIP_ASSUME_TAC)),3,105,104,107,112,117,118;
              l y x = (?l. P l /\ l y x) [131]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),3,105,104,107,112,113,116;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [properly; UNIONS_PRED]),3,105,104,107,112,131;
            properly l y x = properly (\x y. ?l. P l /\ l x y) y x [132]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = x")),3,105,104,107,109,111;
            ~properly l y x = ~properly (\x y. ?l. P l /\ l x y) y x [133]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),3,105,104,107,132;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (BETA_TAC)),3,105,104,107,133;
          !x'.
              (\y. ~properly l y x) x' =
              (\y. ~properly (\x y. ?l. P l /\ l x y) y x) x' [134]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A"))),3,105,104,107,108;
          (\y. ~properly l y x) =
          (\y. ~properly (\x y. ?l. P l /\ l x y) y x) [135]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),3,105,104,107,134;
          (x = (@y. ~properly l y x)) =
          x =
          (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [136]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT AP_TERM_TAC),3,105,104,107,135;
          x = (@y. ~properly l y x)
          ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [137]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),3,105,104,107,136;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,105,104,107,137;
        woset l /\ (!x. fld l x ==> x = (@y. ~properly l y x))
        ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [138]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 ASSUME_TAC ((o) MP_TAC (SPEC (parse_term "x:A"))))),3,105,104,106;
        ordinal l ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [139]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ordinal]),3,105,104,138;
        (!l. P l ==> ordinal l)
        ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [140]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (IMP_RES_THEN MP_TAC)),3,105,104,139;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "!l:A->A->bool. P l ==> ordinal l"))),3,105,104,140;
      (?l. P l /\ fld l x)
      ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x) [141]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "l:A->A->bool") STRIP_ASSUME_TAC)),3,103;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [UNION_FLD]),3,141;
    ((!x y. (?l. P l /\ l x y) /\ (?l. P l /\ l y x) ==> x = y) /\
    (!s.
    (!x. s x ==> fld (\x y. ?l. P l /\ l x y) x) /\ (?x. s x)
    ==> (?x. s x /\ (!y. s y ==> (?l. P l /\ l x y))))) /\
    (!x.
    fld (\x y. ?l. P l /\ l x y) x
    ==> x = (@y. ~properly (\x y. ?l. P l /\ l x y) y x)) [142]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT CONJ_TAC),3,4,101,102;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ordinal; WOSET; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]),3,142;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Consequently, every type can be wellordered (and by an ordinal).         *)
(* ------------------------------------------------------------------------ *)

let ORDINAL_UNION_LEMMA = Miz3_inline.prove
 (`!(l:A->A->bool) x.
      ordinal l ==> fld(l) x ==> fld(\a b. ?l. ordinal l /\ l a b) x`,
  ("@binding:Library/wo.ml:1199:4:ORDINAL_UNION_LEMMA:0", {miz|!(l:A->A->bool) x. (ordinal l ==> fld l x ==> fld (\a b. exists l. ordinal l /\ l a b) x)
proof
  let l be A->A->bool;
  let x be A;
  assume ordinal l [hyp];
  assume fld l x [hyp2];
  exists l. ordinal l /\ fld l x [sufficient] by (EXISTS_TAC `l:A->A->bool` THEN ASM_REWRITE_TAC []), hyp, hyp2;
qed by REWRITE_TAC [UNION_FLD], sufficient;
|miz}));;

let ORDINAL_UP = Miz3_inline.prove
 (`!l:A->A->bool. ordinal(l) ==> (!x. fld(l) x) \/
                          (?m x. ordinal(m) /\ fld(m) x /\ ~fld(l) x)`,
  ("@binding:Library/wo.ml:1205:4:ORDINAL_UP:0", {miz|!(l:A->A->bool). (ordinal l
==> (forall x. fld l x) \/
    (exists m x. ordinal m /\ fld m x /\ ~fld l x))
proof
  let l be A->A->bool;
  assume ordinal l [hyp];
  (exists x. ~fld l x) ==> (exists m x. ordinal m /\ fld m x /\ ~fld l x) [sufficient2]
  proof
    assume exists x. ~fld l x [hyp2];
    ordinal
    (\x y. l x y \/ y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y)))
    ==> (exists m x. ordinal m /\ fld m x /\ ~fld l x) [sufficient4]
    proof
      assume ordinal
      (\x y. l x y \/ y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y))) [hyp3];
      ~fld l (@y. ~fld l y) [sufficient6] by (CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3;
      ordinal
      (\x y. l x y \/ y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y))) /\
      fld
      (\x y. l x y \/ y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y)))
      (@y. ~fld l y) /\
      ~fld l (@y. ~fld l y) [sufficient5] by ASM_REWRITE_TAC [FLD_SUC], hyp, hyp2, hyp3, sufficient6;
    qed by MAP_EVERY EXISTS_TAC
      [`\x y. l x y \/ (y = @y:A. ~fld l y) /\ (fld(l) x \/ (x = @y. ~fld l y))`;
      `@y. ~fld(l:A->A->bool) y`], hyp, hyp2, hyp3, sufficient5;
    (ordinal l /\ (exists x. ~fld l x)
     ==> ordinal
         (\x y.
              l x y \/
              y = (@y. ~fld l y) /\ (fld l x \/ x = (@y. ~fld l y))))
    ==> (exists m x. ordinal m /\ fld m x /\ ~fld l x) [sufficient3] by ASM_REWRITE_TAC [], hyp, hyp2, sufficient4;
  qed by MP_TAC (SPEC `l:A->A->bool` ORDINAL_SUC), hyp, hyp2, sufficient3;
  ~(forall x. fld l x) ==> (exists m x. ordinal m /\ fld m x /\ ~fld l x) [sufficient] by GEN_REWRITE_TAC LAND_CONV [NOT_FORALL_THM], hyp, sufficient2;
qed by REWRITE_TAC [TAUT `a \/ b <=> ~a ==> b`], sufficient;
|miz}));;

let WO_ORDINAL = Miz3_inline.prove
 (`?l:A->A->bool. ordinal(l) /\ !x. fld(l) x`,
  ("@binding:Library/wo.ml:1218:4:WO_ORDINAL:0", {miz|(?(l :A->A->bool). ordinal l /\ (!x. fld l x)) [1]
proof
  (!(l :A->A->bool). ordinal l ==> ordinal l) [2] by REWRITE_TAC [];
  ordinal (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ORDINAL_UNION),2;
  (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x)
  ==> (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x) [4]
  proof
    assume !x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x [5];
  qed by ACCEPT_TAC,5;
  (?m (x :A).
       ordinal m /\
       fld m (x :A) /\
       ~fld (\a b. ?l. ordinal l /\ l a b) (x :A))
  ==> (!(x :A). fld (\a b. ?l. ordinal l /\ l a b) x) [6]
  proof
    assume (?(m :A->A->bool).
            ?x.
                ordinal m /\
                fld m x /\
                ~fld (\a b. ?l. ordinal l /\ l a b) x) [7];
    !x m.
    ~fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x
    ==> fld m x
    ==> ordinal m
    ==> (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x) [8]
    proof
      let x be A;
      let m be A->A->bool;
      assume ~fld (\a b. ?l. ordinal l /\ l a b) x [9];
      assume fld m x [10];
      assume ordinal m [11];
      fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x
      ==> (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),11,10,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (IMP_RES_THEN (IMP_RES_THEN MP_TAC) ORDINAL_UNION_LEMMA),11,10,9,12;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM
  (X_CHOOSE_THEN (parse_term "m:A->A->bool")
     (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC))),7,8;
  ordinal (\a b. (?(l :A->A->bool). ordinal l /\ l a b))
  ==> (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x) [13]
    by MIZ3_HOL_BRANCHES [] 2 (DISCH_THEN ((o) DISJ_CASES_TAC (MATCH_MP ORDINAL_UP))),4,6;
  ordinal (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) /\
  (ordinal (\a b. (?(l :A->A->bool). ordinal l /\ l a b))
   ==> (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x)) [14]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),3,13;
  ordinal (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) /\
  (!x. fld (\a b. (?(l :A->A->bool). ordinal l /\ l a b)) x) [15]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\a b:A. ?l. ordinal l /\\ l a b")),15;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* At least -- every set can be wellordered.                                *)
(* ------------------------------------------------------------------------ *)

let FLD_RESTRICT = Miz3_inline.prove
 (`!l. woset l ==>
       !P. fld(\x y:A. P x /\ P y /\ l x y) x <=> P x /\ fld(l) x`,
  ("@binding:Library/wo.ml:1233:4:FLD_RESTRICT:0", {miz|parameter x be A;
!l. (woset l
==> (forall P. fld (\x y. P x /\ P y /\ l x y) x <=> P x /\ fld l x))
proof
  let l be A->A->bool;
  assume woset l [hyp];
  let P be A->bool;
  (exists y. P x /\ P y /\ l x y \/ P y /\ P x /\ l y x)
  ==> P x /\ (exists y. l x y \/ l y x) [forward]
  proof
    now [first]
      let y be A;
      assume P x [hyp2];
      assume P y [hyp3];
      assume l x y [hyp4];
      thus P x /\ (exists y. l x y \/ l y x) by (ASM_REWRITE_TAC [] THEN TRY
        (then_ (then_ (EXISTS_TAC `y:A`) (ASM_REWRITE_TAC [])) NO_TAC)), hyp, hyp2, hyp3, hyp4;
    end;
    now [second]
      let y be A;
      assume P y [hyp5];
      assume P x [hyp6];
      assume l y x [hyp7];
      thus P x /\ (exists y. l x y \/ l y x) by (ASM_REWRITE_TAC [] THEN TRY
        (then_ (then_ (EXISTS_TAC `y:A`) (ASM_REWRITE_TAC [])) NO_TAC)), hyp, hyp5, hyp6, hyp7;
    end;
  qed by STRIP_TAC, hyp, first, second;
  P x /\ (exists y. l x y \/ l y x)
  ==> (exists y. P x /\ P y /\ l x y \/ P y /\ P x /\ l y x) [backward]
  proof
    now [first2]
      let y be A;
      assume P x [hyp8];
      assume l x y [hyp9];
      thus exists y. P x /\ P y /\ l x y \/ P y /\ P x /\ l y x
      proof
        exists y. P y /\ l x y \/ P y /\ l y x [sufficient2]
        proof
          take x;
          exists y. l x y \/ l y x [sufficient5] by (EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC []), hyp, hyp8, hyp9;
          fld l x [sufficient4] by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient5;
          l x x [sufficient3] by IMP_RES_THEN MATCH_MP_TAC WOSET_REFL, hyp, hyp8, hyp9, sufficient4;
        qed by ASM_REWRITE_TAC [], hyp, hyp8, hyp9, sufficient3;
      qed by ASM_REWRITE_TAC [], hyp, hyp8, hyp9, sufficient2;
    end;
    now [second2]
      let y be A;
      assume P x [hyp10];
      assume l y x [hyp11];
      thus exists y. P x /\ P y /\ l x y \/ P y /\ P x /\ l y x
      proof
        exists y. P y /\ l x y \/ P y /\ l y x [sufficient6]
        proof
          take x;
          exists y. l x y \/ l y x [sufficient9] by (EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC []), hyp, hyp10, hyp11;
          fld l x [sufficient8] by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient9;
          l x x [sufficient7] by IMP_RES_THEN MATCH_MP_TAC WOSET_REFL, hyp, hyp10, hyp11, sufficient8;
        qed by ASM_REWRITE_TAC [], hyp, hyp10, hyp11, sufficient7;
      qed by ASM_REWRITE_TAC [], hyp, hyp10, hyp11, sufficient6;
    end;
  qed by STRIP_TAC, hyp, first2, second2;
  (exists y. P x /\ P y /\ l x y \/ P y /\ P x /\ l y x) <=>
  P x /\ (exists y. l x y \/ l y x) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient;
|miz}));;

let WO = Miz3_inline.prove
 (`!P. ?l:A->A->bool. woset l /\ (fld(l) = P)`,
  ("@binding:Library/wo.ml:1244:4:WO:0", {miz|!(P:A->bool). (exists l. woset l /\ fld l = P)
proof
  let P be A->bool;
  now [sufficient]
    let l be A->A->bool;
    assume woset l [hyp];
    assume forall x. fld l x ==> x = (@y. ~properly l y x) [hyp2];
    assume forall x. fld l x [hyp3];
    thus exists l. woset l /\ fld l = P
    proof
      take \x y. P x /\ P y /\ l x y;
      (forall x y. (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x ==> x = y) /\
      (forall s.
           (forall x. s x ==> P x) /\ (exists x. s x)
           ==> (exists x. s x /\ (forall y. s y ==> P x /\ P y /\ l x y))) [sufficient5]
      proof
        thus forall x y. (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x ==> x = y
        proof
          let x y be A;
          assume (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x [hyp8];
        qed by (FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP WOSET_ANTISYM)) THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp8;
        thus forall s.
            (forall x. s x ==> P x) /\ (exists x. s x)
            ==> (exists x. s x /\ (forall y. s y ==> P x /\ P y /\ l x y))
        proof
          now [sufficient6]
            let Q be A->bool;
            thus (forall x. Q x ==> P x) /\ (exists x. Q x)
            ==> (exists x. Q x /\ (forall y. Q y ==> P x /\ P y /\ l x y))
            proof
              assume (forall x. Q x ==> P x) /\ (exists x. Q x) [hyp4];
              forall x. Q x ==> P x [part] by MESON_TAC, hyp4;
              exists x. Q x [part2] by MESON_TAC, hyp4;
              forall s.
                  (forall x. s x ==> fld l x) /\ (exists x. s x)
                  ==> (exists x. s x /\ (forall y. s y ==> l x y)) [fact] by MATCH_MP WOSET_WELL, hyp;
              now [sufficient10]
                let y be A;
                assume Q y [hyp5];
                assume forall y'. Q y' ==> l y y' [hyp6];
                thus exists x. Q x /\ (forall y. Q y ==> P x /\ P y /\ l x y)
                proof
                  take y;
                  forall y'. Q y' ==> P y /\ P y' /\ l y y' [sufficient11]
                  proof
                    let y' be A;
                    assume Q y' [hyp7];
                    P y [branch] by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3, part, part2, hyp5, hyp6, hyp7;
                    P y' [branch2] by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3, part, part2, hyp5, hyp6, hyp7;
                    l y y' [branch3] by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3, part, part2, hyp5, hyp6, hyp7;
                  qed by REPEAT CONJ_TAC, hyp, hyp2, hyp3, part, part2, hyp5, hyp6, hyp7, branch, branch2, branch3;
                qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, part, part2, hyp5, hyp6, sufficient11;
              end;
              (exists x. Q x /\ (forall y. Q y ==> l x y))
              ==> (exists x. Q x /\ (forall y. Q y ==> P x /\ P y /\ l x y)) [sufficient9] by DISCH_THEN (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC), hyp, hyp2, hyp3, part, part2, sufficient10;
              ((forall x. Q x ==> fld l x) /\ (exists x. Q x)
               ==> (exists x. Q x /\ (forall y. Q y ==> l x y)))
              ==> (exists x. Q x /\ (forall y. Q y ==> P x /\ P y /\ l x y)) [sufficient8] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, part, part2, sufficient9;
              (forall s.
                   (forall x. s x ==> fld l x) /\ (exists x. s x)
                   ==> (exists x. s x /\ (forall y. s y ==> l x y)))
              ==> (exists x. Q x /\ (forall y. Q y ==> P x /\ P y /\ l x y)) [sufficient7] by DISCH_THEN ((o) MP_TAC (SPEC `Q:A->bool`)), hyp, hyp2, hyp3, part, part2, sufficient8;
            qed by MATCH_MP_TAC, sufficient7, fact;
          end;
        qed by X_GEN_TAC `Q:A->bool`, hyp, hyp2, hyp3, sufficient6;
      end;
      ((forall x y. (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x ==> x = y) /\
       (forall s.
            (forall x. s x ==> P x /\ fld l x) /\ (exists x. s x)
            ==> (exists x. s x /\ (forall y. s y ==> P x /\ P y /\ l x y)))) /\
      (forall x. P x /\ fld l x <=> P x) [sufficient4] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient5;
      ((forall x y. (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x ==> x = y) /\
       (forall s.
            (forall x. s x ==> fld (\x y. P x /\ P y /\ l x y) x) /\
            (exists x. s x)
            ==> (exists x. s x /\ (forall y. s y ==> P x /\ P y /\ l x y)))) /\
      (forall x. fld (\x y. P x /\ P y /\ l x y) x <=> P x) [sufficient3] by FIRST_ASSUM (fun th -> REWRITE_TAC [MATCH_MP FLD_RESTRICT th]), hyp, hyp2, hyp3, sufficient4;
      ((forall x y. (P x /\ P y /\ l x y) /\ P y /\ P x /\ l y x ==> x = y) /\
       (forall s.
            (forall x. s x ==> fld (\x y. P x /\ P y /\ l x y) x) /\
            (exists x. s x)
            ==> (exists x. s x /\ (forall y. s y ==> P x /\ P y /\ l x y)))) /\
      fld (\x y. P x /\ P y /\ l x y) = P [sufficient2] by GEN_REWRITE_TAC RAND_CONV [FUN_EQ_THM], hyp, hyp2, hyp3, sufficient3;
    qed by REWRITE_TAC [WOSET; SUBSET; GSYM MEMBER_NOT_EMPTY; IN], sufficient2;
  end;
qed by X_CHOOSE_THEN `l:A->A->bool` STRIP_ASSUME_TAC
  (REWRITE_RULE [ordinal] WO_ORDINAL), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Moreover, the ordinals themselves are wellordered by "inseg".             *)
(* ------------------------------------------------------------------------- *)

let WF_INSEG_WOSET = Miz3_inline.prove
 (`WF(\(x:A->A->bool) y. woset x /\ woset y /\ x inseg y /\ ~(x = y))`,
  ("@binding:Library/wo.ml:1268:4:WF_INSEG_WOSET:0", {miz|WF (\(x :A->A->bool). \y. woset x /\ woset y /\ x inseg y /\ ~(x = y)) [1]
proof
  (!(P :(A->A->bool)->bool).
   (?x. P x)
   ==> (?x.
            P x /\
            (!y. woset y /\ woset x /\ y inseg x /\ ~(y = x) ==> ~P y))) [2]
  proof
    let P be (A->A->bool)->bool;
    (?x. P x)
    ==> (?x. P x /\ (!y. woset y /\ woset x /\ y inseg x /\ ~(y = x) ==> ~P y)) [3]
    proof
      assume ?x. P x [4];
      (!x.
           P x
           ==> (?y.
                    (woset y /\ woset x /\ y inseg x /\ ~(y = x)) /\
                    P y))
      ==> F [5]
      proof
        assume !x.
                   P x
                   ==> (?y.
                            (woset y /\
                             woset x /\
                             y inseg x /\
                             ~(y = x)) /\
                            P y) [6];
        !x. P x ==> woset x [7]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,6;
        (!x. P x ==> woset x) ==> F [8]
        proof
          assume !x. P x ==> woset x [9];
          !y. ?a z. P y ==> P z /\ fld y a /\ linseg y a = z [10]
          proof
            let y be A->A->bool;
            P y ==> (?a z. P y ==> P z /\ fld y a /\ linseg y a = z) [11]
            proof
              assume P y [12];
              (?y'.
                   (woset y' /\ woset y /\ y' inseg y /\ ~(y' = y)) /\
                   P y')
              ==> woset y
              ==> (?a z. P z /\ fld y a /\ linseg y a = z) [13]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [INSEG_LINSEG]),4,12;
              (P y
               ==> (?y'.
                        (woset y' /\
                         woset y /\
                         y' inseg y /\
                         ~(y' = y)) /\
                        P y'))
              ==> (P y ==> woset y)
              ==> (?a z. P z /\ fld y a /\ linseg y a = z) [14]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,12,13;
              ?a z. P z /\ fld y a /\ linseg y a = z [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "y:A->A->bool"))))),4,6,9,12,14;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,12,15;
            ~P y ==> (?a z. P y ==> P z /\ fld y a /\ linseg y a = z) [16]
            proof
              assume ~P y [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,9,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(P:(A->A->bool)->bool) y")),4,6,9,11,16;
          !a l.
              ~(!y.
                    P y
                    ==> P (l y) /\ fld y (a y) /\ linseg y (a y) = l y) [18]
          proof
            let a be (A->A->bool)->A;
            let l be (A->A->bool)->A->A->bool;
            (!y.
                 P y ==> P (l y) /\ fld y (a y) /\ linseg y (a y) = l y)
            ==> F [19]
            proof
              assume !y.
                         P y
                         ==> P (l y) /\
                             fld y (a y) /\
                             linseg y (a y) = l y [20];
              !z. P z ==> F [21]
              proof
                let z be A->A->bool;
                assume P z [22];
                woset z [23]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),6,9,20,22;
                (!x y. fld z x /\ fld z y ==> z x y \/ z y x)
                ==> (!x y. z x y /\ z y x ==> x = y)
                ==> (!x y z'. z x y /\ z y z' ==> z x z')
                ==> (!x. fld z x ==> z x x)
                ==> (!s.
                         (!x. s x ==> fld z x) /\ (?x. s x)
                         ==> (?x. s x /\ (!y. s y ==> z x y)))
                ==> F [24]
                proof
                  assume !x y. fld z x /\ fld z y ==> z x y \/ z y x [25];
                  assume !x y. z x y /\ z y x ==> x = y [26];
                  assume !x y z'. z x y /\ z y z' ==> z x z' [27];
                  assume !x. fld z x ==> z x x [28];
                  !x. P x ==> x inseg z ==> fld z (a x) [29]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INSEG_SUBSET_FLD]),6,9,20,22,28,27,26,25;
                  ?x. P x /\ x inseg z [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [INSEG_REFL]),6,9,20,22,28,27,26,25;
                  !w.
                      P w /\
                      w inseg z /\
                      (!x'. P x' ==> x' inseg z ==> z (a w) (a x'))
                      ==> F [31]
                  proof
                    let w be A->A->bool;
                    w inseg z
                    ==> P w
                    ==> (!x'. P x' ==> x' inseg z ==> z (a w) (a x'))
                    ==> F [32]
                    proof
                      assume w inseg z [33];
                      assume P w [34];
                      l w inseg z [35]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LINSEG_INSEG; INSEG_TRANS]),6,9,20,22,28,27,26,25,34,33;
                      z (a w) (a (l w)) ==> F [36]
                      proof
                        assume z (a w) (a (l w)) [37];
                        linseg (l w) (a (l w)) = l (l w)
                        ==> fld (l w) (a (l w))
                        ==> P (l (l w))
                        ==> linseg w (a w) = l w
                        ==> fld w (a w)
                        ==> P (l w)
                        ==> F [38]
                        proof
                          assume linseg (l w) (a (l w)) = l (l w) [39];
                          assume fld (l w) (a (l w)) [40];
                          assume P (l (l w)) [41];
                          assume linseg w (a w) = l w [42];
                          assume fld w (a w) [43];
                          assume P (l w) [44];
                          w (a (l w)) (a w) ==> ~(a (l w) = a w) ==> F [45]
                          proof
                            assume w (a (l w)) (a w) [46];
                            w (a (l w)) (a w)
                            ==> linseg (l w) (a (l w)) = l (l w)
                            ==> P (l (l w))
                            ==> fld w (a w)
                            ==> P (l w)
                            ==> z (a w) (a (l w))
                            ==> (!x y. w x y = (z x y /\ fld w y))
                            ==> P w
                            ==> (!x y.
                                     fld z x /\ fld z y
                                     ==> z x y \/ z y x)
                            ==> (!x y z'. z x y /\ z y z' ==> z x z')
                            ==> (!x. fld z x ==> z x x)
                            ==> P z
                            ==> (!x. P x ==> woset x)
                            ==> (!x.
                                     P x
                                     ==> (?y.
                                              (woset y /\
                                               woset x /\
                                               (!x' y'.
                                                    y x' y' =
                                                    (x x' y' /\
                                                     fld y y')) /\
                                               ~(y = x)) /\
                                              P y))
                            ==> z (a (l w)) (a w) /\ z (a w) (a (l w)) [47]
                            proof
                              assume w (a (l w)) (a w) [48];
                              assume linseg (l w) (a (l w)) = l (l w) [49];
                              assume P (l (l w)) [50];
                              assume fld w (a w) [51];
                              assume P (l w) [52];
                              assume z (a w) (a (l w)) [53];
                              assume !x y. w x y = (z x y /\ fld w y) [54];
                              assume P w [55];
                              assume !x y.
                                         fld z x /\ fld z y
                                         ==> z x y \/ z y x [56];
                              assume !x y z'.
                                         z x y /\ z y z' ==> z x z' [57];
                              assume !x. fld z x ==> z x x [58];
                              assume P z [59];
                              assume !x. P x ==> woset x [60];
                              assume !x.
                                         P x
                                         ==> (?y.
                                                  (woset y /\
                                                   woset x /\
                                                   (!x' y'.
                                                        y x' y' =
                                                        (x x' y' /\
                                                         fld y y')) /\
                                                   ~(y = x)) /\
                                                  P y) [61];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),61,60,59,58,57,56,55,54,53,52,51,50,49,48;
                            z (a (l w)) (a w) /\ z (a w) (a (l w)) [62]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [inseg])),6,9,22,28,27,25,34,33,37,44,43,41,39,46,47;
                            a (l w) = a w [63]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),6,9,22,28,27,26,25,34,33,37,44,43,41,39,46,62;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,9,22,28,27,26,25,34,33,37,44,43,41,39,46,63;
                          ~(w (a (l w)) (a w) /\ ~(a (l w) = a w)) [64]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,9,22,28,27,26,25,34,33,37,44,43,41,39,45;
                          fld (linseg w (a w)) (a (l w)) ==> F [65]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LINSEG_FLD; properly]),6,9,22,28,27,26,25,34,33,37,44,43,41,39,64;
                          fld (l w) (a (l w)) ==> F [66]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [SYM th])),6,9,22,28,27,26,25,34,33,37,44,43,42,41,39,65;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "fld ((l:(A->A->bool)->(A->A->bool)) w) (a (l w))")),6,9,22,28,27,26,25,34,33,37,44,43,42,41,40,39,66;
                        P (l w) /\ fld w (a w) /\ linseg w (a w) = l w
                        ==> ~(P (l (l w)) /\
                              fld (l w) (a (l w)) /\
                              linseg (l w) (a (l w)) = l (l w)) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,9,22,28,27,26,25,34,33,37,38;
                        (P w
                         ==> P (l w) /\
                             fld w (a w) /\
                             linseg w (a w) = l w)
                        ==> (P (l w)
                             ==> P (l (l w)) /\
                                 fld (l w) (a (l w)) /\
                                 linseg (l w) (a (l w)) = l (l w))
                        ==> F [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),6,9,22,28,27,26,25,34,33,37,67;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "(l:(A->A->bool)->(A->A->bool)) w") th))
       (MP_TAC (SPEC (parse_term "w:A->A->bool") th)))),6,9,20,22,28,27,26,25,34,33,37,68;
                      ~z (a w) (a (l w)) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,9,20,22,28,27,26,25,34,33,36;
                      l w inseg z /\ ~z (a w) (a (l w)) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,9,20,22,28,27,26,25,34,33,35,69;
                      (P (l w) ==> l w inseg z ==> z (a w) (a (l w)))
                      ==> F [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NOT_IMP]),6,9,20,22,28,27,26,25,34,33,70;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "(l:(A->A->bool)->(A->A->bool)) w")))),6,9,20,22,28,27,26,25,34,33,71;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,9,20,22,28,27,26,25,32;
                  ~(?x.
                        P x /\
                        x inseg z /\
                        (!x'. P x' ==> x' inseg z ==> z (a x) (a x'))) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:A->A->bool") MP_TAC)),6,9,20,22,28,27,26,25,31;
                  (?x. P x /\ x inseg z) /\
                  ~(?x.
                        P x /\
                        x inseg z /\
                        (!x'. P x' ==> x' inseg z ==> z (a x) (a x'))) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,9,20,22,28,27,26,25,30,72;
                  (!x. P x ==> x inseg z ==> fld z (a x)) /\
                  (?x. P x /\ x inseg z) /\
                  ~(?x.
                        P x /\
                        x inseg z /\
                        (!x'. P x' ==> x' inseg z ==> z (a x) (a x'))) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,9,20,22,28,27,26,25,29,73;
                  ~((!x. P x ==> x inseg z ==> fld z (a x))
                    ==> (?x. P x /\ x inseg z)
                    ==> (?x.
                             P x /\
                             x inseg z /\
                             (!x' y.
                                  y = a x'
                                  ==> P x'
                                  ==> x' inseg z
                                  ==> z (a x) y))) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [UNWIND_THM2; FORALL_UNWIND_THM2; IMP_CONJ; RIGHT_FORALL_IMP_THM; NOT_IMP]),6,9,20,22,28,27,26,25,74;
                  ~((!x. P x ==> x inseg z ==> fld z (a x))
                    ==> (?x. P x /\ x inseg z)
                    ==> (?x.
                             P x /\
                             x inseg z /\
                             (!y x'.
                                  y = a x'
                                  ==> P x'
                                  ==> x' inseg z
                                  ==> z (a x) y))) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM; SWAP_FORALL_THM]),6,9,20,22,28,27,26,25,75;
                  ~((!x x'. x' = a x /\ P x /\ x inseg z ==> fld z x') /\
                    (?x x'. x' = a x /\ P x /\ x inseg z)
                    ==> (?x x'.
                             x' = a x /\
                             P x /\
                             x inseg z /\
                             (!y x.
                                  y = a x /\ P x /\ x inseg z
                                  ==> z x' y))) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2; FORALL_UNWIND_THM2; IMP_CONJ; RIGHT_FORALL_IMP_THM]),6,9,20,22,28,27,26,25,76;
                  ~((!x x'. x = a x' /\ P x' /\ x' inseg z ==> fld z x) /\
                    (?x x'. x = a x' /\ P x' /\ x' inseg z)
                    ==> (?x x'.
                             x = a x' /\
                             P x' /\
                             x' inseg z /\
                             (!y x'.
                                  y = a x' /\ P x' /\ x' inseg z
                                  ==> z x y))) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM; SWAP_FORALL_THM]),6,9,20,22,28,27,26,25,77;
                  ~((!x x'. x = a x' /\ P x' /\ x' inseg z ==> fld z x) /\
                    (?x x'. x = a x' /\ P x' /\ x' inseg z)
                    ==> (?x x'.
                             (x = a x' /\ P x' /\ x' inseg z) /\
                             (!y x'.
                                  y = a x' /\ P x' /\ x' inseg z
                                  ==> z x y))) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),6,9,20,22,28,27,26,25,78;
                  ~((!x.
                         (?x'. x = a x' /\ P x' /\ x' inseg z)
                         ==> fld z x) /\
                    (?x x'. x = a x' /\ P x' /\ x' inseg z)
                    ==> (?x.
                             (?x'. x = a x' /\ P x' /\ x' inseg z) /\
                             (!y.
                                  (?x. y = a x /\ P x /\ x inseg z)
                                  ==> z x y))) [80]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; LEFT_AND_EXISTS_THM]),6,9,20,22,28,27,26,25,79;
                  ~((!x.
                         (?x'. (P x' /\ x' inseg z) /\ x = a x')
                         ==> fld z x) /\
                    (?x x'. (P x' /\ x' inseg z) /\ x = a x')
                    ==> (?x.
                             (?x'. (P x' /\ x' inseg z) /\ x = a x') /\
                             (!y.
                                  (?x. (P x /\ x inseg z) /\ y = a x)
                                  ==> z x y))) [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "P /\\ x = y <=> x = y /\\ P")]),6,9,20,22,28,27,26,25,80;
                  ((!x. {a x | P x /\ x inseg z} x ==> fld z x) /\
                   (?x. {a x | P x /\ x inseg z} x)
                   ==> (?x.
                            {a x | P x /\ x inseg z} x /\
                            (!y. {a x | P x /\ x inseg z} y ==> z x y)))
                  ==> F [82]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),6,9,20,22,28,27,26,25,81;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC (parse_term "{(a:(A->A->bool)->A) x | P x /\\ x inseg z}")))),6,9,20,22,28,27,26,25,82;
                ~((!x. fld z x ==> z x x) /\
                  (!x y z'. z x y /\ z y z' ==> z x z') /\
                  (!x y. z x y /\ z y x ==> x = y) /\
                  (!x y. fld z x /\ fld z y ==> z x y \/ z y x) /\
                  (!s.
                       (!x. s x ==> fld z x) /\ (?x. s x)
                       ==> (?x. s x /\ (!y. s y ==> z x y)))) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,9,20,22,24;
                woset z ==> F [84]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [woset; SUBSET; GSYM MEMBER_NOT_EMPTY; IN]),6,9,20,22,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "woset(z:A->A->bool)") MP_TAC),6,9,20,22,23,84;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_TAC (parse_term "z:A->A->bool"))),4,6,9,20,21;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),4,6,9,19;
          !a z.
              ~(!y.
                    P y
                    ==> P (z y) /\ fld y (a y) /\ linseg y (a y) = z y) [85]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:(A->A->bool)->A"; parse_term "l:(A->A->bool)->(A->A->bool)"]),4,6,9,18;
          (!y. ?a z. P y ==> P z /\ fld y a /\ linseg y a = z) ==> F [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; NOT_EXISTS_THM]),4,6,9,85;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!y. ?(a:A) z. P y ==> P z /\\ fld y a /\\ linseg y a = z")
  MP_TAC),4,6,9,10,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A->A->bool. P x ==> woset x") ASSUME_TAC),4,6,7,8;
      ~(!x.
            P x
            ==> (?y.
                     (woset y /\ woset x /\ y inseg x /\ ~(y = x)) /\
                     P y)) [87]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,5;
      ~(!x.
            P x
            ==> (?y.
                     ~(woset y /\ woset x /\ y inseg x /\ ~(y = x)
                       ==> ~P y))) [88]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_IMP]),4,87;
      ~(!x.
            P x
            ==> ~(!y.
                      woset y /\ woset x /\ y inseg x /\ ~(y = x)
                      ==> ~P y)) [89]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [NOT_FORALL_THM]),4,88;
      ~(!x.
            ~(P x /\
              (!y.
                   woset y /\ woset x /\ y inseg x /\ ~(y = x) ==> ~P y))) [90]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [TAUT (parse_term "~(p /\\ q) <=> p ==> ~q")]),4,89;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "(?x. P x) <=> ~(!x. ~P x)")]),4,90;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF]),2;
|miz}));;

let WOSET_INSEG_ORDINAL = Miz3_inline.prove
 (`woset (\(x:A->A->bool) y. ordinal x /\ ordinal y /\ x inseg y)`,
  ("@binding:Library/wo.ml:1323:4:WOSET_INSEG_ORDINAL:0", {miz|woset (\(x :A->A->bool). \y. ordinal x /\ ordinal y /\ x inseg y)
proof
  (!(x :A->A->bool).
   forall y.
       (exists y.
            ordinal x /\ ordinal y /\ x inseg y \/
            ordinal y /\ ordinal x /\ y inseg x) /\
       (exists y'.
            ordinal y /\ ordinal y' /\ y inseg y' \/
            ordinal y' /\ ordinal y /\ y' inseg y)
       ==> ordinal x /\ ordinal y /\ x inseg y \/
           ordinal y /\ ordinal x /\ y inseg x) /\
  WF
  (\(x :A->A->bool).
   \y. (ordinal x /\ ordinal y /\ x inseg y) /\ ~(x = y)) [sufficient]
  proof
    thus (!(x :A->A->bool).
     forall y.
         (exists y.
              ordinal x /\ ordinal y /\ x inseg y \/
              ordinal y /\ ordinal x /\ y inseg x) /\
         (exists y'.
              ordinal y /\ ordinal y' /\ y inseg y' \/
              ordinal y' /\ ordinal y /\ y' inseg y)
         ==> ordinal x /\ ordinal y /\ x inseg y \/
             ordinal y /\ ordinal x /\ y inseg x) by MESON_TAC [ORDINAL_CHAINED];
    thus WF
    (\(x :A->A->bool).
     \y. (ordinal x /\ ordinal y /\ x inseg y) /\ ~(x = y))
    proof
      (!(x :A->A->bool).
       forall y.
           (\(x :A->A->bool).
            \y. (ordinal x /\ ordinal y /\ x inseg y) /\ ~(x = y))
           x
           y
           ==> (\(x :A->A->bool).
                \y. woset x /\ woset y /\ x inseg y /\ ~(x = y))
               x
               y) [sufficient2] by SIMP_TAC [ordinal];
    qed by MATCH_MP_TAC
      (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] WF_SUBSET) WF_INSEG_WOSET), sufficient2;
  end;
qed by REWRITE_TAC [WOSET_WF; IN; properly; REWRITE_RULE [IN] IN_FLD], sufficient;
|miz}));;

let SUBWOSET_ISO_INSEG = Miz3_inline.prove
 (`!l s. woset l /\ fld l = (:A)
         ==> ?f. (!x y. x IN s /\ y IN s ==> (l(f x) (f y) <=> l x y)) /\
                 (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)`,
  ("@binding:Library/wo.ml:1331:4:SUBWOSET_ISO_INSEG:0", {miz|!l s.
    woset l /\ fld l = (:A)
    ==> (?f.
             (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
             (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [1]
proof
  !l s.
      fld l = (:A)
      ==> woset l
      ==> (?f.
               (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
               (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [2]
  proof
    let l be A->A->bool;
    let s be A->bool;
    assume fld l = (:A) [3];
    assume woset l [4];
    !m.
    (!s.
    s SUBSET (\x. T) /\ ~(s = {})
    ==> m s IN s /\ (!y. y IN s ==> l (m s) y))
    ==> (?f.
       (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
       (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [5]
    proof
      let m be (A->bool)->A;
      (!s.
           s SUBSET (\x. T) /\ ~(s = {})
           ==> m s IN s /\ (!y. y IN s ==> l (m s) y))
      ==> (?f.
               (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
               (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [6]
      proof
        assume !s.
                   s SUBSET (\x. T) /\ ~(s = {})
                   ==> m s IN s /\ (!y. y IN s ==> l (m s) y) [7];
        !f g x.
            (!z. l z x /\ ~(z = x) ==> f z = g z)
            ==> m ((:A) DIFF IMAGE f {u | u IN s /\ l u x /\ ~(u = x)}) =
                m ((:A) DIFF IMAGE g {u | u IN s /\ l u x /\ ~(u = x)}) [8]
        proof
          let f g be A->A;
          let x be A;
          assume !z. l z x /\ ~(z = x) ==> f z = g z [9];
          (:A) DIFF IMAGE f {u | u IN s /\ l u x /\ ~(u = x)} =
          (:A) DIFF IMAGE g {u | u IN s /\ l u x /\ ~(u = x)} [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,3,7,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,7,9,10;
        !f g x.
            (!z. (\x y. l x y /\ ~(x = y)) z x ==> f z = g z)
            ==> m ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}) =
                m ((:A) DIFF IMAGE g {u | u IN s /\ properly l u x}) [11]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [properly])),4,3,7,8;
        WF (\x y. l x y /\ ~(x = y))
        ==> (?f.
                 !x.
                     f x =
                     m
                     ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x})) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MATCH_MP_TAC (MATCH_MP WF_REC))),4,3,7,11;
        ?f.
            !x.
                f x =
                m ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT2) (REWRITE_RULE [WOSET_WF; properly]))),4,3,7,12;
        !f.
            (!x.
                 f x =
                 m ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}))
            ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [14]
        proof
          let f be A->A;
          (!x.
               m ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}) =
               f x)
          ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
              (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [15]
          proof
            assume !x.
                       m
                       ((:A) DIFF
                        IMAGE f {u | u IN s /\ properly l u x}) =
                       f x [16];
            !x.
                (!y. l y x /\ ~(y = x) ==> y IN s ==> l (f y) y)
                ==> x IN s
                ==> l (f x) x [17]
            proof
              let x be A;
              x IN s
              ==> (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y)
              ==> l (f x) x [18]
              proof
                assume x IN s [19];
                assume !y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y [20];
                (!x. x IN fld l ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z) /\
                (!x y. l x y /\ l y x ==> x = y) /\
                (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                (!s.
                     s SUBSET fld l /\ ~(s = {})
                     ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                ==> fld l = (:A)
                ==> (!x.
                         m
                         ((:A) DIFF
                          IMAGE f {u | u IN s /\ l u x /\ ~(u = x)}) =
                         f x)
                ==> (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y)
                ==> x IN s
                ==> (:A) DIFF IMAGE f {u | u IN s /\ l u x /\ ~(u = x)} SUBSET
                    (\x. T) /\
                    ~((:A) DIFF
                      IMAGE f {u | u IN s /\ l u x /\ ~(u = x)} =
                      {}) [21] from SET_TAC [];
                woset l
                ==> fld l = (:A)
                ==> (!x.
                         m
                         ((:A) DIFF
                          IMAGE f {u | u IN s /\ properly l u x}) =
                         f x)
                ==> (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y)
                ==> x IN s
                ==> (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                    (\x. T) /\
                    ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                      {}) [22]
                  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),21;
                (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                (\x. T) /\
                ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                  {}) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,16,20,19,22;
                ~(?x'. f x = f x' /\ x' IN s /\ properly l x' x)
                ==> ~(?x'. x = f x' /\ x' IN s /\ properly l x' x) [24]
                proof
                  assume ~(?x'.
                               f x = f x' /\ x' IN s /\ properly l x' x) [25];
                  (!x. x IN fld l ==> l x x) /\
                  (!x y z. l x y /\ l y z ==> l x z) /\
                  (!x y. l x y /\ l y x ==> x = y) /\
                  (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                  (!s.
                       s SUBSET fld l /\ ~(s = {})
                       ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                  ==> fld l = (:A)
                  ==> (!x.
                           m
                           ((:A) DIFF
                            IMAGE f {u | u IN s /\ l u x /\ ~(u = x)}) =
                           f x)
                  ==> (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y)
                  ==> x IN s
                  ==> ~(?x'.
                            f x = f x' /\
                            x' IN s /\
                            l x' x /\
                            ~(x' = x))
                  ==> ~(?x'.
                            x = f x' /\ x' IN s /\ l x' x /\ ~(x' = x)) [26]
                    from SET_TAC [];
                  woset l
                  ==> fld l = (:A)
                  ==> (!x.
                           m
                           ((:A) DIFF
                            IMAGE f {u | u IN s /\ properly l u x}) =
                           f x)
                  ==> (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y)
                  ==> x IN s
                  ==> ~(?x'. f x = f x' /\ x' IN s /\ properly l x' x)
                  ==> ~(?x'. x = f x' /\ x' IN s /\ properly l x' x) [27]
                    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),26;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,16,20,19,25,27;
                ~(?x'. f x = f x' /\ x' IN s /\ properly l x' x) /\
                (!y.
                     ~(?x'. y = f x' /\ x' IN s /\ properly l x' x)
                     ==> l (f x) y)
                ==> l (f x) x [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC)),4,3,16,20,19,24;
                f x IN (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} /\
                (!y.
                     y IN
                     (:A) DIFF IMAGE f {u | u IN s /\ properly l u x}
                     ==> l (f x) y)
                ==> l (f x) x [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DIFF; IN_IMAGE; IN_ELIM_THM; IN_UNIV]),4,3,16,20,19,28;
                ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                 (\x. T) /\
                 ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                   {})
                 ==> f x IN
                     (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} /\
                     (!y.
                          y IN
                          (:A) DIFF
                          IMAGE f {u | u IN s /\ properly l u x}
                          ==> l (f x) y))
                ==> l (f x) x [30]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,16,20,19,23,29;
                ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                 (\x. T) /\
                 ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                   {})
                 ==> m
                     ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}) IN
                     (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} /\
                     (!y.
                          y IN
                          (:A) DIFF
                          IMAGE f {u | u IN s /\ properly l u x}
                          ==> l
                              (m
                              ((:A) DIFF
                               IMAGE f {u | u IN s /\ properly l u x}))
                              y))
                ==> l (f x) x [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,16,20,19,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC
        (parse_term
           "(:A) DIFF IMAGE (f:A->A) {u | u IN s /\\ properly l u x}")))),4,3,7,16,20,19,31;
              (!y. l y x /\ ~(y = x) /\ y IN s ==> l (f y) y) /\ x IN s
              ==> l (f x) x [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,16,18;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC]),4,3,7,16,32;
            (!P.
                 (!x. (!y. l y x /\ ~(y = x) ==> P y) ==> P x)
                 ==> (!x. P x))
            ==> (!x. x IN s ==> l (f x) x) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,7,16,17;
            WF (\x y. l x y /\ ~(x = y)) ==> (!x. x IN s ==> l (f x) x) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [WF_IND]),4,3,7,16,33;
            !x. x IN s ==> l (f x) x [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) MP_TAC CONJUNCT2) (REWRITE_RULE [WOSET_WF; properly]))),4,3,7,16,34;
            (!x. x IN s ==> l (f x) x)
            ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [36]
            proof
              assume !x. x IN s ==> l (f x) x [37];
              (!x. x IN fld l ==> l x x) /\
              (!x y z. l x y /\ l y z ==> l x z) /\
              (!x y. l x y /\ l y x ==> x = y) /\
              (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
              (!s.
                   s SUBSET fld l /\ ~(s = {})
                   ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
              ==> fld l = (:A)
              ==> (!x.
                       m
                       ((:A) DIFF
                        IMAGE f {u | u IN s /\ l u x /\ ~(u = x)}) =
                       f x)
              ==> (!x. x IN s ==> l (f x) x)
              ==> (!x.
                       (:A) DIFF
                       IMAGE f {u | u IN s /\ l u x /\ ~(u = x)} SUBSET
                       (\x. T) /\
                       ~((:A) DIFF
                         IMAGE f {u | u IN s /\ l u x /\ ~(u = x)} =
                         {})) [38] from SET_TAC [];
              woset l
              ==> fld l = (:A)
              ==> (!x.
                       m
                       ((:A) DIFF
                        IMAGE f {u | u IN s /\ properly l u x}) =
                       f x)
              ==> (!x. x IN s ==> l (f x) x)
              ==> (!x.
                       (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                       (\x. T) /\
                       ~((:A) DIFF
                         IMAGE f {u | u IN s /\ properly l u x} =
                         {})) [39]
                by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),38;
              !x.
                  (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                  (\x. T) /\
                  ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                    {}) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,16,37,39;
              (!x y.
                   ~(?x'. y = f x' /\ x' IN s /\ properly l x' x)
                   ==> l (f x) y)
              ==> (!x.
                       ~(?x'. f x = f x' /\ x' IN s /\ properly l x' x))
              ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                  (!x y.
                       (?x. y = f x /\ x IN s) /\ l x y
                       ==> (?x'. x = f x' /\ x' IN s)) [41]
              proof
                assume !x y.
                           ~(?x'.
                                 y = f x' /\ x' IN s /\ properly l x' x)
                           ==> l (f x) y [42];
                assume !x.
                           ~(?x'.
                                 f x = f x' /\
                                 x' IN s /\
                                 properly l x' x) [43];
                (!x. x IN fld l ==> l x x) /\
                (!x y z. l x y /\ l y z ==> l x z) /\
                (!x y. l x y /\ l y x ==> x = y) /\
                (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                (!s.
                     s SUBSET fld l /\ ~(s = {})
                     ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                ==> fld l = (:A)
                ==> (!x. x IN s ==> l (f x) x)
                ==> (!x.
                         ~(?x'.
                               f x = f x' /\
                               x' IN s /\
                               l x' x /\
                               ~(x' = x)))
                ==> (!x y.
                         ~(?x'.
                               y = f x' /\
                               x' IN s /\
                               l x' x /\
                               ~(x' = x))
                         ==> l (f x) y)
                ==> (!x z.
                         x IN s /\ l z (f x) /\ ~(z = f x)
                         ==> (?u.
                                  u IN s /\
                                  (l u x /\ ~(u = x)) /\
                                  f u = z)) [44] from SET_TAC [];
                woset l
                ==> fld l = (:A)
                ==> (!x. x IN s ==> l (f x) x)
                ==> (!x.
                         ~(?x'.
                               f x = f x' /\ x' IN s /\ properly l x' x))
                ==> (!x y.
                         ~(?x'. y = f x' /\ x' IN s /\ properly l x' x)
                         ==> l (f x) y)
                ==> (!x z.
                         x IN s /\ properly l z (f x)
                         ==> (?u. u IN s /\ properly l u x /\ f u = z)) [45]
                  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),44;
                !x z.
                    x IN s /\ properly l z (f x)
                    ==> (?u. u IN s /\ properly l u x /\ f u = z) [46]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,37,43,42,45;
                (!x z.
                     x IN s /\ properly l z (f x)
                     ==> (?u. u IN s /\ properly l u x /\ f u = z))
                ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                    (!x y.
                         (?x. y = f x /\ x IN s) /\ l x y
                         ==> (?x'. x = f x' /\ x' IN s)) [47]
                proof
                  assume !x z.
                             x IN s /\ properly l z (f x)
                             ==> (?u.
                                      u IN s /\
                                      properly l u x /\
                                      f u = z) [48];
                  (!x. x IN fld l ==> l x x) /\
                  (!x y z. l x y /\ l y z ==> l x z) /\
                  (!x y. l x y /\ l y x ==> x = y) /\
                  (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                  (!s.
                       s SUBSET fld l /\ ~(s = {})
                       ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                  ==> fld l = (:A)
                  ==> (!x. x IN s ==> l (f x) x)
                  ==> (!x.
                           ~(?x'.
                                 f x = f x' /\
                                 x' IN s /\
                                 l x' x /\
                                 ~(x' = x)))
                  ==> (!x y.
                           ~(?x'.
                                 y = f x' /\
                                 x' IN s /\
                                 l x' x /\
                                 ~(x' = x))
                           ==> l (f x) y)
                  ==> (!x z.
                           x IN s /\ l z (f x) /\ ~(z = f x)
                           ==> (?u.
                                    u IN s /\
                                    (l u x /\ ~(u = x)) /\
                                    f u = z))
                  ==> (!x z.
                           x IN s /\ l z (f x)
                           ==> (?u. u IN s /\ l u x /\ f u = z)) [49]
                    from SET_TAC [];
                  woset l
                  ==> fld l = (:A)
                  ==> (!x. x IN s ==> l (f x) x)
                  ==> (!x.
                           ~(?x'.
                                 f x = f x' /\
                                 x' IN s /\
                                 properly l x' x))
                  ==> (!x y.
                           ~(?x'.
                                 y = f x' /\ x' IN s /\ properly l x' x)
                           ==> l (f x) y)
                  ==> (!x z.
                           x IN s /\ properly l z (f x)
                           ==> (?u.
                                    u IN s /\ properly l u x /\ f u = z))
                  ==> (!x z.
                           x IN s /\ l z (f x)
                           ==> (?u. u IN s /\ l u x /\ f u = z)) [50]
                    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),49;
                  !x z.
                      x IN s /\ l z (f x)
                      ==> (?u. u IN s /\ l u x /\ f u = z) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,37,43,42,48,50;
                  (!x z.
                       x IN s /\ l z (f x)
                       ==> (?u. u IN s /\ l u x /\ f u = z))
                  ==> (!x y.
                           x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                      (!x y.
                           (?x. y = f x /\ x IN s) /\ l x y
                           ==> (?x'. x = f x' /\ x' IN s)) [52]
                  proof
                    assume !x z.
                               x IN s /\ l z (f x)
                               ==> (?u. u IN s /\ l u x /\ f u = z) [53];
                    !x y.
                        properly l x y
                        ==> y IN s
                        ==> x IN s
                        ==> properly l (f x) (f y) [54]
                    proof
                      let x y be A;
                      assume properly l x y [55];
                      assume y IN s [56];
                      assume x IN s [57];
                      (!x. x IN fld l ==> l x x) /\
                      (!x y z. l x y /\ l y z ==> l x z) /\
                      (!x y. l x y /\ l y x ==> x = y) /\
                      (!x y.
                           x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                      (!s.
                           s SUBSET fld l /\ ~(s = {})
                           ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                      ==> fld l = (:A)
                      ==> (!x. x IN s ==> l (f x) x)
                      ==> (!x.
                               ~(?x'.
                                     f x = f x' /\
                                     x' IN s /\
                                     l x' x /\
                                     ~(x' = x)))
                      ==> x IN s
                      ==> y IN s
                      ==> l x y /\ ~(x = y)
                      ==> (~(?x'.
                                 f y = f x' /\
                                 x' IN s /\
                                 l x' x /\
                                 ~(x' = x))
                           ==> l (f x) (f y))
                      ==> (x IN s /\ l (f y) (f x) /\ ~(f y = f x)
                           ==> (?u.
                                    u IN s /\
                                    (l u x /\ ~(u = x)) /\
                                    f u = f y))
                      ==> (x IN s /\ l (f y) (f x)
                           ==> (?u. u IN s /\ l u x /\ f u = f y))
                      ==> l (f x) (f y) /\ ~(f x = f y) [58]
                        from SET_TAC [];
                      woset l
                      ==> fld l = (:A)
                      ==> (!x. x IN s ==> l (f x) x)
                      ==> (!x.
                               ~(?x'.
                                     f x = f x' /\
                                     x' IN s /\
                                     properly l x' x))
                      ==> x IN s
                      ==> y IN s
                      ==> properly l x y
                      ==> (~(?x'.
                                 f y = f x' /\
                                 x' IN s /\
                                 properly l x' x)
                           ==> l (f x) (f y))
                      ==> (x IN s /\ properly l (f y) (f x)
                           ==> (?u.
                                    u IN s /\
                                    properly l u x /\
                                    f u = f y))
                      ==> (x IN s /\ l (f y) (f x)
                           ==> (?u. u IN s /\ l u x /\ f u = f y))
                      ==> properly l (f x) (f y) [59]
                        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),58;
                      (~(?x'. f y = f x' /\ x' IN s /\ properly l x' x)
                       ==> l (f x) (f y))
                      ==> (x IN s /\ properly l (f y) (f x)
                           ==> (?u.
                                    u IN s /\
                                    properly l u x /\
                                    f u = f y))
                      ==> (x IN s /\ l (f y) (f x)
                           ==> (?u. u IN s /\ l u x /\ f u = f y))
                      ==> properly l (f x) (f y) [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,37,43,57,56,55,59;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "(f:A->A) y"])))),4,3,37,43,42,48,53,57,56,55,60;
                    !x y.
                        x IN s /\ y IN s /\ properly l x y
                        ==> properly l (f x) (f y) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,37,43,42,48,53,54;
                    (!x. x IN fld l ==> l x x) /\
                    (!x y z. l x y /\ l y z ==> l x z) /\
                    (!x y. l x y /\ l y x ==> x = y) /\
                    (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                    (!s.
                         s SUBSET fld l /\ ~(s = {})
                         ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                    ==> fld l = (:A)
                    ==> (!x. x IN s ==> l (f x) x)
                    ==> (!x.
                             ~(?x'.
                                   f x = f x' /\
                                   x' IN s /\
                                   l x' x /\
                                   ~(x' = x)))
                    ==> (!x y.
                             ~(?x'.
                                   y = f x' /\
                                   x' IN s /\
                                   l x' x /\
                                   ~(x' = x))
                             ==> l (f x) y)
                    ==> (!x z.
                             x IN s /\ l z (f x) /\ ~(z = f x)
                             ==> (?u.
                                      u IN s /\
                                      (l u x /\ ~(u = x)) /\
                                      f u = z))
                    ==> (!x z.
                             x IN s /\ l z (f x)
                             ==> (?u. u IN s /\ l u x /\ f u = z))
                    ==> (!x y.
                             (x IN s /\ y IN s /\ l x y /\ ~(x = y)
                              ==> l (f x) (f y) /\ ~(f x = f y)) /\
                             (y IN s /\ x IN s /\ l y x /\ ~(y = x)
                              ==> l (f y) (f x) /\ ~(f y = f x))
                             ==> x IN s /\ y IN s
                             ==> l (f x) (f y) = l x y) [62]
                      from SET_TAC [];
                    woset l
                    ==> fld l = (:A)
                    ==> (!x. x IN s ==> l (f x) x)
                    ==> (!x.
                             ~(?x'.
                                   f x = f x' /\
                                   x' IN s /\
                                   properly l x' x))
                    ==> (!x y.
                             ~(?x'.
                                   y = f x' /\
                                   x' IN s /\
                                   properly l x' x)
                             ==> l (f x) y)
                    ==> (!x z.
                             x IN s /\ properly l z (f x)
                             ==> (?u.
                                      u IN s /\
                                      properly l u x /\
                                      f u = z))
                    ==> (!x z.
                             x IN s /\ l z (f x)
                             ==> (?u. u IN s /\ l u x /\ f u = z))
                    ==> (!x y.
                             (x IN s /\ y IN s /\ properly l x y
                              ==> properly l (f x) (f y)) /\
                             (y IN s /\ x IN s /\ properly l y x
                              ==> properly l (f y) (f x))
                             ==> x IN s /\ y IN s
                             ==> l (f x) (f y) = l x y) [63]
                      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),62;
                    !x y.
                        (x IN s /\ y IN s /\ properly l x y
                         ==> properly l (f x) (f y)) /\
                        (y IN s /\ x IN s /\ properly l y x
                         ==> properly l (f y) (f x))
                        ==> x IN s /\ y IN s
                        ==> l (f x) (f y) = l x y [64]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,37,43,42,48,53,63;
                    (!x y.
                         x IN s /\ y IN s /\ properly l x y
                         ==> properly l (f x) (f y))
                    ==> (!x y.
                             x IN s /\ y IN s ==> l (f x) (f y) = l x y) [65]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x y. P x y /\\ P y x ==> Q x y)\n        ==> (!x y. P x y) ==> (!x y. Q x y)"))),4,3,37,43,42,48,53,64;
                    !x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x y:A. x IN s /\\ y IN s /\\ properly l x y ==> properly l (f x) (f y)")
  MP_TAC),4,3,37,43,42,48,53,61,65;
                    (!x. x IN fld l ==> l x x) /\
                    (!x y z. l x y /\ l y z ==> l x z) /\
                    (!x y. l x y /\ l y x ==> x = y) /\
                    (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x) /\
                    (!s.
                         s SUBSET fld l /\ ~(s = {})
                         ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
                    ==> fld l = (:A)
                    ==> (!x. x IN s ==> l (f x) x)
                    ==> (!x.
                             ~(?x'.
                                   f x = f x' /\
                                   x' IN s /\
                                   l x' x /\
                                   ~(x' = x)))
                    ==> (!x y.
                             ~(?x'.
                                   y = f x' /\
                                   x' IN s /\
                                   l x' x /\
                                   ~(x' = x))
                             ==> l (f x) y)
                    ==> (!x z.
                             x IN s /\ l z (f x) /\ ~(z = f x)
                             ==> (?u.
                                      u IN s /\
                                      (l u x /\ ~(u = x)) /\
                                      f u = z))
                    ==> (!x z.
                             x IN s /\ l z (f x)
                             ==> (?u. u IN s /\ l u x /\ f u = z))
                    ==> (!x y.
                             (?x. y = f x /\ x IN s) /\ l x y
                             ==> (?x'. x = f x' /\ x' IN s)) [67]
                      from SET_TAC [];
                    woset l
                    ==> fld l = (:A)
                    ==> (!x. x IN s ==> l (f x) x)
                    ==> (!x.
                             ~(?x'.
                                   f x = f x' /\
                                   x' IN s /\
                                   properly l x' x))
                    ==> (!x y.
                             ~(?x'.
                                   y = f x' /\
                                   x' IN s /\
                                   properly l x' x)
                             ==> l (f x) y)
                    ==> (!x z.
                             x IN s /\ properly l z (f x)
                             ==> (?u.
                                      u IN s /\
                                      properly l u x /\
                                      f u = z))
                    ==> (!x z.
                             x IN s /\ l z (f x)
                             ==> (?u. u IN s /\ l u x /\ f u = z))
                    ==> (!x y.
                             (?x. y = f x /\ x IN s) /\ l x y
                             ==> (?x'. x = f x' /\ x' IN s)) [68]
                      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [properly; woset]),67;
                    !x y.
                        (?x. y = f x /\ x IN s) /\ l x y
                        ==> (?x'. x = f x' /\ x' IN s) [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,37,43,42,48,53,68;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,37,43,42,48,53,66,69;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x z:A. x IN s /\\ l z (f x) ==> ?u. u IN s /\\ l u x /\\ f u = z")
  ASSUME_TAC),4,3,37,43,42,48,51,52;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x z:A. x IN s /\\ properly l z (f x)\n            ==> ?u. u IN s /\\ properly l u x /\\ f u = z")
  ASSUME_TAC),4,3,37,43,42,46,47;
              (!x. ~(?x'. f x = f x' /\ x' IN s /\ properly l x' x)) /\
              (!x y.
                   ~(?x'. y = f x' /\ x' IN s /\ properly l x' x)
                   ==> l (f x) y)
              ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                  (!x y.
                       (?x. y = f x /\ x IN s) /\ l x y
                       ==> (?x'. x = f x' /\ x' IN s)) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,37,41;
              (!x.
                   f x IN
                   (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} /\
                   (!y.
                        y IN
                        (:A) DIFF
                        IMAGE f {u | u IN s /\ properly l u x}
                        ==> l (f x) y))
              ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                  (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_UNIV; IN_IMAGE; IN_DIFF; IN_ELIM_THM; FORALL_AND_THM]),4,3,37,70;
              ((!x.
                    (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                    (\x. T) /\
                    ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                      {}))
               ==> (!x.
                        f x IN
                        (:A) DIFF
                        IMAGE f {u | u IN s /\ properly l u x} /\
                        (!y.
                             y IN
                             (:A) DIFF
                             IMAGE f {u | u IN s /\ properly l u x}
                             ==> l (f x) y)))
              ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                  (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),4,3,16,37,40,71;
              ((!x.
                    (:A) DIFF IMAGE f {u | u IN s /\ properly l u x} SUBSET
                    (\x. T) /\
                    ~((:A) DIFF IMAGE f {u | u IN s /\ properly l u x} =
                      {}))
               ==> (!x.
                        m
                        ((:A) DIFF
                         IMAGE f {u | u IN s /\ properly l u x}) IN
                        (:A) DIFF
                        IMAGE f {u | u IN s /\ properly l u x} /\
                        (!y.
                             y IN
                             (:A) DIFF
                             IMAGE f {u | u IN s /\ properly l u x}
                             ==> l
                                 (m
                                 ((:A) DIFF
                                  IMAGE f
                                  {u | u IN s /\ properly l u x}))
                                 y)))
              ==> (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                  (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,16,37,72;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) ((o) ((o) MP_TAC (MATCH_MP MONO_FORALL)) (GEN (parse_term "x:A")))
     (SPEC
        (parse_term
           "(:A) DIFF IMAGE (f:A->A) {u | u IN s /\\ properly l u x}")))),4,3,7,16,37,73;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. x IN s ==> (l:A->A->bool)(f x) x") ASSUME_TAC),4,3,7,16,35,36;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC GSYM)),4,3,7,15;
        (?f.
             !x.
                 f x =
                 m ((:A) DIFF IMAGE f {u | u IN s /\ properly l u x}))
        ==> (?f.
                 (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
                 (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [74]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,7,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?f:A->A. !x. f(x) = m (UNIV DIFF IMAGE f {u | u IN s /\\ properly l u x})")
  MP_TAC),4,3,7,13,74;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,3,6;
    !x.
    (!s.
    s SUBSET (\x. T) /\ ~(s = {})
    ==> x s IN s /\ (!y. y IN s ==> l (x s) y))
    ==> (?f.
       (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
       (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [75]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "m:(A->bool)->A")),4,3,5;
    (!s. ?x. s SUBSET (\x. T) /\ ~(s = {}) ==> x IN s /\ (!y. y IN s ==> l x y))
    ==> (?f.
    (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
    (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [76]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SKOLEM_THM; LEFT_IMP_EXISTS_THM]),4,3,75;
    (!s.
    s SUBSET (\x. T) /\ ~(s = {}) ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
    ==> (?f.
    (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
    (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [77]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV BINDER_CONV) [RIGHT_IMP_EXISTS_THM]),4,3,76;
    (!s. s SUBSET fld l /\ ~(s = {}) ==> (?x. x IN s /\ (!y. y IN s ==> l x y)))
    ==> (?f.
    (!x y. x IN s /\ y IN s ==> l (f x) (f y) = l x y) /\
    (!x y. y IN IMAGE f s /\ l x y ==> x IN IMAGE f s)) [78]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [UNIV; MEMBER_NOT_EMPTY]),4,3,77;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM
  ((o) ((o) ((o) MP_TAC last) CONJUNCTS) (GEN_REWRITE_RULE I [woset]))),4,3,78;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ======================================================================== *)
(* (3) CANTOR-ZERMELO WELL-ORDERING THEOREM ==> HAUSDORFF MAXIMAL PRINCIPLE *)
(* ======================================================================== *)

let HP = Miz3_inline.prove
 (`!l:A->A->bool.
        qoset l
        ==> ?P. chain(l) P /\ !Q. chain(l) Q  /\ P SUBSET Q ==> Q = P`,
  ("@binding:Library/wo.ml:1402:4:HP:0", {miz|(!(l :A->A->bool).
 qoset l ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P))) [1]
proof
  let l be A->A->bool;
  qoset l
  ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [2]
  proof
    assume qoset l [3];
    (!(w :A->A->bool).
    woset w /\ fld w = (\x. T)
    ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P))) [4]
    proof
      let w be A->A->bool;
      woset w
      ==> fld w = (\x. T)
      ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [5]
      proof
        assume woset w [6];
        (!x. fld w x)
        ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [7]
        proof
          assume !x. fld w x [8];
          (?x. fld l x)
          ==> ((?x. fld l x)
               ==> (?x. fld l x /\ (!y. fld l y ==> w x y)))
          ==> (?P.
                   chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [9]
          proof
            assume ?x. fld l x [10];
            !b.
                (!y. fld l y ==> w b y)
                ==> fld l b
                ==> (?P.
                         chain l P /\
                         (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [11]
            proof
              let b be A;
              assume !y. fld l y ==> w b y [12];
              assume fld l b [13];
              (!y. fld l y ==> w b y)
              ==> fld l b
              ==> (?x. fld l x)
              ==> (!x. fld w x)
              ==> (!x y. x IN fld w /\ y IN fld w ==> w x y \/ w y x) /\
                  WF (properly w)
              ==> WF (\x y. properly w x y) [14]
              proof
                assume !y. fld l y ==> w b y [15];
                assume fld l b [16];
                assume ?x. fld l x [17];
                assume !x. fld w x [18];
                assume (!x y.
                            x IN fld w /\ y IN fld w ==> w x y \/ w y x) /\
                       WF (properly w) [19];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ETA_AX]),3,19,18,17,16,15;
              WF (\x y. properly w x y) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [WOSET_WF])),3,6,8,10,13,12,14;
              !f g x.
                  (!z. properly w z x ==> f z = g z)
                  ==> (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (f y) \/ l (f y) x)
                       then x
                       else b) =
                      (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (g y) \/ l (g y) x)
                       then x
                       else b) [21]
              proof
                let f g be A->A;
                let x be A;
                fld l x /\
                (!y. properly w y x ==> l x (g y) \/ l (g y) x)
                ==> fld l x /\
                    (!y. properly w y x ==> l x (f y) \/ l (f y) x)
                ==> (!z. properly w z x ==> f z = g z)
                ==> x = x [22]
                proof
                  assume fld l x /\
                         (!y.
                              properly w y x ==> l x (g y) \/ l (g y) x) [23];
                  assume fld l x /\
                         (!y.
                              properly w y x ==> l x (f y) \/ l (f y) x) [24];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,24,23;
                ~(fld l x /\
                  (!y. properly w y x ==> l x (g y) \/ l (g y) x))
                ==> fld l x /\
                    (!y. properly w y x ==> l x (f y) \/ l (f y) x)
                ==> (!z. properly w z x ==> f z = g z)
                ==> x = b [25]
                proof
                  assume ~(fld l x /\
                           (!y.
                                properly w y x
                                ==> l x (g y) \/ l (g y) x)) [26];
                  assume fld l x /\
                         (!y.
                              properly w y x ==> l x (f y) \/ l (f y) x) [27];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,10,13,12,27,26;
                fld l x /\
                (!y. properly w y x ==> l x (g y) \/ l (g y) x)
                ==> ~(fld l x /\
                      (!y. properly w y x ==> l x (f y) \/ l (f y) x))
                ==> (!z. properly w z x ==> f z = g z)
                ==> b = x [28]
                proof
                  assume fld l x /\
                         (!y.
                              properly w y x ==> l x (g y) \/ l (g y) x) [29];
                  assume ~(fld l x /\
                           (!y.
                                properly w y x
                                ==> l x (f y) \/ l (f y) x)) [30];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,10,13,12,30,29;
                ~(fld l x /\
                  (!y. properly w y x ==> l x (g y) \/ l (g y) x))
                ==> ~(fld l x /\
                      (!y. properly w y x ==> l x (f y) \/ l (f y) x))
                ==> (!z. properly w z x ==> f z = g z)
                ==> b = b [31]
                proof
                  assume ~(fld l x /\
                           (!y.
                                properly w y x
                                ==> l x (g y) \/ l (g y) x)) [32];
                  assume ~(fld l x /\
                           (!y.
                                properly w y x
                                ==> l x (f y) \/ l (f y) x)) [33];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,33,32;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT COND_CASES_TAC),3,6,8,10,13,12,22,25,28,31;
              !f g x.
                  (!z. (\x y. properly w x y) z x ==> f z = g z)
                  ==> (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (f y) \/ l (f y) x)
                       then x
                       else b) =
                      (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (g y) \/ l (g y) x)
                       then x
                       else b) [34]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,6,8,10,13,12,21;
              WF (\x y. properly w x y)
              ==> (?f.
                       !x.
                           f x =
                           (if fld l x /\
                               (!y.
                                    properly w y x
                                    ==> l x (f y) \/ l (f y) x)
                            then x
                            else b)) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MATCH_MP_TAC (MATCH_MP WF_REC))),3,6,8,10,13,12,34;
              ?f.
                  !x.
                      f x =
                      (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (f y) \/ l (f y) x)
                       then x
                       else b) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "WF(\\x:A y. (properly w) x y)") MP_TAC),3,6,8,10,13,12,20,35;
              !f.
                  (!x.
                       (if fld l x /\
                           (!y.
                                properly w y x
                                ==> l x (f y) \/ l (f y) x)
                        then x
                        else b) =
                       f x)
                  ==> (?P.
                           chain l P /\
                           (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [37]
              proof
                let f be A->A;
                assume !x.
                           (if fld l x /\
                               (!y.
                                    properly w y x
                                    ==> l x (f y) \/ l (f y) x)
                            then x
                            else b) =
                           f x [38];
                l b b
                ==> (?P.
                         chain l P /\
                         (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [39]
                proof
                  assume l b b [40];
                  (if fld l b /\
                      (!y. properly w y b ==> l b (f y) \/ l (f y) b)
                   then b
                   else b) =
                  b [41]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [COND_ID]),3,6,8,10,13,12,38,40;
                  f b = b [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "b:A")))),3,6,8,10,13,12,38,40,41;
                  f b = b
                  ==> (?P.
                           chain l P /\
                           (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [43]
                  proof
                    assume f b = b [44];
                    !x. fld l (f x) [45]
                    proof
                      let x be A;
                      fld l x /\
                      (!y. properly w y x ==> l x (f y) \/ l (f y) x)
                      ==> fld l x [46]
                      proof
                        assume fld l x /\
                               (!y.
                                    properly w y x
                                    ==> l x (f y) \/ l (f y) x) [47];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,47;
                      ~(fld l x /\
                        (!y. properly w y x ==> l x (f y) \/ l (f y) x))
                      ==> fld l b [48]
                      proof
                        assume ~(fld l x /\
                                 (!y.
                                      properly w y x
                                      ==> l x (f y) \/ l (f y) x)) [49];
                      qed by ACCEPT_TAC,13;
                      fld l
                      (if fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (f y) \/ l (f y) x)
                       then x
                       else b) [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,6,8,10,13,12,38,40,44,46,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "x:A")))),3,6,8,10,13,12,38,40,44,50;
                    (!x. fld l (f x))
                    ==> (?P.
                             chain l P /\
                             (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [51]
                    proof
                      assume !x. fld l (f x) [52];
                      (!x. w b (f x))
                      ==> (?P.
                               chain l P /\
                               (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [53]
                      proof
                        assume !x. w b (f x) [54];
                        !x. l b (f x) \/ l (f x) b [55]
                        proof
                          let x be A;
                          fld l x /\
                          (!y.
                               properly w y x
                               ==> l x (f y) \/ l (f y) x)
                          ==> w b x
                          ==> l b x \/ l x b [56]
                          proof
                            assume fld l x /\
                                   (!y.
                                        properly w y x
                                        ==> l x (f y) \/ l (f y) x) [57];
                            x = b ==> w b x ==> l b x \/ l x b [58]
                            proof
                              assume x = b [59];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,57,59;
                            ~(x = b) ==> w b x ==> l b x \/ l x b [60]
                            proof
                              assume ~(x = b) [61];
                              w b x ==> l b x \/ l x b [62]
                              proof
                                assume w b x [63];
                                properly w b x [64]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [properly]),3,6,8,10,13,12,38,40,44,52,54,57,61,63;
                                l x b ==> l b x \/ l x b [65]
                                proof
                                  assume l x b [66];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,57,61,63,66;
                                l b x ==> l b x \/ l x b [67]
                                proof
                                  assume l b x [68];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,57,61,63,68;
                                l x b \/ l b x ==> l b x \/ l x b [69]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),3,6,8,10,13,12,38,40,44,52,54,57,61,63,65,67;
                                l x (f b) \/ l (f b) x
                                ==> l b x \/ l x b [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,57,61,63,69;
                                properly w b x ==> l b x \/ l x b [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th -> FIRST_ASSUM ((o) ((o) MP_TAC (C MATCH_MP th)) CONJUNCT2))),3,6,8,10,13,12,38,40,44,52,54,57,61,63,70;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(properly w) (b:A) x") MP_TAC),3,6,8,10,13,12,38,40,44,52,54,57,61,63,64,71;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,8,10,13,12,38,40,44,52,54,57,61,62;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = b")),3,6,8,10,13,12,38,40,44,52,54,57,58,60;
                          ~(fld l x /\
                            (!y.
                                 properly w y x
                                 ==> l x (f y) \/ l (f y) x))
                          ==> w b b
                          ==> l b b \/ l b b [72]
                          proof
                            assume ~(fld l x /\
                                     (!y.
                                          properly w y x
                                          ==> l x (f y) \/ l (f y) x)) [73];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,73;
                          w b
                          (if fld l x /\
                              (!y.
                                   properly w y x
                                   ==> l x (f y) \/ l (f y) x)
                           then x
                           else b)
                          ==> l b
                              (if fld l x /\
                                  (!y.
                                       properly w y x
                                       ==> l x (f y) \/ l (f y) x)
                               then x
                               else b) \/
                              l
                              (if fld l x /\
                                  (!y.
                                       properly w y x
                                       ==> l x (f y) \/ l (f y) x)
                               then x
                               else b)
                              b [74]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,6,8,10,13,12,38,40,44,52,54,56,72;
                          w b (f x) ==> l b (f x) \/ l (f x) b [75]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "x:A")))),3,6,8,10,13,12,38,40,44,52,54,74;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPEC (parse_term "x:A")
     (ASSUME (parse_term "!x:A. (w:A->A->bool) b (f x)")))),3,6,8,10,13,12,38,40,44,52,54,75;
                        (!x. l b (f x) \/ l (f x) b)
                        ==> (?P.
                                 chain l P /\
                                 (!Q.
                                      chain l Q /\ P SUBSET Q ==> Q = P)) [76]
                        proof
                          assume !x. l b (f x) \/ l (f x) b [77];
                          !y x. l (f x) (f y) \/ l (f y) (f x) [78]
                          proof
                            let y x be A;
                            x = y ==> l (f x) (f y) \/ l (f y) (f x) [79]
                            proof
                              assume x = y [80];
                              fld l (f y) [81]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,80;
                              l (f y) (f y) [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN MATCH_MP_TAC QOSET_REFL),3,6,8,10,13,12,38,40,44,52,54,77,80,81;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,80,82;
                            properly w x y
                            ==> l (f x) (f y) \/ l (f y) (f x) [83]
                            proof
                              assume properly w x y [84];
                              fld l y /\
                              (!y'.
                                   properly w y' y
                                   ==> l y (f y') \/ l (f y') y)
                              ==> l y (f x) \/ l (f x) y [85]
                              proof
                                assume fld l y /\
                                       (!y'.
                                            properly w y' y
                                            ==> l y (f y') \/
                                                l (f y') y) [86];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) (IMP_RES_THEN ACCEPT_TAC) CONJUNCT2)),3,6,8,10,13,12,38,40,44,52,54,77,84,86;
                              ~(fld l y /\
                                (!y'.
                                     properly w y' y
                                     ==> l y (f y') \/ l (f y') y))
                              ==> l b (f x) \/ l (f x) b [87]
                              proof
                                assume ~(fld l y /\
                                         (!y'.
                                              properly w y' y
                                              ==> l y (f y') \/
                                                  l (f y') y)) [88];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,84,88;
                              l
                              (if fld l y /\
                                  (!y'.
                                       properly w y' y
                                       ==> l y (f y') \/ l (f y') y)
                               then y
                               else b)
                              (f x) \/
                              l (f x)
                              (if fld l y /\
                                  (!y'.
                                       properly w y' y
                                       ==> l y (f y') \/ l (f y') y)
                               then y
                               else b) [89]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (TRY COND_CASES_TAC),3,6,8,10,13,12,38,40,44,52,54,77,84,85,87;
                              l (f y) (f x) \/ l (f x) (f y) [90]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "y:A")))),3,6,8,10,13,12,38,40,44,52,54,77,84,89;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [DISJ_SYM]),3,6,8,10,13,12,38,40,44,52,54,77,84,90;
                            properly w y x
                            ==> l (f x) (f y) \/ l (f y) (f x) [91]
                            proof
                              assume properly w y x [92];
                              fld l x /\
                              (!y.
                                   properly w y x
                                   ==> l x (f y) \/ l (f y) x)
                              ==> l x (f y) \/ l (f y) x [93]
                              proof
                                assume fld l x /\
                                       (!y.
                                            properly w y x
                                            ==> l x (f y) \/ l (f y) x) [94];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) (IMP_RES_THEN ACCEPT_TAC) CONJUNCT2)),3,6,8,10,13,12,38,40,44,52,54,77,92,94;
                              ~(fld l x /\
                                (!y.
                                     properly w y x
                                     ==> l x (f y) \/ l (f y) x))
                              ==> l b (f y) \/ l (f y) b [95]
                              proof
                                assume ~(fld l x /\
                                         (!y.
                                              properly w y x
                                              ==> l x (f y) \/
                                                  l (f y) x)) [96];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,92,96;
                              l
                              (if fld l x /\
                                  (!y.
                                       properly w y x
                                       ==> l x (f y) \/ l (f y) x)
                               then x
                               else b)
                              (f y) \/
                              l (f y)
                              (if fld l x /\
                                  (!y.
                                       properly w y x
                                       ==> l x (f y) \/ l (f y) x)
                               then x
                               else b) [97]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (TRY COND_CASES_TAC),3,6,8,10,13,12,38,40,44,52,54,77,92,93,95;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "x:A")))),3,6,8,10,13,12,38,40,44,52,54,77,92,97;
                            x = y \/ properly w x y \/ properly w y x
                            ==> l (f x) (f y) \/ l (f y) (f x) [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)),3,6,8,10,13,12,38,40,44,52,54,77,79,83,91;
                            (fld w x /\ fld w y
                             ==> x = y \/
                                 properly w x y \/
                                 properly w y x)
                            ==> l (f x) (f y) \/ l (f y) (f x) [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,98;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"]))
  WOSET_TOTAL_LT),3,6,8,10,13,12,38,40,44,52,54,77,99;
                          !x y. l (f x) (f y) \/ l (f y) (f x) [100]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,6,8,10,13,12,38,40,44,52,54,77,78;
                          (!x y. l (f x) (f y) \/ l (f y) (f x))
                          ==> (?P.
                                   chain l P /\
                                   (!Q.
                                        chain l Q /\ P SUBSET Q
                                        ==> Q = P)) [101]
                          proof
                            assume !x y. l (f x) (f y) \/ l (f y) (f x) [102];
                            !y x.
                                (?x'. x = f x') /\ (?x. y = f x)
                                ==> l x y \/ l y x [103]
                            proof
                              let y x be A;
                              !x'. l (f x') (f x) \/ l (f x) (f x') [104]
                              proof
                                let x' be A;
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,102;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN (CHOOSE_THEN SUBST1_TAC))),3,6,8,10,13,12,38,40,44,52,54,77,102,104;
                            !x y.
                                (?x'. x = f x') /\ (?x. y = f x)
                                ==> l x y \/ l y x [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,103;
                            chain l (\y. ?x. y = f x) [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN]),3,6,8,10,13,12,38,40,44,52,54,77,102,105;
                            chain l (\y. ?x. y = f x)
                            ==> chain l (\y. ?x. y = f x) /\
                                (!Q.
                                     chain l Q /\
                                     (\y. ?x. y = f x) SUBSET Q
                                     ==> Q = (\y. ?x. y = f x)) [107]
                            proof
                              assume chain l (\y. ?x. y = f x) [108];
                              !Q.
                                  chain l Q /\
                                  (\y. ?x. y = f x) SUBSET Q
                                  ==> Q = (\y. ?x. y = f x) [109]
                              proof
                                let Q be A->bool;
                                (\y. ?x. y = f x) SUBSET Q
                                ==> chain l Q
                                ==> Q = (\y. ?x. y = f x) [110]
                                proof
                                  assume (\y. ?x. y = f x) SUBSET Q [111];
                                  assume chain l Q [112];
                                  !z. Q z = (\y. ?x. y = f x) z [113]
                                  proof
                                    let z be A;
                                    Q z ==> (\y. ?x. y = f x) z [114]
                                    proof
                                      assume Q z [115];
                                      l z z ==> (?y. l z y \/ l y z) [116]
                                      proof
                                        assume l z z [117];
                                        l z z \/ l z z [118]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,117;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:A")),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,117,118;
                                      (Q z /\ Q z ==> l z z \/ l z z)
                                      ==> fld l z [119]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,116;
                                      (!x y.
                                           Q x /\ Q y
                                           ==> l x y \/ l y x)
                                      ==> fld l z [120]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "z:A"; parse_term "z:A"]))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,119;
                                      chain l Q ==> fld l z [121]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN]),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,120;
                                      fld l z [122]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "chain(l:A->A->bool) Q")),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,121;
                                      !y.
                                          properly w y z
                                          ==> l z (f y) \/ l (f y) z [123]
                                      proof
                                        let y be A;
                                        properly w y z
                                        ==> l z (f y) \/ l (f y) z [124]
                                        proof
                                          assume properly w y z [125];
                                          f y = f y [126]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REFL_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125;
                                          ?x'. f y = f x' [127]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:A")),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,126;
                                          Q (f y) [128]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET_PRED]))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,127;
                                          Q z /\ Q (f y) [129]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,128;
                                          (Q z /\ Q (f y)
                                           ==> l z (f y) \/ l (f y) z)
                                          ==> l z (f y) \/ l (f y) z [130]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,129;
                                          (!x y.
                                               Q x /\ Q y
                                               ==> l x y \/ l y x)
                                          ==> l z (f y) \/ l (f y) z [131]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "z:A"; parse_term "(f:A->A) y"]))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,130;
                                          chain l Q
                                          ==> l z (f y) \/ l (f y) z [132]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN]),3,6,8,10,13,12,38,40,44,52,54,77,102,108,111,115,125,131;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "chain(l:A->A->bool) Q")),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,125,132;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,124;
                                      fld l z /\
                                      (!y.
                                           properly w y z
                                           ==> l z (f y) \/ l (f y) z) [133]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,122,123;
                                      z =
                                      (if fld l z /\
                                          (!y.
                                               properly w y z
                                               ==> l z (f y) \/
                                                   l (f y) z)
                                       then z
                                       else b) [134]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "fld(l:A->A->bool) z /\\\n                  !y. (properly w) y z ==> l z (f y) \\/ l (f y) z")
  (fun th -> REWRITE_TAC [th])),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,133;
                                      z = f z [135]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) SUBST1_TAC SYM) (SPEC (parse_term "z:A")))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,134;
                                      ?x. z = f x [136]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "z:A")),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,135;
                                    qed
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,115,136;
                                    !z. (\y. ?x. y = f x) z ==> Q z [137]
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM SUBSET_PRED])),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111;
                                    (\y. ?x. y = f x) z ==> Q z [138]
                                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "z:A"), (parse_term "z:A")))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,137;
                                  qed
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC)),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,114,138;
                                  !x. Q x = (\y. ?x. y = f x) x [139]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A"))),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,113;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),3,6,8,10,13,12,38,40,44,52,54,77,102,108,112,111,139;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,108,110;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,13,12,38,40,44,52,54,77,102,108,109;
                            chain l (\y. ?x. y = f x) /\
                            (!Q.
                                 chain l Q /\
                                 (\y. ?x. y = f x) SUBSET Q
                                 ==> Q = (\y. ?x. y = f x)) [140] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "chain(l:A->A->bool)(\\y. ?x:A. y = f x)")
  ASSUME_TAC),3,6,8,10,13,12,38,40,44,52,54,77,102,106,107;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\y:A. ?x:A. y = f(x)")),3,6,8,10,13,12,38,40,44,52,54,77,102,140;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y. l((f:A->A) x) (f y) \\/ l(f y) (f x)")
  ASSUME_TAC),3,6,8,10,13,12,38,40,44,52,54,77,100,101;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A. (l:A->A->bool) b (f x) \\/ l (f x) b")
  ASSUME_TAC),3,6,8,10,13,12,38,40,44,52,54,55,76;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) (ANTE_RES_THEN ((o) ASSUME_TAC GEN_ALL)) SPEC_ALL)),3,6,8,10,13,12,38,40,44,52,53;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:A. fld(l:A->A->bool) (f x)") ASSUME_TAC),3,6,8,10,13,12,38,40,44,45,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(f:A->A) b = b") ASSUME_TAC),3,6,8,10,13,12,38,40,42,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN (IMP_RES_THEN ASSUME_TAC) QOSET_REFL),3,6,8,10,13,12,38,39;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?f. !x. f x = if fld(l) x /\\\n                      !y. properly w  y x ==> l x (f y) \\/ l (f y) x\n                   then (x:A) else b")
  ((o) CHOOSE_TAC GSYM)),3,6,8,10,13,12,36,37;
            (?x. fld l x /\ (!y. fld l y ==> w x y))
            ==> (?P.
                     chain l P /\
                     (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [141]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),3,6,8,10,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,10,141;
          ~(?x. fld l x)
          ==> ((?x. fld l x)
               ==> (?x. fld l x /\ (!y. fld l y ==> w x y)))
          ==> (?P.
                   chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [142]
          proof
            assume ~(?x. fld l x) [143];
            (!x. ~fld l x)
            ==> (?P.
                     chain l P /\
                     (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [144]
            proof
              assume !x. ~fld l x [145];
              !Q. (!x y. Q x /\ Q y ==> l x y \/ l y x) ==> Q = (\x. F) [146]
              proof
                let Q be A->bool;
                !u. ~ ~Q u ==> ~(!x y. Q x /\ Q y ==> l x y \/ l y x) [147]
                proof
                  let u be A;
                  Q u ==> ~(!x y. Q x /\ Q y ==> l x y \/ l y x) [148]
                  proof
                    assume Q u [149];
                    (!x. l x x = fld l x)
                    ==> (Q u /\ Q u ==> l u u \/ l u u)
                    ==> F [150]
                    proof
                      assume !x. l x x = fld l x [151];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,8,143,145,149,151;
                    (Q u /\ Q u ==> l u u \/ l u u) ==> F [152]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (IMP_RES_THEN ((o) ASSUME_TAC GSYM) QOSET_FLDEQ),3,6,8,143,145,149,150;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "u:A"; parse_term "u:A"]))),3,6,8,143,145,149,152;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),3,6,8,143,145,148;
                ~(!x. ~Q x) ==> ~(!x y. Q x /\ Q y ==> l x y \/ l y x) [153] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "u:A") MP_TAC)
     (GEN_REWRITE_RULE I [NOT_FORALL_THM]))),3,6,8,143,145,147;
                ~(!x. Q x = (\x. F) x)
                ==> ~(!x y. Q x /\ Q y ==> l x y \/ l y x) [154]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,6,8,143,145,153;
                (!x y. Q x /\ Q y ==> l x y \/ l y x)
                ==> (!x. Q x = (\x. F) x) [155]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV)),3,6,8,143,145,154;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [FUN_EQ_THM]),3,6,8,143,145,155;
              chain l (\x. F) /\
              (!Q. chain l Q /\ (\x. F) SUBSET Q ==> Q = (\x. F)) [156]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN; SUBSET_PRED]),3,6,8,143,145,146;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:A. F")),3,6,8,143,145,156;
            ?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P) [157]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),3,6,8,143,144;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,143,157;
          ((?x. fld l x) ==> (?x. fld l x /\ (!y. fld l y ==> w x y)))
          ==> (?P.
                   chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [158]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x:A. fld(l) x")),3,6,8,9,142;
          ((!x. fld l x ==> fld w x) /\ (?x. fld l x)
           ==> (?x. fld l x /\ (!y. fld l y ==> w x y)))
          ==> (?P.
                   chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [159]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,8,158;
          ((!x. (\x. fld l x) x ==> fld w x) /\ (?x. (\x. fld l x) x)
           ==> (?x. (\x. fld l x) x /\ (!y. (\x. fld l x) y ==> w x y)))
          ==> (?P.
                   chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [160]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (BETA_TAC)),3,6,8,159;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (IMP_RES_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. fld(l) x"))) WOSET_WELL),3,6,8,160;
        (!x. fld w x = T)
        ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [161]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),3,6,7;
        (!x. fld w x = (\x. T) x)
        ==> (?P. chain l P /\ (!Q. chain l Q /\ P SUBSET Q ==> Q = P)) [162]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),3,6,161;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM]),3,6,162;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (X_CHOOSE_THEN (parse_term "w:A->A->bool") MP_TAC
  (SPEC (parse_term "\\x:A. T") WO)),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ======================================================================== *)
(* (4) HAUSDORFF MAXIMAL PRINCIPLE ==> ZORN'S LEMMA                         *)
(* The version for qosets (preorders) is proved first as ZL_STRONG.         *)
(* ======================================================================== *)

let ZL_STRONG = Miz3_inline.prove
 (`!l:A->A->bool.
        qoset l /\
        (!c. chain(l) c ==> ?y. y IN fld(l) /\ !x. x IN c ==> l x y)
        ==> ?y. y IN fld(l) /\ !x. l y x ==> l x y`,
  ("@binding:Library/wo.ml:1493:4:ZL_STRONG:0", {miz|!(l:A->A->bool). (qoset l /\
(forall c.
     chain l c
     ==> (exists y. y IN fld l /\ (forall x. x IN c ==> l x y)))
==> (exists y. y IN fld l /\ (forall x. l y x ==> l x y)))
proof
  (!(l :A->A->bool).
   qoset l /\
   (forall c.
        chain l c ==> (exists y. fld l y /\ (forall x. c x ==> l x y)))
   ==> (exists y. fld l y /\ (forall x. l y x ==> l x y))) [sufficient]
  proof
    let l be A->A->bool;
    assume qoset l /\
    (forall c.
         chain l c ==> (exists y. fld l y /\ (forall x. c x ==> l x y))) [hyp];
    qoset l [part] by MESON_TAC, hyp;
    forall c.
        chain l c ==> (exists y. fld l y /\ (forall x. c x ==> l x y)) [part2] by MESON_TAC, hyp;
    now [sufficient2]
      let M be A->bool;
      assume chain l M [hyp2];
      assume forall Q. chain l Q /\ M SUBSET Q ==> Q = M [hyp3];
      thus exists y. fld l y /\ (forall x. l y x ==> l x y)
      proof
        now [sufficient6]
          let m be A;
          assume fld l m [hyp4];
          assume forall x. M x ==> l x m [hyp5];
          thus exists y. fld l y /\ (forall x. l y x ==> l x y)
          proof
            take m;
            now [sufficient8]
              let z be A;
              thus l m z ==> l z m
              proof
                assume l m z [hyp6];
                chain l (\x. M x \/ x = z) [first]
                proof
                  forall x y. (M x \/ x = z) /\ (M y \/ y = z) ==> l x y \/ l y x [sufficient9]
                  proof
                    let x y be A;
                    now [branch]
                      assume M x [hyp7];
                      assume M y [hyp8];
                      thus l x y \/ l y x
                      proof
                        (forall x y. M x /\ M y ==> l x y \/ l y x) ==> l x y \/ l y x [sufficient11] by (DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []), part, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                        chain l M ==> l x y \/ l y x [sufficient10] by REWRITE_TAC [chain; IN], sufficient11;
                      qed by MATCH_MP_TAC, sufficient10, hyp2;
                    end;
                    now [branch2]
                      assume M x [hyp9];
                      assume y = z [hyp10];
                      thus l x y \/ l y x
                      proof
                        exists y. l x y /\ l y z [sufficient14]
                        proof
                          take m;
                          l x m [sufficient15] by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp9, hyp10;
                        qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp9, hyp10, sufficient15;
                        l x z [sufficient13] by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP QOSET_TRANS)), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp9, hyp10, sufficient14;
                        l x z \/ l z x [sufficient12] by DISJ1_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp9, hyp10, sufficient13;
                      qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp9, hyp10, sufficient12;
                    end;
                    now [branch3]
                      assume x = z [hyp11];
                      assume M y [hyp12];
                      thus l x y \/ l y x
                      proof
                        exists y'. l y y' /\ l y' z [sufficient18]
                        proof
                          take m;
                          l y m [sufficient19] by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp11, hyp12;
                        qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp11, hyp12, sufficient19;
                        l y z [sufficient17] by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP QOSET_TRANS)), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp11, hyp12, sufficient18;
                        l z y \/ l y z [sufficient16] by DISJ2_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp11, hyp12, sufficient17;
                      qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp11, hyp12, sufficient16;
                    end;
                    now [branch4]
                      assume x = z [hyp13];
                      assume y = z [hyp14];
                      thus l x y \/ l y x
                      proof
                        exists y. l z y \/ l y z [sufficient22]
                        proof
                          take m;
                        qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14;
                        fld l z [sufficient21] by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient22;
                        l z z [sufficient20] by FIRST_ASSUM ((o) MATCH_MP_TAC (MATCH_MP QOSET_REFL)), part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient21;
                      qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6, hyp13, hyp14, sufficient20;
                    end;
                  qed by DISCH_THEN (CONJUNCTS_THEN DISJ_CASES_TAC), part, hyp2, hyp3, hyp4, hyp5, hyp6, branch, branch2, branch3, branch4;
                qed by REWRITE_TAC [chain; IN], sufficient9;
                chain l (\x. M x \/ x = z) ==> l z m [second]
                proof
                  M SUBSET (\x. M x \/ x = z) [first2]
                  proof
                    forall x. M x ==> M x \/ x = z [sufficient23]
                    proof
                      let x be A;
                    qed by DISCH_THEN (fun th -> REWRITE_TAC [th]), part, hyp2, hyp3, hyp4, hyp5, hyp6;
                  qed by REWRITE_TAC [SUBSET_PRED], sufficient23;
                  M SUBSET (\x. M x \/ x = z) ==> chain l (\x. M x \/ x = z) ==> l z m [second2] by ASM_MESON_TAC [], part, hyp2, hyp3, hyp4, hyp5, hyp6;
                qed by SUBGOAL_THEN `M SUBSET (\x:A. M x \/ x = z)` MP_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, first2, second2;
              qed by SUBGOAL_THEN `chain(l) (\x:A. M x \/ x = z)` MP_TAC, part, hyp2, hyp3, hyp4, hyp5, hyp6, first, second;
            end;
            forall x. l m x ==> l x m [sufficient7] by X_GEN_TAC `z:A`, part, hyp2, hyp3, hyp4, hyp5, sufficient8;
          qed by ASM_REWRITE_TAC [], part, hyp2, hyp3, hyp4, hyp5, sufficient7;
        end;
        (exists y. fld l y /\ (forall x. M x ==> l x y))
        ==> (exists y. fld l y /\ (forall x. l y x ==> l x y)) [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC), part, hyp2, hyp3, sufficient6;
        (chain l M ==> (exists y. fld l y /\ (forall x. M x ==> l x y)))
        ==> (exists y. fld l y /\ (forall x. l y x ==> l x y)) [sufficient4] by ASM_REWRITE_TAC [], part, hyp2, hyp3, sufficient5;
        (forall c.
             chain l c ==> (exists y. fld l y /\ (forall x. c x ==> l x y)))
        ==> (exists y. fld l y /\ (forall x. l y x ==> l x y)) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `M:A->bool`)), part, hyp2, hyp3, sufficient4;
      qed by MATCH_MP_TAC, sufficient3, part2;
    end;
  qed by FIRST_ASSUM
    ((o) (X_CHOOSE_THEN `M:A->bool` STRIP_ASSUME_TAC)
       (MATCH_MP HP)), part, part2, sufficient2;
qed by REWRITE_TAC [IN], sufficient;
|miz}));;

let ZL = Miz3_inline.prove
 (`!l:A->A->bool.
        poset l /\
        (!P. chain(l) P ==> ?y. fld(l) y /\ !x. P x ==> l x y)
        ==> ?y. fld(l) y /\ !x. l y x ==> y = x`,
  ("@binding:Library/wo.ml:1527:4:ZL:0", {miz|!(l:A->A->bool). (poset l /\
(forall P.
     chain l P ==> (exists y. fld l y /\ (forall x. P x ==> l x y)))
==> (exists y. fld l y /\ (forall x. l y x ==> y = x)))
proof
  let l be A->A->bool;
  assume poset l /\
  (forall P.
       chain l P ==> (exists y. fld l y /\ (forall x. P x ==> l x y))) [hyp];
  (qoset l /\
   (forall c.
        chain l c ==> (exists y. fld l y /\ (forall x. c x ==> l x y)))
   ==> (exists y. fld l y /\ (forall x. l y x ==> l x y)))
  ==> (exists y. fld l y /\ (forall x. l y x ==> y = x)) [sufficient] by (ASM_SIMP_TAC [POSET_IMP_QOSET] THEN ASM_MESON_TAC [POSET_ANTISYM]), hyp;
qed by MP_TAC (REWRITE_RULE [IN] (ISPEC `l:A->A->bool` ZL_STRONG)), hyp, sufficient;
|miz}));;

(* ======================================================================== *)
(* (5) ZORN'S LEMMA ==> KURATOWSKI'S LEMMA                                  *)
(* ======================================================================== *)

let KL_POSET_LEMMA = Miz3_inline.prove
 (`poset (\ c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain(l:A->A->bool) c2)`,
  ("@binding:Library/wo.ml:1540:4:KL_POSET_LEMMA:0", {miz|parameter C be A->bool;
parameter l be A->A->bool;
poset (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2)
proof
  forall x.
      fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) x
      ==> C SUBSET x /\ x SUBSET x /\ chain l x [branch]
  proof
    now [sufficient2]
      let P be A->bool;
      thus fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) P
      ==> C SUBSET P /\ P SUBSET P /\ chain l P
      proof
        now [first]
          let Q be A->bool;
          assume C SUBSET P [hyp];
          assume P SUBSET Q [hyp2];
          assume chain l Q [hyp3];
          thus C SUBSET P /\ P SUBSET P /\ chain l P
          proof
            exists s. chain l s /\ P SUBSET s [sufficient5]
            proof
              take Q;
            qed by ASM_REWRITE_TAC [], hyp2, hyp3;
            chain l P [sufficient4] by MATCH_MP_TAC CHAIN_SUBSET, sufficient5;
          qed by ASM_REWRITE_TAC [SUBSET_REFL], hyp, hyp2, hyp3, sufficient4;
        end;
        now [second]
          let Q be A->bool;
          assume C SUBSET Q [hyp4];
          assume Q SUBSET P [hyp5];
          assume chain l P [hyp6];
          thus C SUBSET P /\ P SUBSET P /\ chain l P
          proof
            exists t. C SUBSET t /\ t SUBSET P [sufficient7]
            proof
              take Q;
            qed by ASM_REWRITE_TAC [], hyp4, hyp5;
            C SUBSET P [sufficient6] by MATCH_MP_TAC SUBSET_TRANS, sufficient7;
          qed by ASM_REWRITE_TAC [SUBSET_REFL], hyp4, hyp5, hyp6, sufficient6;
        end;
        (exists y.
             C SUBSET P /\ P SUBSET y /\ chain l y \/
             C SUBSET y /\ y SUBSET P /\ chain l P)
        ==> C SUBSET P /\ P SUBSET P /\ chain l P [sufficient3] by DISCH_THEN (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC), first, second;
      qed by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD], sufficient3;
    end;
  qed by X_GEN_TAC `P:A->bool`, sufficient2;
  forall x y z.
      (C SUBSET x /\ x SUBSET y /\ chain l y) /\
      C SUBSET y /\
      y SUBSET z /\
      chain l z
      ==> C SUBSET x /\ x SUBSET z /\ chain l z [branch2]
  proof
    let x be A->bool;
    now [sufficient8]
      let Q be A->bool;
      thus forall z.
          (C SUBSET x /\ x SUBSET Q /\ chain l Q) /\
          C SUBSET Q /\
          Q SUBSET z /\
          chain l z
          ==> C SUBSET x /\ x SUBSET z /\ chain l z
      proof
        let z be A->bool;
        assume (C SUBSET x /\ x SUBSET Q /\ chain l Q) /\
        C SUBSET Q /\
        Q SUBSET z /\
        chain l z [hyp7];
        exists t. x SUBSET t /\ t SUBSET z [sufficient10]
        proof
          take Q;
        qed by ASM_REWRITE_TAC [], hyp7;
        x SUBSET z [sufficient9] by MATCH_MP_TAC SUBSET_TRANS, sufficient10;
      qed by ASM_REWRITE_TAC [], hyp7, sufficient9;
    end;
  qed by X_GEN_TAC `Q:A->bool`, sufficient8;
  forall x y.
      (C SUBSET x /\ x SUBSET y /\ chain l y) /\
      C SUBSET y /\
      y SUBSET x /\
      chain l x
      ==> x = y [branch3]
  proof
    let x y be A->bool;
    assume (C SUBSET x /\ x SUBSET y /\ chain l y) /\
    C SUBSET y /\
    y SUBSET x /\
    chain l x [hyp8];
    x SUBSET y /\ y SUBSET x [sufficient11] by ASM_REWRITE_TAC [], hyp8;
  qed by MATCH_MP_TAC SUBSET_ANTISYM, sufficient11;
  (forall x.
       fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) x
       ==> C SUBSET x /\ x SUBSET x /\ chain l x) /\
  (forall x y z.
       (C SUBSET x /\ x SUBSET y /\ chain l y) /\
       C SUBSET y /\
       y SUBSET z /\
       chain l z
       ==> C SUBSET x /\ x SUBSET z /\ chain l z) /\
  (forall x y.
       (C SUBSET x /\ x SUBSET y /\ chain l y) /\
       C SUBSET y /\
       y SUBSET x /\
       chain l x
       ==> x = y) [sufficient] by REPEAT CONJ_TAC, branch, branch2, branch3;
qed by REWRITE_TAC [poset; IN], sufficient;
|miz}));;

let KL = Miz3_inline.prove
 (`!l:A->A->bool. poset l ==>
        !C. chain(l) C ==>
            ?P. (chain(l) P /\ C SUBSET P) /\
                (!R. chain(l) R /\ P SUBSET R ==> (R = P))`,
  ("@binding:Library/wo.ml:1552:4:KL:0", {miz|(!(l :A->A->bool).
 poset l
 ==> (!C.
          chain l C
          ==> (?P.
                   (chain l P /\ C SUBSET P) /\
                   (!R. chain l R /\ P SUBSET R ==> R = P)))) [1]
proof
  !C (l :A->A->bool).
      chain (l :A->A->bool) C
      ==> poset (l :A->A->bool)
      ==> (?P.
               (chain (l :A->A->bool) P /\ C SUBSET P) /\
               (!R. chain (l :A->A->bool) R /\ P SUBSET R ==> R = P)) [2]
  proof
    let C be A->bool;
    let l be A->A->bool;
    assume chain l C [3];
    assume poset l [4];
    !P.
    chain (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) P
    ==> (?y.
       (C SUBSET y /\ y SUBSET y /\ chain l y) /\
       (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)) [5]
    proof
      let P be (A->bool)->bool;
      (!x y.
           P x /\ P y
           ==> C SUBSET x /\ x SUBSET y /\ chain l y \/
               C SUBSET y /\ y SUBSET x /\ chain l x)
      ==> (?y.
               (C SUBSET y /\ y SUBSET y /\ chain l y) /\
               (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)) [6]
      proof
        assume !x y.
                   P x /\ P y
                   ==> C SUBSET x /\ x SUBSET y /\ chain l y \/
                       C SUBSET y /\ y SUBSET x /\ chain l x [7];
        (?D. P D)
        ==> (?y.
                 (C SUBSET y /\ y SUBSET y /\ chain l y) /\
                 (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)) [8]
        proof
          assume ?D. P D [9];
          !D.
              P D
              ==> (C SUBSET UNIONS P /\ chain l (UNIONS P)) /\
                  (!x.
                       P x
                       ==> C SUBSET x /\
                           x SUBSET UNIONS P /\
                           chain l (UNIONS P)) [10]
          proof
            let D be A->bool;
            assume P D [11];
            chain l D
            ==> C SUBSET D
            ==> (C SUBSET UNIONS P /\ chain l (UNIONS P)) /\
                (!x.
                     P x
                     ==> C SUBSET x /\
                         x SUBSET UNIONS P /\
                         chain l (UNIONS P)) [12]
            proof
              assume chain l D [13];
              assume C SUBSET D [14];
              !x. C x ==> (?p. P p /\ p x) [15]
              proof
                let x be A;
                assume C x [16];
                D x [17]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET_PRED]))),4,3,7,9,11,14,13,16,16;
                P D /\ D x [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,9,11,14,13,16,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "D:A->bool")),4,3,7,9,11,14,13,16,18;
              C SUBSET UNIONS P [19]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_PRED; SUBSET_PRED]),4,3,7,9,11,14,13,15;
              !y x.
                  (?p. P p /\ p x) /\ (?p. P p /\ p y)
                  ==> l x y \/ l y x [20]
              proof
                let y x be A;
                !B A. P B /\ B y ==> P A /\ A x ==> l x y \/ l y x [21]
                proof
                  let B A be A->bool;
                  assume P B /\ B y [22];
                  assume P A /\ A x [23];
                  chain l B
                  ==> A SUBSET B
                  ==> C SUBSET A
                  ==> l x y \/ l y x [24]
                  proof
                    assume chain l B [25];
                    assume A SUBSET B [26];
                    assume C SUBSET A [27];
                    A x [28]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,9,11,14,13,23,22,27,26;
                    B x [29]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET_PRED]))),4,3,9,11,14,13,23,22,27,26,28;
                    B x /\ B y [30]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,11,14,13,23,22,27,26,29;
                    (!x y. B x /\ B y ==> l x y \/ l y x)
                    ==> l x y \/ l y x [31]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,9,11,14,13,23,22,27,26,30;
                    chain l B ==> l x y \/ l y x [32]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN]),4,3,9,11,14,13,23,22,27,26,31;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "chain(l:A->A->bool) B")),4,3,9,11,14,13,23,22,27,26,25,32;
                  chain l A
                  ==> B SUBSET A
                  ==> C SUBSET B
                  ==> l x y \/ l y x [33]
                  proof
                    assume chain l A [34];
                    assume B SUBSET A [35];
                    assume C SUBSET B [36];
                    B y [37]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,9,11,14,13,23,22,36,35;
                    A y [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET_PRED]))),4,3,9,11,14,13,23,22,36,35,37;
                    A x /\ A y [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,11,14,13,23,22,36,35,38;
                    (!x y. A x /\ A y ==> l x y \/ l y x)
                    ==> l x y \/ l y x [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,9,11,14,13,23,22,36,35,39;
                    chain l A ==> l x y \/ l y x [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN]),4,3,9,11,14,13,23,22,36,35,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "chain(l:A->A->bool) A")),4,3,9,11,14,13,23,22,36,35,34,41;
                  C SUBSET A /\ A SUBSET B /\ chain l B \/
                  C SUBSET B /\ B SUBSET A /\ chain l A
                  ==> l x y \/ l y x [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,3,9,11,14,13,23,22,24,33;
                  (P A /\ P B
                   ==> C SUBSET A /\ A SUBSET B /\ chain l B \/
                       C SUBSET B /\ B SUBSET A /\ chain l A)
                  ==> l x y \/ l y x [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,11,14,13,23,22,42;
                  (!x y.
                       P x /\ P y
                       ==> C SUBSET x /\ x SUBSET y /\ chain l y \/
                           C SUBSET y /\ y SUBSET x /\ chain l x)
                  ==> l x y \/ l y x [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "A:A->bool"; parse_term "B:A->bool"]))),4,3,9,11,14,13,23,22,43;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),4,3,7,9,11,14,13,23,22,44;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "A:A->bool"))
     (X_CHOOSE_TAC (parse_term "B:A->bool")))),4,3,7,9,11,14,13,21;
              !x y.
                  (?p. P p /\ p x) /\ (?p. P p /\ p y)
                  ==> l x y \/ l y x [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),4,3,7,9,11,14,13,20;
              chain l (UNIONS P) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [chain; IN; UNIONS_PRED]),4,3,7,9,11,14,13,45;
              chain l (UNIONS P)
              ==> C SUBSET UNIONS P
              ==> (!x.
                       P x
                       ==> C SUBSET x /\
                           x SUBSET UNIONS P /\
                           chain l (UNIONS P)) [47]
              proof
                assume chain l (UNIONS P) [48];
                assume C SUBSET UNIONS P [49];
                !X.
                    P X
                    ==> C SUBSET X /\
                        X SUBSET UNIONS P /\
                        chain l (UNIONS P) [50]
                proof
                  let X be A->bool;
                  P X
                  ==> C SUBSET X /\
                      X SUBSET UNIONS P /\
                      chain l (UNIONS P) [51]
                  proof
                    assume P X [52];
                    chain l X
                    ==> X SUBSET X
                    ==> C SUBSET X
                    ==> C SUBSET X /\
                        X SUBSET UNIONS P /\
                        chain l (UNIONS P) [53]
                    proof
                      assume chain l X [54];
                      assume X SUBSET X [55];
                      assume C SUBSET X [56];
                      !x. X x ==> (?p. P p /\ p x) [57]
                      proof
                        let x be A;
                        assume X x [58];
                        P X /\ X x [59]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,9,11,14,13,49,48,52,56,55,54,58;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "X:A->bool")),4,3,7,9,11,14,13,49,48,52,56,55,54,58,59;
                      X SUBSET UNIONS P [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_PRED; SUBSET_PRED]),4,3,7,9,11,14,13,49,48,52,56,55,54,57;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,9,11,14,13,49,48,52,56,55,54,60;
                    (P X ==> C SUBSET X /\ X SUBSET X /\ chain l X)
                    ==> C SUBSET X /\
                        X SUBSET UNIONS P /\
                        chain l (UNIONS P) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (IMP_RES_THEN STRIP_ASSUME_TAC)),4,3,7,9,11,14,13,49,48,52,53;
                    (P X /\ P X
                     ==> C SUBSET X /\ X SUBSET X /\ chain l X \/
                         C SUBSET X /\ X SUBSET X /\ chain l X)
                    ==> C SUBSET X /\
                        X SUBSET UNIONS P /\
                        chain l (UNIONS P) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,7,9,11,14,13,49,48,52,61;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (SPECL [parse_term "X:A->bool"; parse_term "X:A->bool"]))),4,3,7,9,11,14,13,49,48,52,62;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,9,11,14,13,49,48,51;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "X:A->bool")),4,3,7,9,11,14,13,49,48,50;
              C SUBSET UNIONS P /\ chain l (UNIONS P)
              ==> (!x.
                       P x
                       ==> C SUBSET x /\
                           x SUBSET UNIONS P /\
                           chain l (UNIONS P)) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,9,11,14,13,47;
              C SUBSET UNIONS P /\
              chain l (UNIONS P) /\
              (C SUBSET UNIONS P /\ chain l (UNIONS P)
               ==> (!x.
                        P x
                        ==> C SUBSET x /\
                            x SUBSET UNIONS P /\
                            chain l (UNIONS P))) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,7,9,11,14,13,19,46,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "a /\\ b /\\ (a /\\ b ==> c) ==> (a /\\ b) /\\ c"))),4,3,7,9,11,14,13,64;
            C SUBSET D /\ chain l D
            ==> (C SUBSET UNIONS P /\ chain l (UNIONS P)) /\
                (!x.
                     P x
                     ==> C SUBSET x /\
                         x SUBSET UNIONS P /\
                         chain l (UNIONS P)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,7,9,11,12;
            (P D /\ P D
             ==> C SUBSET D /\ D SUBSET D /\ chain l D \/
                 C SUBSET D /\ D SUBSET D /\ chain l D)
            ==> (C SUBSET UNIONS P /\ chain l (UNIONS P)) /\
                (!x.
                     P x
                     ==> C SUBSET x /\
                         x SUBSET UNIONS P /\
                         chain l (UNIONS P)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "(P:(A->bool)->bool) D"); SUBSET_REFL]),4,3,7,9,11,65;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (SPECL [parse_term "D:A->bool"; parse_term "D:A->bool"]))),4,3,7,9,11,66;
          (C SUBSET UNIONS P /\ chain l (UNIONS P)) /\
          (!x.
               P x
               ==> C SUBSET x /\
                   x SUBSET UNIONS P /\
                   chain l (UNIONS P)) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (X_CHOOSE_TAC (parse_term "D:A->bool"))),4,3,7,9,10;
          (C SUBSET UNIONS P /\
           UNIONS P SUBSET UNIONS P /\
           chain l (UNIONS P)) /\
          (!x.
               P x
               ==> C SUBSET x /\
                   x SUBSET UNIONS P /\
                   chain l (UNIONS P)) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_REFL]),4,3,7,9,67;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIONS(P) :A->bool")),4,3,7,9,68;
        ~(?D. P D)
        ==> (?y.
                 (C SUBSET y /\ y SUBSET y /\ chain l y) /\
                 (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)) [69]
        proof
          assume ~(?D. P D) [70];
          (!D. ~P D)
          ==> (C SUBSET C /\ C SUBSET C /\ chain l C) /\
              (!x. P x ==> C SUBSET x /\ x SUBSET C /\ chain l C) [71]
          proof
            assume !D. ~P D [72];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),4,3,7,70,72;
          (C SUBSET C /\ C SUBSET C /\ chain l C) /\
          (!x. P x ==> C SUBSET x /\ x SUBSET C /\ chain l C) [73]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),4,3,7,70,71;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "C:A->bool")),4,3,7,70,73;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?D:A->bool. P D")),4,3,7,8,69;
      (!x y.
           x IN P /\ y IN P
           ==> (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) x y \/
               (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y x)
      ==> (?y.
               (C SUBSET y /\ y SUBSET y /\ chain l y) /\
               (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)) [74]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN])),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [chain]),4,3,74;
    !D.
    (!x. C SUBSET D /\ D SUBSET x /\ chain l x ==> D = x)
    ==> chain l D
    ==> D SUBSET D
    ==> C SUBSET D
    ==> (?P.
       (chain l P /\ C SUBSET P) /\
       (!R. chain l R /\ P SUBSET R ==> R = P)) [75]
    proof
      let D be A->bool;
      assume !x. C SUBSET D /\ D SUBSET x /\ chain l x ==> D = x [76];
      assume chain l D [77];
      assume D SUBSET D [78];
      assume C SUBSET D [79];
      !R. D SUBSET R ==> chain l R ==> R = D [80]
      proof
        let R be A->bool;
        assume D SUBSET R [81];
        assume chain l R [82];
        C SUBSET D /\ D SUBSET R /\ chain l R [83]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,79,78,77,76,82,81;
        D = R [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,79,78,77,76,82,81,83;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,79,78,77,76,82,81,84;
      !R. chain l R /\ D SUBSET R ==> R = D [85]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,79,78,77,76,80;
      (chain l D /\ C SUBSET D) /\
      (!R. chain l R /\ D SUBSET R ==> R = D) [86]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,79,78,77,76,85;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "D:A->bool")),4,3,79,78,77,76,86;
    (?y.
    (C SUBSET y /\ y SUBSET y /\ chain l y) /\
    (!x. C SUBSET y /\ y SUBSET x /\ chain l x ==> y = x))
    ==> (?P.
    (chain l P /\ C SUBSET P) /\ (!R. chain l R /\ P SUBSET R ==> R = P)) [87]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "D:A->bool") STRIP_ASSUME_TAC)),4,3,75;
    ((!P.
    chain (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) P
    ==> (?y.
         (C SUBSET y /\ y SUBSET y /\ chain l y) /\
         (!x. P x ==> C SUBSET x /\ x SUBSET y /\ chain l y)))
    ==> (?y.
    (C SUBSET y /\ y SUBSET y /\ chain l y) /\
    (!x. C SUBSET y /\ y SUBSET x /\ chain l x ==> y = x)))
    ==> (?P.
    (chain l P /\ C SUBSET P) /\ (!R. chain l R /\ P SUBSET R ==> R = P)) [88] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o)
     ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t]))
        (funpow 2 ((o) fst dest_imp))) snd)),4,3,5,87;
    (poset (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) /\
    (!P.
    chain (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) P
    ==> (?y.
         fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y /\
         (!x. P x ==> (\c2. C SUBSET x /\ x SUBSET c2 /\ chain l c2) y)))
    ==> (?y.
    fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y /\
    (!x. (\c2. C SUBSET y /\ y SUBSET c2 /\ chain l c2) x ==> y = x)))
    ==> (?P.
    (chain l P /\ C SUBSET P) /\ (!R. chain l R /\ P SUBSET R ==> R = P)) [89]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [KL_POSET_LEMMA; MATCH_MP POSET_FLDEQ KL_POSET_LEMMA])),4,3,88;
    (poset (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) /\
    (!P.
    chain (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) P
    ==> (?y.
         fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y /\
         (!x.
              P x
              ==> (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) x
                  y)))
    ==> (?y.
    fld (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y /\
    (!x.
         (\c1 c2. C SUBSET c1 /\ c1 SUBSET c2 /\ chain l c2) y x
         ==> y = x)))
    ==> (?P.
    (chain l P /\ C SUBSET P) /\ (!R. chain l R /\ P SUBSET R ==> R = P)) [90]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (PBETA_TAC)),4,3,89;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPEC
     (parse_term
        "\\c1 c2. C SUBSET c1 /\\ c1 SUBSET c2 /\\\n                          chain(l:A->A->bool) c2")
     ZL)),4,3,90;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of Zorn's Lemma for restriction of subset lattice.           *)
(* ------------------------------------------------------------------------- *)

let POSET_RESTRICTED_SUBSET = Miz3_inline.prove
 (`!P. poset(\x y. P(x) /\ P(y) /\ x SUBSET y)`,
  ("@binding:Library/wo.ml:1609:4:POSET_RESTRICTED_SUBSET:0", {miz|!(P:(?150147->bool)->bool). (poset (\x y. P x /\ P y /\ x SUBSET y))
proof
  let P be (?150147->bool)->bool;
  (forall x.
       (exists y. P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x)
       ==> P x /\ P x /\ x SUBSET x) /\
  (forall x y z.
       (P x /\ P y /\ x SUBSET y) /\ P y /\ P z /\ y SUBSET z
       ==> P x /\ P z /\ x SUBSET z) /\
  (forall x y.
       (P x /\ P y /\ x SUBSET y) /\ P y /\ P x /\ y SUBSET x ==> x = y) [sufficient] by (REWRITE_TAC [SUBSET; EXTENSION] THEN MESON_TAC []);
qed by REWRITE_TAC [poset; IN; REWRITE_RULE [IN] IN_FLD], sufficient;
|miz}));;

let FLD_RESTRICTED_SUBSET = Miz3_inline.prove
 (`!P. fld(\ x y. P(x) /\ P(y) /\ x SUBSET y) = P`,
  ("@binding:Library/wo.ml:1615:4:FLD_RESTRICTED_SUBSET:0", {miz|!(P:(?150170->bool)->bool). (fld (\x y. P x /\ P y /\ x SUBSET y) = P)
proof
  (!(P :(?150170->bool)->bool).
   forall x.
       (exists y. P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x) <=>
       P x) [sufficient] by MESON_TAC [SUBSET_REFL];
qed by REWRITE_TAC [REWRITE_RULE [IN] IN_FLD; FORALL_PAIR_THM; FUN_EQ_THM], sufficient;
|miz}));;

let ZL_SUBSETS = Miz3_inline.prove
 (`!P. (!c. (!x. x IN c ==> P x) /\
            (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
            ==> ?z. P z /\ (!x. x IN c ==> x SUBSET z))
       ==> ?a:A->bool. P a /\ (!x. P x /\ a SUBSET x ==> (a = x))`,
  ("@binding:Library/wo.ml:1620:4:ZL_SUBSETS:0", {miz|!(P:(A->bool)->bool). ((forall c.
     (forall x. x IN c ==> P x) /\
     (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
     ==> (exists z. P z /\ (forall x. x IN c ==> x SUBSET z)))
==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)))
proof
  let P be (A->bool)->bool;
  ((forall c.
        (forall x. c x ==> P x) /\
        (forall x y. c x /\ c y ==> x SUBSET y \/ y SUBSET x)
        ==> (exists z. P z /\ (forall x. c x ==> x SUBSET z)))
   ==> (forall P'.
            (forall x y.
                 P' x /\ P' y
                 ==> P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x)
            ==> (exists y.
                     P y /\ (forall x. P' x ==> P x /\ P y /\ x SUBSET y)))) /\
  ((exists y. P y /\ (forall x. P y /\ P x /\ y SUBSET x ==> y = x))
   ==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x))) [sufficient4]
  proof
    thus (forall c.
         (forall x. c x ==> P x) /\
         (forall x y. c x /\ c y ==> x SUBSET y \/ y SUBSET x)
         ==> (exists z. P z /\ (forall x. c x ==> x SUBSET z)))
    ==> (forall P'.
             (forall x y.
                  P' x /\ P' y
                  ==> P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x)
             ==> (exists y.
                      P y /\ (forall x. P' x ==> P x /\ P y /\ x SUBSET y)))
    proof
      forall c.
          ((forall x. c x ==> P x) /\
           (forall x y. c x /\ c y ==> x SUBSET y \/ y SUBSET x)
           ==> (exists z. P z /\ (forall x. c x ==> x SUBSET z)))
          ==> (forall x y.
                   c x /\ c y
                   ==> P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x)
          ==> (exists y. P y /\ (forall x. c x ==> P x /\ P y /\ x SUBSET y)) [sufficient5] by MESON_TAC [];
    qed by MATCH_MP_TAC MONO_FORALL, sufficient5;
    thus (exists y. P y /\ (forall x. P y /\ P x /\ y SUBSET x ==> y = x))
    ==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)) by MESON_TAC [];
  end;
  ((forall P'.
        (forall x y.
             P' x /\ P' y
             ==> P x /\ P y /\ x SUBSET y \/ P y /\ P x /\ y SUBSET x)
        ==> (exists y.
                 P y /\ (forall x. P' x ==> P x /\ P y /\ x SUBSET y)))
   ==> (exists y. P y /\ (forall x. P y /\ P x /\ y SUBSET x ==> y = x)))
  ==> (forall c.
           (forall x. c x ==> P x) /\
           (forall x y. c x /\ c y ==> x SUBSET y \/ y SUBSET x)
           ==> (exists z. P z /\ (forall x. c x ==> x SUBSET z)))
  ==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)) [sufficient3] by MATCH_MP_TAC MONO_IMP, sufficient4;
  ((forall P'.
        chain (\x y. P x /\ P y /\ x SUBSET y) P'
        ==> (exists y.
                 P y /\ (forall x. P' x ==> P x /\ P y /\ x SUBSET y)))
   ==> (exists y. P y /\ (forall x. P y /\ P x /\ y SUBSET x ==> y = x)))
  ==> (forall c.
           (forall x. x IN c ==> P x) /\
           (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
           ==> (exists z. P z /\ (forall x. x IN c ==> x SUBSET z)))
  ==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)) [sufficient2] by REWRITE_TAC [chain; IN], sufficient3;
  (poset (\x y. P x /\ P y /\ x SUBSET y) /\
   (forall P'.
        chain (\x y. P x /\ P y /\ x SUBSET y) P'
        ==> (exists y.
                 fld (\x y. P x /\ P y /\ x SUBSET y) y /\
                 (forall x.
                      P' x ==> (\x y. P x /\ P y /\ x SUBSET y) x y)))
   ==> (exists y.
            fld (\x y. P x /\ P y /\ x SUBSET y) y /\
            (forall x. (\x y. P x /\ P y /\ x SUBSET y) y x ==> y = x)))
  ==> (forall c.
           (forall x. x IN c ==> P x) /\
           (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
           ==> (exists z. P z /\ (forall x. x IN c ==> x SUBSET z)))
  ==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)) [sufficient] by REWRITE_TAC [POSET_RESTRICTED_SUBSET; FLD_RESTRICTED_SUBSET], sufficient2;
qed by MP_TAC (ISPEC `\x y. P(x:A->bool) /\ P(y) /\ x SUBSET y` ZL), sufficient;
|miz}));;

let ZL_SUBSETS_UNIONS = Miz3_inline.prove
 (`!P. (!c. (!x. x IN c ==> P x) /\
            (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
            ==> P(UNIONS c))
       ==> ?a:A->bool. P a /\ (!x. P x /\ a SUBSET x ==> (a = x))`,
  ("@binding:Library/wo.ml:1634:4:ZL_SUBSETS_UNIONS:0", {miz|!(P:(A->bool)->bool). ((forall c.
     (forall x. x IN c ==> P x) /\
     (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
     ==> P (UNIONS c))
==> (exists a. P a /\ (forall x. P x /\ a SUBSET x ==> a = x)))
proof
  let P be (A->bool)->bool;
  assume forall c.
      (forall x. x IN c ==> P x) /\
      (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
      ==> P (UNIONS c) [hyp];
  forall c.
      (forall x. x IN c ==> P x) /\
      (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
      ==> (exists z. P z /\ (forall x. x IN c ==> x SUBSET z)) [sufficient]
  proof
    let c be (A->bool)->bool;
    assume (forall x. x IN c ==> P x) /\
    (forall x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x) [hyp2];
    take UNIONS c;
  qed by ASM_MESON_TAC [SUBSET; IN_UNIONS], hyp, hyp2;
qed by MATCH_MP_TAC ZL_SUBSETS, sufficient;
|miz}));;

let ZL_SUBSETS_UNIONS_NONEMPTY = Miz3_inline.prove
 (`!P. (?x. P x) /\
       (!c. (?x. x IN c) /\
            (!x. x IN c ==> P x) /\
            (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
            ==> P(UNIONS c))
       ==> ?a:A->bool. P a /\ (!x. P x /\ a SUBSET x ==> (a = x))`,
  ("@binding:Library/wo.ml:1643:4:ZL_SUBSETS_UNIONS_NONEMPTY:0", {miz|(!(P :(A->bool)->bool).
 (?x. P x) /\
 (!c.
      (?x. x IN c) /\
      (!x. x IN c ==> P x) /\
      (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
      ==> P (UNIONS c))
 ==> (?a. P a /\ (!x. P x /\ a SUBSET x ==> a = x))) [1]
proof
  (!(x :A->bool).
   !P.
       (!c.
            (?(x :A->bool). x IN c) /\
            (!(x :A->bool). x IN c ==> P x) /\
            (!(x :A->bool).
             !y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
            ==> P (UNIONS c))
       ==> P x
       ==> (?a. P a /\ (!(x :A->bool). P x /\ a SUBSET x ==> a = x))) [2]
  proof
    let x be A->bool;
    let P be (A->bool)->bool;
    assume !c.
               (?x. x IN c) /\
               (!x. x IN c ==> P x) /\
               (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
               ==> P (UNIONS c) [3];
    assume P x [4];
    !c.
    (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
    ==> (!x. x IN c ==> P x)
    ==> (?z. P z /\ (!x. x IN c ==> x SUBSET z)) [5]
    proof
      let c be (A->bool)->bool;
      assume !x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x [6];
      assume !x. x IN c ==> P x [7];
      (?x. x IN c) ==> (?z. P z /\ (!x. x IN c ==> x SUBSET z)) [8]
      proof
        assume ?x. x IN c [9];
        !x. x IN c ==> x SUBSET UNIONS c [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC [SUBSET; IN_UNIONS]),4,3,7,6,9;
        P (UNIONS c) /\ (!x. x IN c ==> x SUBSET UNIONS c) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,3,7,6,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "UNIONS(c:(A->bool)->bool)")),4,3,7,6,9,11;
      ~(?x. x IN c) ==> (?z. P z /\ (!x. x IN c ==> x SUBSET z)) [12]
      proof
        assume ~(?x. x IN c) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,7,6,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?x:A->bool. x IN c")),4,3,7,6,8,12;
    !c.
    (!x. x IN c ==> P x) /\
    (!x y. x IN c /\ y IN c ==> x SUBSET y \/ y SUBSET x)
    ==> (?z. P z /\ (!x. x IN c ==> x SUBSET z)) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC ZL_SUBSETS),4,3,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A form of Tukey's lemma.                                                  *)
(* ------------------------------------------------------------------------- *)

let TUKEY = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        ~(s = {}) /\
        (!t. (!c. FINITE c /\ c SUBSET t ==> c IN s) <=> t IN s)
        ==> ?u. u IN s /\ !v. v IN s /\ u SUBSET v ==> u = v`,
  ("@binding:Library/wo.ml:1660:4:TUKEY:0", {miz|!(s:(A->bool)->bool). (~(s = {}) /\
(forall t. (forall c. FINITE c /\ c SUBSET t ==> c IN s) <=> t IN s)
==> (exists u. u IN s /\ (forall v. v IN s /\ u SUBSET v ==> u = v)))
proof
  let s be (A->bool)->bool;
  assume ~(s = {}) /\
  (forall t. (forall c. FINITE c /\ c SUBSET t ==> c IN s) <=> t IN s) [hyp];
  (exists v. v IN s) /\
  (forall c.
       (exists v. v IN c) /\
       (forall v. v IN c ==> v IN s) /\
       (forall v y. v IN c /\ y IN c ==> v SUBSET y \/ y SUBSET v)
       ==> UNIONS c IN s) [sufficient]
  proof
    thus exists v. v IN s by ASM SET_TAC [], hyp;
    thus forall c.
        (exists v. v IN c) /\
        (forall v. v IN c ==> v IN s) /\
        (forall v y. v IN c /\ y IN c ==> v SUBSET y \/ y SUBSET v)
        ==> UNIONS c IN s
    proof
      let c be (A->bool)->bool;
      assume (exists v. v IN c) /\
      (forall v. v IN c ==> v IN s) /\
      (forall v y. v IN c /\ y IN c ==> v SUBSET y \/ y SUBSET v) [hyp2];
      forall d.
          FINITE d ==> d SUBSET UNIONS c ==> (exists e. e IN c /\ d SUBSET e) [first]
      proof
        ({} SUBSET UNIONS c ==> (exists e. e IN c /\ {} SUBSET e)) /\
        (forall x d.
             (d SUBSET UNIONS c ==> (exists e. e IN c /\ d SUBSET e)) /\
             ~(x IN d) /\
             FINITE d
             ==> x INSERT d SUBSET UNIONS c
             ==> (exists e. e IN c /\ x INSERT d SUBSET e)) [sufficient3] by (REWRITE_TAC [INSERT_SUBSET] THEN ASM SET_TAC []), hyp, hyp2;
      qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient3;
      (forall d.
           FINITE d
           ==> d SUBSET UNIONS c
           ==> (exists e. e IN c /\ d SUBSET e))
      ==> (forall c'. FINITE c' /\ c' SUBSET UNIONS c ==> c' IN s) [second]
      proof
        forall d.
            (FINITE d
             ==> d SUBSET UNIONS c
             ==> (exists e. e IN c /\ d SUBSET e))
            ==> FINITE d /\ d SUBSET UNIONS c
            ==> d IN s [sufficient4] by ASM SET_TAC [], hyp, hyp2;
      qed by MATCH_MP_TAC MONO_FORALL, sufficient4;
      forall c'. FINITE c' /\ c' SUBSET UNIONS c ==> c' IN s [sufficient2] by SUBGOAL_THEN
        `!d. FINITE d ==> d SUBSET UNIONS c ==> ?e:A->bool. e IN c /\ d SUBSET e`
        MP_TAC, hyp, hyp2, first, second;
    qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th]), hyp, hyp2, sufficient2;
  end;
qed by MATCH_MP_TAC ZL_SUBSETS_UNIONS_NONEMPTY, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also the order extension theorem, using Abian's proof.                    *)
(* ------------------------------------------------------------------------- *)

let OEP = Miz3_inline.prove
 (`!p:A->A->bool.
     poset p ==> ?t. toset t /\ fld(t) = fld(p) /\ !x y. p x y ==> t x y`,
  ("@binding:Library/wo.ml:1680:4:OEP:0", {miz|(!(p :A->A->bool).
 poset p ==> (?t. toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y))) [1]
proof
  let p be A->A->bool;
  assume poset p [2];
  !w.
      fld w = fld p
      ==> woset w
      ==> (?t. toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y)) [3]
  proof
    let w be A->A->bool;
    assume fld w = fld p [4];
    assume woset w [5];
    !t.
    (\x y.
    fld p x /\
    fld p y /\
    (x = y \/
    (?i.
         fld p i /\
         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
         ~p i x /\
         p i y))) =
    t
    ==> (?t. toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y)) [6]
    proof
      let t be A->A->bool;
      assume (\x y.
                  fld p x /\
                  fld p y /\
                  (x = y \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                        ~p i x /\
                        p i y))) =
             t [7];
      !x y.
          ~(x = y)
          ==> fld p y
          ==> fld p x
          ==> (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y)) [8]
      proof
        let x y be A;
        assume ~(x = y) [9];
        assume fld p y [10];
        assume fld p x [11];
        (!x y. fld p x /\ fld p y ==> w x y \/ w y x)
        ==> (!x y. w x y /\ w y x ==> x = y)
        ==> (!x y z. w x y /\ w y z ==> w x z)
        ==> (!x. fld p x ==> w x x)
        ==> (!s.
                 s SUBSET fld p /\ ~(s = {})
                 ==> (?x. s x /\ (!y. s y ==> w x y)))
        ==> (?i.
                 fld p i /\
                 (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                 ~(p i x = p i y)) [12]
        proof
          assume !x y. fld p x /\ fld p y ==> w x y \/ w y x [13];
          assume !x y. w x y /\ w y x ==> x = y [14];
          assume !x y z. w x y /\ w y z ==> w x z [15];
          assume !x. fld p x ==> w x x [16];
          (!x. x IN fld p ==> p x x) /\
          (!x y z. p x y /\ p y z ==> p x z) /\
          (!x y. p x y /\ p y x ==> x = y)
          ==> (\i. fld p i /\ ~(p i x = p i y)) SUBSET fld p /\
              ~((\i. fld p i /\ ~(p i x = p i y)) = {}) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,5,4,7,11,10,9,16,15,14,13;
          (\i. fld p i /\ ~(p i x = p i y)) SUBSET fld p /\
          ~((\i. fld p i /\ ~(p i x = p i y)) = {}) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [poset]))),2,5,4,7,11,10,9,16,15,14,13,17;
          !i.
              (fld p i /\ ~(p i x = p i y)) /\
              (!y'. fld p y' /\ ~(p y' x = p y' y) ==> w i y')
              ==> fld p i /\
                  (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                  ~(p i x = p i y) [19]
          proof
            let i be A;
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]),2,5,4,7,11,10,9,16,15,14,13;
          !x'.
              (fld p x' /\ ~(p x' x = p x' y)) /\
              (!y'. fld p y' /\ ~(p y' x = p y' y) ==> w x' y')
              ==> fld p x' /\
                  (!j. w j x' /\ ~(j = x') ==> p j x = p j y) /\
                  ~(p x' x = p x' y) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "i:A")),2,5,4,7,11,10,9,16,15,14,13,19;
          (?x'.
               (fld p x' /\ ~(p x' x = p x' y)) /\
               (!y'. fld p y' /\ ~(p y' x = p y' y) ==> w x' y'))
          ==> (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5,4,7,11,10,9,16,15,14,13,20;
          ((\i. fld p i /\ ~(p i x = p i y)) SUBSET fld p /\
           ~((\i. fld p i /\ ~(p i x = p i y)) = {})
           ==> (?x'.
                    (fld p x' /\ ~(p x' x = p x' y)) /\
                    (!y'. fld p y' /\ ~(p y' x = p y' y) ==> w x' y')))
          ==> (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),2,5,4,7,11,10,9,16,15,14,13,18,21;
          ((\i. fld p i /\ ~(p i x = p i y)) SUBSET fld p /\
           ~((\i. fld p i /\ ~(p i x = p i y)) = {})
           ==> (?x'.
                    (\i. fld p i /\ ~(p i x = p i y)) x' /\
                    (!y'.
                         (\i. fld p i /\ ~(p i x = p i y)) y'
                         ==> w x' y')))
          ==> (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y)) [23]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),2,5,4,7,11,10,9,16,15,14,13,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "\\i:A. fld p i /\\ ~(p i x <=> p i y)")))),2,5,4,7,11,10,9,16,15,14,13,23;
        (!x. fld p x ==> w x x) /\
        (!x y z. w x y /\ w y z ==> w x z) /\
        (!x y. w x y /\ w y x ==> x = y) /\
        (!x y. fld p x /\ fld p y ==> w x y \/ w y x) /\
        (!s.
             s SUBSET fld p /\ ~(s = {})
             ==> (?x. s x /\ (!y. s y ==> w x y)))
        ==> (?i.
                 fld p i /\
                 (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                 ~(p i x = p i y)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),2,5,4,7,11,10,9,12;
        (!x. x IN fld w ==> w x x) /\
        (!x y z. w x y /\ w y z ==> w x z) /\
        (!x y. w x y /\ w y x ==> x = y) /\
        (!x y. x IN fld w /\ y IN fld w ==> w x y \/ w y x) /\
        (!s.
             s SUBSET fld w /\ ~(s = {})
             ==> (?x. x IN s /\ (!y. y IN s ==> w x y)))
        ==> (?i.
                 fld p i /\
                 (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                 ~(p i x = p i y)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [IN]),2,5,4,7,11,10,9,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [woset]))),2,5,4,7,11,10,9,25;
      !x y.
          fld p x /\ fld p y /\ ~(x = y)
          ==> (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),2,5,4,7,8;
      (!x y.
           fld p x /\ fld p y /\ ~(x = y)
           ==> (?i.
                    fld p i /\
                    (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                    ~(p i x = p i y)))
      ==> toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y) [27]
      proof
        assume !x y.
                   fld p x /\ fld p y /\ ~(x = y)
                   ==> (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~(p i x = p i y)) [28];
        !x y.
            p x y
            ==> fld p x /\
                fld p y /\
                (x = y \/
                 (?i.
                      fld p i /\
                      (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                      ~p i x /\
                      p i y)) [29]
        proof
          let x y be A;
          p x y
          ==> fld p x /\
              fld p y /\
              (x = y \/
               (?i.
                    fld p i /\
                    (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                    ~p i x /\
                    p i y)) [30]
          proof
            assume p x y [31];
            x = y
            ==> x = y \/
                (?i.
                     fld p i /\
                     (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                     ~p i x /\
                     p i y) [32]
            proof
              assume x = y [33];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "*"; ""; ""] (ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]),2,5,4,7,28,31,33;
            ~(x = y)
            ==> x = y \/
                (?i.
                     fld p i /\
                     (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                     ~p i x /\
                     p i y) [34]
            proof
              assume ~(x = y) [35];
              fld p x /\ fld p y [36]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]),2,5,4,7,31,35;
              (!x. x IN fld p ==> p x x) /\
              (!x y z. p x y /\ p y z ==> p x z) /\
              (!x y. p x y /\ p y x ==> x = y)
              ==> (!i.
                       fld p i /\
                       (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                       ~(p i x = p i y)
                       ==> fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y) [37]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,5,4,7,31,35;
              !i.
                  fld p i /\
                  (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                  ~(p i x = p i y)
                  ==> fld p i /\
                      (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                      ~p i x /\
                      p i y [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [poset]))),2,5,4,7,31,35,37;
              (?i.
                   fld p i /\
                   (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                   ~(p i x = p i y))
              ==> (?i.
                       fld p i /\
                       (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                       ~p i x /\
                       p i y) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),2,5,4,7,31,35,38;
              (fld p x /\ fld p y
               ==> (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                        ~(p i x = p i y)))
              ==> (?i.
                       fld p i /\
                       (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                       ~p i x /\
                       p i y) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),2,5,4,7,31,35,36,39;
              (fld p x /\ fld p y /\ ~(x = y)
               ==> (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                        ~(p i x = p i y)))
              ==> x = y \/
                  (?i.
                       fld p i /\
                       (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                       ~p i x /\
                       p i y) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),2,5,4,7,31,35,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"]))),2,5,4,7,28,31,35,41;
            x = y \/
            (?i.
                 fld p i /\
                 (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                 ~p i x /\
                 p i y) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 2 (ASM_CASES_TAC (parse_term "x:A = y")),2,5,4,7,28,31,32,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]; ALL_TAC])),2,5,4,7,28,31,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"] 1 (STRIP_TAC),2,5,4,7,28,30;
        !x y. p x y ==> t x y [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"] 1 (EXPAND_TAC "t"),2,5,4,7,28,29;
        (!x y. p x y ==> t x y)
        ==> toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y) [44]
        proof
          assume !x y. p x y ==> t x y [45];
          (!x.
               (?y.
                    (?y. p x y \/ p y x) /\
                    (?y'. p y y' \/ p y' y) /\
                    (x = y \/
                     (?i.
                          (?y. p i y \/ p y i) /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                          ~p i x /\
                          p i y)) \/
                    (?y'. p y y' \/ p y' y) /\
                    (?y. p x y \/ p y x) /\
                    (y = x \/
                     (?i.
                          (?y. p i y \/ p y i) /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                          ~p i y /\
                          p i x)))
               ==> (?y. p x y \/ p y x)) /\
          (!x.
               (?y. p x y \/ p y x)
               ==> (?y.
                        (?y. p x y \/ p y x) /\
                        (?y'. p y y' \/ p y' y) /\
                        (x = y \/
                         (?i.
                              (?y. p i y \/ p y i) /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~p i x /\
                              p i y)) \/
                        (?y'. p y y' \/ p y' y) /\
                        (?y. p x y \/ p y x) /\
                        (y = x \/
                         (?i.
                              (?y. p i y \/ p y i) /\
                              (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                              ~p i y /\
                              p i x)))) [46]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; "*"; ""] (ASM_MESON_TAC []),2,5,4,7,28,45;
          (!x.
               fld
               (\x y.
                    fld p x /\
                    fld p y /\
                    (x = y \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                          ~p i x /\
                          p i y)))
               x
               ==> fld p x) /\
          (!x.
               fld p x
               ==> fld
                   (\x y.
                        fld p x /\
                        fld p y /\
                        (x = y \/
                         (?i.
                              fld p i /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~p i x /\
                              p i y)))
                   x) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (REWRITE_TAC [REWRITE_RULE [IN] IN_FLD]),2,5,4,7,28,45,46;
          (!x. fld t x ==> fld p x) /\ (!x. fld p x ==> fld t x) [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (EXPAND_TAC "t"),2,5,4,7,28,45,47;
          fld t SUBSET fld p /\ fld p SUBSET fld t [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN]),2,5,4,7,28,45,48;
          fld t = fld p [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),2,5,4,7,28,45,49;
          fld t = fld p ==> toset t [51]
          proof
            assume fld t = fld p [52];
            (!x y. p x y /\ p y x ==> x = y)
            ==> (!x y z. p x y /\ p y z ==> p x z)
            ==> (!x. x IN fld p ==> p x x)
            ==> ((!x y z.
                      (fld p x /\
                       fld p y /\
                       (x = y \/
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y))) /\
                      fld p y /\
                      fld p z /\
                      (y = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                            ~p i y /\
                            p i z))
                      ==> fld p x /\
                          fld p z /\
                          (x = z \/
                           (?i.
                                fld p i /\
                                (!j.
                                     w j i /\ ~(j = i)
                                     ==> p j x = p j z) /\
                                ~p i x /\
                                p i z))) /\
                 (!x y.
                      (fld p x /\
                       fld p y /\
                       (x = y \/
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y))) /\
                      fld p y /\
                      fld p x /\
                      (y = x \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                            ~p i y /\
                            p i x))
                      ==> x = y)) /\
                (!x y.
                     fld p x /\ fld p y
                     ==> fld p x /\
                         fld p y /\
                         (x = y \/
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j y) /\
                               ~p i x /\
                               p i y)) \/
                         fld p y /\
                         fld p x /\
                         (y = x \/
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j x) /\
                               ~p i y /\
                               p i x))) [53]
            proof
              assume !x y. p x y /\ p y x ==> x = y [54];
              assume !x y z. p x y /\ p y z ==> p x z [55];
              assume !x. x IN fld p ==> p x x [56];
              !y x z.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p x /\
                      fld p z /\
                      (x = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                            ~p i x /\
                            p i z)) [57]
              proof
                let y x z be A;
                x = z
                ==> (fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y))) /\
                    fld p y /\
                    fld p z /\
                    (y = z \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                          ~p i y /\
                          p i z))
                ==> fld p x /\
                    fld p z /\
                    (x = z \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                          ~p i x /\
                          p i z)) [58]
                proof
                  assume x = z [59];
                  (fld p z /\
                   fld p y /\
                   (z = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j z = p j y) /\
                         ~p i z /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p z [60]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,7,28,45,52,56,55,54,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,59,60;
                ~(x = z)
                ==> (fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y))) /\
                    fld p y /\
                    fld p z /\
                    (y = z \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                          ~p i y /\
                          p i z))
                ==> fld p x /\
                    fld p z /\
                    (x = z \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                          ~p i x /\
                          p i z)) [61]
                proof
                  assume ~(x = z) [62];
                  y = z
                  ==> (fld p x /\
                       fld p y /\
                       (x = y \/
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y))) /\
                      fld p y /\
                      fld p z /\
                      (y = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                            ~p i y /\
                            p i z))
                  ==> (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                           ~p i x /\
                           p i z) [63]
                  proof
                    assume y = z [64];
                    (fld p x /\
                     fld p z /\
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                          ~p i x /\
                          p i z)) /\
                    fld p z
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                             ~p i x /\
                             p i z) [65]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,7,28,45,52,56,55,54,62,64;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,64,65;
                  ~(y = z)
                  ==> (fld p x /\
                       fld p y /\
                       (x = y \/
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y))) /\
                      fld p y /\
                      fld p z /\
                      (y = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                            ~p i y /\
                            p i z))
                  ==> (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                           ~p i x /\
                           p i z) [66]
                  proof
                    assume ~(y = z) [67];
                    y = x
                    ==> (fld p x /\
                         fld p y /\
                         (x = y \/
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j y) /\
                               ~p i x /\
                               p i y))) /\
                        fld p y /\
                        fld p z /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                             ~p i y /\
                             p i z)
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                             ~p i x /\
                             p i z) [68]
                    proof
                      assume y = x [69];
                      fld p x /\
                      fld p x /\
                      fld p z /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                           ~p i x /\
                           p i z)
                      ==> (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j z) /\
                               ~p i x /\
                               p i z) [70]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC []),5,4,7,28,45,52,56,55,54,62,67,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,69,70;
                    ~(y = x)
                    ==> (fld p x /\
                         fld p y /\
                         (x = y \/
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j y) /\
                               ~p i x /\
                               p i y))) /\
                        fld p y /\
                        fld p z /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                             ~p i y /\
                             p i z)
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                             ~p i x /\
                             p i z) [71]
                    proof
                      assume ~(y = x) [72];
                      fld p x
                      ==> (fld p x /\
                           fld p y /\
                           (?i.
                                fld p i /\
                                (!j.
                                     w j i /\ ~(j = i)
                                     ==> p j x = p j y) /\
                                ~p i x /\
                                p i y)) /\
                          fld p y /\
                          fld p z /\
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j z) /\
                               ~p i y /\
                               p i z)
                      ==> (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j z) /\
                               ~p i x /\
                               p i z) [73]
                      proof
                        assume fld p x [74];
                        fld p y
                        ==> (fld p y /\
                             (?i.
                                  fld p i /\
                                  (!j.
                                       w j i /\ ~(j = i)
                                       ==> p j x = p j y) /\
                                  ~p i x /\
                                  p i y)) /\
                            fld p y /\
                            fld p z /\
                            (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j y = p j z) /\
                                 ~p i y /\
                                 p i z)
                        ==> (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j x = p j z) /\
                                 ~p i x /\
                                 p i z) [75]
                        proof
                          assume fld p y [76];
                          fld p z
                          ==> (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j x = p j y) /\
                                   ~p i x /\
                                   p i y) /\
                              fld p z /\
                              (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j y = p j z) /\
                                   ~p i y /\
                                   p i z)
                          ==> (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j x = p j z) /\
                                   ~p i x /\
                                   p i z) [77]
                          proof
                            assume fld p z [78];
                            !n m.
                                p n z
                                ==> ~p n y
                                ==> (!j.
                                         w j n /\ ~(j = n)
                                         ==> p j y = p j z)
                                ==> fld p n
                                ==> p m y
                                ==> ~p m x
                                ==> (!j.
                                         w j m /\ ~(j = m)
                                         ==> p j x = p j y)
                                ==> fld p m
                                ==> (?i.
                                         fld p i /\
                                         (!j.
                                              w j i /\ ~(j = i)
                                              ==> p j x = p j z) /\
                                         ~p i x /\
                                         p i z) [79]
                            proof
                              let n m be A;
                              assume p n z [80];
                              assume ~p n y [81];
                              assume !j.
                                         w j n /\ ~(j = n)
                                         ==> p j y = p j z [82];
                              assume fld p n [83];
                              assume p m y [84];
                              assume ~p m x [85];
                              assume !j.
                                         w j m /\ ~(j = m)
                                         ==> p j x = p j y [86];
                              assume fld p m [87];
                              (!x y. w x y /\ w y x ==> x = y)
                              ==> (!x y z. w x y /\ w y z ==> w x z)
                              ==> (!x. fld w x ==> w x x)
                              ==> (!x y.
                                       fld w x /\ fld w y
                                       ==> w x y \/ w y x) /\
                                  (!s.
                                       (!x. s x ==> fld w x) /\
                                       (?x. s x)
                                       ==> (?x.
                                                s x /\
                                                (!y. s y ==> w x y)))
                              ==> (?i.
                                       fld p i /\
                                       (!j.
                                            w j i /\ ~(j = i)
                                            ==> p j x = p j z) /\
                                       ~p i x /\
                                       p i z) [88]
                              proof
                                assume !x y. w x y /\ w y x ==> x = y [89];
                                assume !x y z. w x y /\ w y z ==> w x z [90];
                                assume !x. fld w x ==> w x x [91];
                                fld w m /\ fld w n [92]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REWRITE_RULE [IN] IN_FLD]),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89;
                                w m n
                                ==> (?i.
                                         fld p i /\
                                         (!j.
                                              w j i /\ ~(j = i)
                                              ==> p j x = p j z) /\
                                         ~p i x /\
                                         p i z) [93]
                                proof
                                  assume w m n [94];
                                  fld p m /\
                                  (!j.
                                       w j m /\ ~(j = m)
                                       ==> p j x = p j z) /\
                                  ~p m x /\
                                  p m z [95]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,94;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m:A")),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,94,95;
                                w n m
                                ==> (?i.
                                         fld p i /\
                                         (!j.
                                              w j i /\ ~(j = i)
                                              ==> p j x = p j z) /\
                                         ~p i x /\
                                         p i z) [96]
                                proof
                                  assume w n m [97];
                                  fld p n /\
                                  (!j.
                                       w j n /\ ~(j = n)
                                       ==> p j x = p j z) /\
                                  ~p n x /\
                                  p n z [98]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,97;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:A")),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,97,98;
                                w m n \/ w n m
                                ==> (?i.
                                         fld p i /\
                                         (!j.
                                              w j i /\ ~(j = i)
                                              ==> p j x = p j z) /\
                                         ~p i x /\
                                         p i z) [99]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,93,96;
                                (fld w m /\ fld w n ==> w m n \/ w n m)
                                ==> (?i.
                                         fld p i /\
                                         (!j.
                                              w j i /\ ~(j = i)
                                              ==> p j x = p j z) /\
                                         ~p i x /\
                                         p i z) [100]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,92,99;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [parse_term "m:A"; parse_term "n:A"])) CONJUNCT1)),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,91,90,89,100;
                              (!x. fld w x ==> w x x) /\
                              (!x y z. w x y /\ w y z ==> w x z) /\
                              (!x y. w x y /\ w y x ==> x = y) /\
                              (!x y.
                                   fld w x /\ fld w y
                                   ==> w x y \/ w y x) /\
                              (!s.
                                   (!x. s x ==> fld w x) /\ (?x. s x)
                                   ==> (?x. s x /\ (!y. s y ==> w x y)))
                              ==> (?i.
                                       fld p i /\
                                       (!j.
                                            w j i /\ ~(j = i)
                                            ==> p j x = p j z) /\
                                       ~p i x /\
                                       p i z) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,88;
                              (!x. x IN fld w ==> w x x) /\
                              (!x y z. w x y /\ w y z ==> w x z) /\
                              (!x y. w x y /\ w y x ==> x = y) /\
                              (!x y.
                                   x IN fld w /\ y IN fld w
                                   ==> w x y \/ w y x) /\
                              (!s.
                                   s SUBSET fld w /\ ~(s = {})
                                   ==> (?x.
                                            x IN s /\
                                            (!y. y IN s ==> w x y)))
                              ==> (?i.
                                       fld p i /\
                                       (!j.
                                            w j i /\ ~(j = i)
                                            ==> p j x = p j z) /\
                                       ~p i x /\
                                       p i z) [102]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; GSYM MEMBER_NOT_EMPTY; IN]),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,101;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [woset]))),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,87,86,85,84,83,82,81,80,102;
                            (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j x = p j y) /\
                                 ~p i x /\
                                 p i y) /\
                            (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j y = p j z) /\
                                 ~p i y /\
                                 p i z)
                            ==> (?i.
                                     fld p i /\
                                     (!j.
                                          w j i /\ ~(j = i)
                                          ==> p j x = p j z) /\
                                     ~p i x /\
                                     p i z) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "m:A") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "n:A") STRIP_ASSUME_TAC))),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,79;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,76,78,103;
                          ~fld p z
                          ==> (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j x = p j y) /\
                                   ~p i x /\
                                   p i y) /\
                              fld p z /\
                              (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j y = p j z) /\
                                   ~p i y /\
                                   p i z)
                          ==> (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j x = p j z) /\
                                   ~p i x /\
                                   p i z) [104]
                          proof
                            assume ~fld p z [105];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,76,105;
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j y) /\
                               ~p i x /\
                               p i y) /\
                          fld p z /\
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j z) /\
                               ~p i y /\
                               p i z)
                          ==> (?i.
                                   fld p i /\
                                   (!j.
                                        w j i /\ ~(j = i)
                                        ==> p j x = p j z) /\
                                   ~p i x /\
                                   p i z) [106]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "fld p (z:A)")),5,4,7,28,45,52,56,55,54,62,67,72,74,76,77,104;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,76,106;
                        ~fld p y
                        ==> (fld p y /\
                             (?i.
                                  fld p i /\
                                  (!j.
                                       w j i /\ ~(j = i)
                                       ==> p j x = p j y) /\
                                  ~p i x /\
                                  p i y)) /\
                            fld p y /\
                            fld p z /\
                            (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j y = p j z) /\
                                 ~p i y /\
                                 p i z)
                        ==> (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j x = p j z) /\
                                 ~p i x /\
                                 p i z) [107]
                        proof
                          assume ~fld p y [108];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,108;
                        (fld p y /\
                         (?i.
                              fld p i /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~p i x /\
                              p i y)) /\
                        fld p y /\
                        fld p z /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                             ~p i y /\
                             p i z)
                        ==> (?i.
                                 fld p i /\
                                 (!j.
                                      w j i /\ ~(j = i)
                                      ==> p j x = p j z) /\
                                 ~p i x /\
                                 p i z) [109]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "fld p (y:A)")),5,4,7,28,45,52,56,55,54,62,67,72,74,75,107;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,74,109;
                      ~fld p x
                      ==> (fld p x /\
                           fld p y /\
                           (?i.
                                fld p i /\
                                (!j.
                                     w j i /\ ~(j = i)
                                     ==> p j x = p j y) /\
                                ~p i x /\
                                p i y)) /\
                          fld p y /\
                          fld p z /\
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j z) /\
                               ~p i y /\
                               p i z)
                      ==> (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j z) /\
                               ~p i x /\
                               p i z) [110]
                      proof
                        assume ~fld p x [111];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,111;
                      (fld p x /\
                       fld p y /\
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~p i x /\
                            p i y)) /\
                      fld p y /\
                      fld p z /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                           ~p i y /\
                           p i z)
                      ==> (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j x = p j z) /\
                               ~p i x /\
                               p i z) [112]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "fld p (x:A)")),5,4,7,28,45,52,56,55,54,62,67,72,73,110;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,72,112;
                    (fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y))) /\
                    fld p y /\
                    fld p z /\
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                         ~p i y /\
                         p i z)
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                             ~p i x /\
                             p i z) [113]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = x")),5,4,7,28,45,52,56,55,54,62,67,68,71;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,67,113;
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                           ~p i x /\
                           p i z) [114]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = z")),5,4,7,28,45,52,56,55,54,62,63,66;
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p x /\
                      fld p z /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                           ~p i x /\
                           p i z) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),5,4,7,28,45,52,56,55,54,62,114;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,62,115;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "x:A = z")),5,4,7,28,45,52,56,55,54,58,61;
              !x y z.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p x /\
                      fld p z /\
                      (x = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                            ~p i x /\
                            p i z)) [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"; parse_term "z:A"]),5,4,7,28,45,52,56,55,54,57;
              !x y.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p x /\
                  (y = x \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                        ~p i y /\
                        p i x))
                  ==> x = y [117]
              proof
                let x y be A;
                y = x
                ==> (fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y))) /\
                    fld p y /\
                    fld p x /\
                    (y = x \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                          ~p i y /\
                          p i x))
                ==> x = y [118]
                proof
                  assume y = x [119];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,119;
                ~(y = x)
                ==> (fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y))) /\
                    fld p y /\
                    fld p x /\
                    (y = x \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                          ~p i y /\
                          p i x))
                ==> x = y [120]
                proof
                  assume ~(y = x) [121];
                  fld p x
                  ==> ~((fld p x /\
                         fld p y /\
                         (?i.
                              fld p i /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~p i x /\
                              p i y)) /\
                        fld p y /\
                        fld p x /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                             ~p i y /\
                             p i x)) [122]
                  proof
                    assume fld p x [123];
                    fld p y
                    ==> ~((fld p y /\
                           (?i.
                                fld p i /\
                                (!j.
                                     w j i /\ ~(j = i)
                                     ==> p j x = p j y) /\
                                ~p i x /\
                                p i y)) /\
                          fld p y /\
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j x) /\
                               ~p i y /\
                               p i x)) [124]
                    proof
                      assume fld p y [125];
                      !n m.
                          p n x
                          ==> ~p n y
                          ==> (!j. w j n /\ ~(j = n) ==> p j y = p j x)
                          ==> fld p n
                          ==> p m y
                          ==> ~p m x
                          ==> (!j. w j m /\ ~(j = m) ==> p j x = p j y)
                          ==> fld p m
                          ==> F [126]
                      proof
                        let n m be A;
                        assume p n x [127];
                        assume ~p n y [128];
                        assume !j. w j n /\ ~(j = n) ==> p j y = p j x [129];
                        assume fld p n [130];
                        assume p m y [131];
                        assume ~p m x [132];
                        assume !j. w j m /\ ~(j = m) ==> p j x = p j y [133];
                        assume fld p m [134];
                        (!x y. w x y /\ w y x ==> x = y)
                        ==> (!x y z. w x y /\ w y z ==> w x z)
                        ==> (!x. fld w x ==> w x x)
                        ==> (!x y.
                                 fld w x /\ fld w y ==> w x y \/ w y x) /\
                            (!s.
                                 (!x. s x ==> fld w x) /\ (?x. s x)
                                 ==> (?x. s x /\ (!y. s y ==> w x y)))
                        ==> F [135]
                        proof
                          assume !x y. w x y /\ w y x ==> x = y [136];
                          assume !x y z. w x y /\ w y z ==> w x z [137];
                          assume !x. fld w x ==> w x x [138];
                          (fld w m /\ fld w n ==> w m n \/ w n m) ==> F [139]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,7,28,45,52,56,55,54,121,123,125,134,133,132,131,130,129,128,127,138,137,136;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [parse_term "m:A"; parse_term "n:A"])) CONJUNCT1)),5,4,7,28,45,52,56,55,54,121,123,125,134,133,132,131,130,129,128,127,138,137,136,139;
                        ~((!x. fld w x ==> w x x) /\
                          (!x y z. w x y /\ w y z ==> w x z) /\
                          (!x y. w x y /\ w y x ==> x = y) /\
                          (!x y. fld w x /\ fld w y ==> w x y \/ w y x) /\
                          (!s.
                               (!x. s x ==> fld w x) /\ (?x. s x)
                               ==> (?x. s x /\ (!y. s y ==> w x y)))) [140]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,7,28,45,52,56,55,54,121,123,125,134,133,132,131,130,129,128,127,135;
                        (!x. x IN fld w ==> w x x) /\
                        (!x y z. w x y /\ w y z ==> w x z) /\
                        (!x y. w x y /\ w y x ==> x = y) /\
                        (!x y.
                             x IN fld w /\ y IN fld w
                             ==> w x y \/ w y x) /\
                        (!s.
                             s SUBSET fld w /\ ~(s = {})
                             ==> (?x. x IN s /\ (!y. y IN s ==> w x y)))
                        ==> F [141]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; GSYM MEMBER_NOT_EMPTY; IN]),5,4,7,28,45,52,56,55,54,121,123,125,134,133,132,131,130,129,128,127,140;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [woset]))),5,4,7,28,45,52,56,55,54,121,123,125,134,133,132,131,130,129,128,127,141;
                      ~((?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y) /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                             ~p i y /\
                             p i x)) [142]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "m:A") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "n:A") STRIP_ASSUME_TAC))),5,4,7,28,45,52,56,55,54,121,123,125,126;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,121,123,125,142;
                    ~fld p y
                    ==> ~((fld p y /\
                           (?i.
                                fld p i /\
                                (!j.
                                     w j i /\ ~(j = i)
                                     ==> p j x = p j y) /\
                                ~p i x /\
                                p i y)) /\
                          fld p y /\
                          (?i.
                               fld p i /\
                               (!j.
                                    w j i /\ ~(j = i) ==> p j y = p j x) /\
                               ~p i y /\
                               p i x)) [143]
                    proof
                      assume ~fld p y [144];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,121,123,144;
                    ~((fld p y /\
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~p i x /\
                            p i y)) /\
                      fld p y /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                           ~p i y /\
                           p i x)) [145]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "fld p (y:A)")),5,4,7,28,45,52,56,55,54,121,123,124,143;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,121,123,145;
                  ~fld p x
                  ==> ~((fld p x /\
                         fld p y /\
                         (?i.
                              fld p i /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~p i x /\
                              p i y)) /\
                        fld p y /\
                        fld p x /\
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                             ~p i y /\
                             p i x)) [146]
                  proof
                    assume ~fld p x [147];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,121,147;
                  ~((fld p x /\
                     fld p y /\
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                          ~p i x /\
                          p i y)) /\
                    fld p y /\
                    fld p x /\
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                         ~p i y /\
                         p i x)) [148]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "fld p (x:A)")),5,4,7,28,45,52,56,55,54,121,122,146;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,121,148;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = x")),5,4,7,28,45,52,56,55,54,118,120;
              !y x.
                  fld p x /\ fld p y
                  ==> fld p x /\
                      fld p y /\
                      (x = y \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~p i x /\
                            p i y)) \/
                      fld p y /\
                      fld p x /\
                      (y = x \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                            ~p i y /\
                            p i x)) [149]
              proof
                let y x be A;
                y = x
                ==> fld p x /\ fld p y
                ==> fld p x /\
                    fld p y /\
                    (x = y \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                          ~p i x /\
                          p i y)) \/
                    fld p y /\
                    fld p x /\
                    (y = x \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                          ~p i y /\
                          p i x)) [150]
                proof
                  assume y = x [151];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN]),5,4,7,28,45,52,56,55,54,151;
                ~(y = x)
                ==> fld p x /\ fld p y
                ==> fld p x /\
                    fld p y /\
                    (x = y \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                          ~p i x /\
                          p i y)) \/
                    fld p y /\
                    fld p x /\
                    (y = x \/
                     (?i.
                          fld p i /\
                          (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                          ~p i y /\
                          p i x)) [152]
                proof
                  assume ~(y = x) [153];
                  fld p y
                  ==> fld p x
                  ==> fld p x /\
                      fld p y /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y) \/
                      fld p y /\
                      fld p x /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                           ~p i y /\
                           p i x) [154]
                  proof
                    assume fld p y [155];
                    assume fld p x [156];
                    !i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                        ~(p i x = p i y)
                        ==> fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~p i x /\
                            p i y \/
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                            ~p i y /\
                            p i x [157]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),5,4,7,45,52,56,55,54,153,156,155;
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~(p i x = p i y))
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y \/
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                             ~p i y /\
                             p i x) [158]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,4,7,45,52,56,55,54,153,156,155,157;
                    (fld p x /\ fld p y /\ ~(x = y)
                     ==> (?i.
                              fld p i /\
                              (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                              ~(p i x = p i y)))
                    ==> (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                             ~p i x /\
                             p i y) \/
                        (?i.
                             fld p i /\
                             (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                             ~p i y /\
                             p i x) [159]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [OR_EXISTS_THM]),5,4,7,45,52,56,55,54,153,156,155,158;
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y) \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                         ~p i y /\
                         p i x) [160]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" ((o) MP_TAC (SPECL [parse_term "x:A"; parse_term "y:A"]))),5,4,7,28,45,52,56,55,54,153,156,155,159;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,28,45,52,56,55,54,153,156,155,160;
                  fld p x /\ fld p y
                  ==> fld p x /\
                      fld p y /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y) \/
                      fld p y /\
                      fld p x /\
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                           ~p i y /\
                           p i x) [161]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,7,28,45,52,56,55,54,153,154;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN]),5,4,7,28,45,52,56,55,54,153,161;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y:A = x")),5,4,7,28,45,52,56,55,54,150,152;
              !x y.
                  fld p x /\ fld p y
                  ==> fld p x /\
                      fld p y /\
                      (x = y \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                            ~p i x /\
                            p i y)) \/
                      fld p y /\
                      fld p x /\
                      (y = x \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                            ~p i y /\
                            p i x)) [162]
                by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y:A"]),5,4,7,28,45,52,56,55,54,149;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; "*"; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,7,28,45,52,56,55,54,116,117,162;
            ((!x y z.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p x /\
                      fld p z /\
                      (x = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                            ~p i x /\
                            p i z))) /\
             (!x y.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p x /\
                  (y = x \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                        ~p i y /\
                        p i x))
                  ==> x = y)) /\
            (!x y.
                 fld p x /\ fld p y
                 ==> fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y)) \/
                     fld p y /\
                     fld p x /\
                     (y = x \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                           ~p i y /\
                           p i x))) [163]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (FIRST_X_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [poset]))),2,5,4,7,28,45,52,53;
            ((!x.
                  fld p x
                  ==> fld p x /\
                      fld p x /\
                      (x = x \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j x) /\
                            ~p i x /\
                            p i x))) /\
             (!x y z.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p z /\
                  (y = z \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j z) /\
                        ~p i y /\
                        p i z))
                  ==> fld p x /\
                      fld p z /\
                      (x = z \/
                       (?i.
                            fld p i /\
                            (!j. w j i /\ ~(j = i) ==> p j x = p j z) /\
                            ~p i x /\
                            p i z))) /\
             (!x y.
                  (fld p x /\
                   fld p y /\
                   (x = y \/
                    (?i.
                         fld p i /\
                         (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                         ~p i x /\
                         p i y))) /\
                  fld p y /\
                  fld p x /\
                  (y = x \/
                   (?i.
                        fld p i /\
                        (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                        ~p i y /\
                        p i x))
                  ==> x = y)) /\
            (!x y.
                 fld p x /\ fld p y
                 ==> fld p x /\
                     fld p y /\
                     (x = y \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j x = p j y) /\
                           ~p i x /\
                           p i y)) \/
                     fld p y /\
                     fld p x /\
                     (y = x \/
                      (?i.
                           fld p i /\
                           (!j. w j i /\ ~(j = i) ==> p j y = p j x) /\
                           ~p i y /\
                           p i x))) [164]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (REWRITE_TAC []),2,5,4,7,28,45,52,163;
            ((!x. fld p x ==> t x x) /\
             (!x y z. t x y /\ t y z ==> t x z) /\
             (!x y. t x y /\ t y x ==> x = y)) /\
            (!x y. fld p x /\ fld p y ==> t x y \/ t y x) [165]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (EXPAND_TAC "t"),2,5,4,7,28,45,52,164;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""; ""] 1 (ASM_REWRITE_TAC [TOSET_POSET; poset; IN]),2,5,4,7,28,45,52,165;
          fld t = fld p /\ (fld t = fld p ==> toset t) [166]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 2 (CONJ_TAC),2,5,4,7,28,45,50,51;
          toset t /\ fld t = fld p [167]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "q /\\ (q ==> p) ==> p /\\ q"))),2,5,4,7,28,45,166;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_PAIR_THM; IN]),2,5,4,7,28,45,167;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; "*"] 2 (SUBGOAL_THEN (parse_term "!x:A y:A. p x y ==> t x y") ASSUME_TAC),2,5,4,7,28,43,44;
      toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y) [168] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x:A y:A. fld p x /\\ fld p y /\\ ~(x = y)\n              ==> ?i. fld p i /\\\n                      (!j:A. w j i /\\ ~(j = i) ==> (p j x <=> p j y)) /\\\n                      ~(p i x <=> p i y)")
  (LABEL_TAC "*")),2,5,4,7,26,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t:A->A->bool")),2,5,4,7,168;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "t = \\(x:A) (y:A). fld p x /\\ fld p y /\\\n                    (x = y \\/\n                     ?i. fld p i /\\\n                         (!j. w j i /\\ ~(j = i) ==> (p j x <=> p j y)) /\\\n                         ~p i x /\\ p i y)")),2,5,4,6;
  (?l. woset l /\ fld l = fld p)
  ==> (?t. toset t /\ fld t = fld p /\ (!x y. p x y ==> t x y)) [169]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "w:A->A->bool") STRIP_ASSUME_TAC)),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPEC (parse_term "fld(p:A->A->bool)") WO)),2,169;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Every toset contains a cofinal woset.                                     *)
(* ------------------------------------------------------------------------- *)

let TOSET_COFINAL_WOSET = Miz3_inline.prove
 (`!l. toset l
       ==> ?w. (!x y. w x y ==> l x y) /\ woset w /\
               !x:A. x IN fld l ==> ?y. y IN fld w /\ l x y`,
  ("@binding:Library/wo.ml:1770:4:TOSET_COFINAL_WOSET:0", {miz|(!(l :A->A->bool).
 toset l
 ==> (?w.
          (!x y. w x y ==> l x y) /\
          woset w /\
          (!x. x IN fld l ==> (?y. y IN fld w /\ l x y)))) [1]
proof
  let l be A->A->bool;
  assume toset l [2];
  fld l = {}
  ==> (?w.
           (!x y. w x y ==> l x y) /\
           woset w /\
           (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [3]
  proof
    assume fld l = {} [4];
    (!(s :A->bool). s SUBSET {} /\ ~(s = {}) ==> (?x. x IN s /\ (!y. ~(y IN s)))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SET_TAC []),2,4;
    (!(x :A). !y. (\(x :A). \y. F) x y ==> l x y) /\
    woset (\(x :A). \y. F) /\
    (!(x :A). x IN fld l ==> (?y. y IN fld (\(x :A). \y. F) /\ l x y)) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [woset; FLD_TRIVIAL; NOT_IN_EMPTY])),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "(\\x y. F):A->A->bool")),2,4,6;
  ~(fld l = {})
  ==> (?w.
           (!x y. w x y ==> l x y) /\
           woset w /\
           (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [7]
  proof
    assume ~(fld l = {}) [8];
    (?(r :(A->bool)->(A->bool)->bool). ordinal r /\ (!x. x IN fld r)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [IN; WO_ORDINAL]),2,8;
    ?r. ordinal r /\ fld r = (:A->bool) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNIV]),2,8,9;
    !r.
    fld r = (:A->bool)
    ==> ordinal r
    ==> (?w.
       (!x y. w x y ==> l x y) /\
       woset w /\
       (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [11]
    proof
      let r be (A->bool)->(A->bool)->bool;
      assume fld r = (:A->bool) [12];
      assume ordinal r [13];
      !f g w.
          (!z. r z w /\ ~(z = w) ==> f z = g z)
          ==> (if ?x.
                      x IN fld l /\
                      (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               then @x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               else @x. x IN fld l) =
              (if ?x.
                      x IN fld l /\
                      (!v. r v w /\ ~(v = w) ==> ~l x (g v))
               then @x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (g v))
               else @x. x IN fld l) [14]
      proof
        let f g be (A->bool)->A;
        let w be A->bool;
        assume !z. r z w /\ ~(z = w) ==> f z = g z [15];
        (?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) =
        (?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,13,12,15;
        !x.
            (x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) =
            (x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [17]
        proof
          let x be A;
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,13,12,15;
        (\x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) =
        (\x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABS_TAC),2,8,13,12,15,17;
        (@x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) =
        (@x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),2,8,13,12,15,18;
        (?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) =
        (?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) /\
        (@x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (g v))) =
        (@x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,15,16,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(p <=> p') /\\ x' = x\n      ==> (if p then x else a) = (if p' then x' else a)"))),2,8,13,12,15,20;
      !f g w.
          (!z. (\x y. r x y /\ ~(x = y)) z w ==> f z = g z)
          ==> (if ?x.
                      x IN fld l /\
                      (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               then @x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               else @x. x IN fld l) =
              (if ?x.
                      x IN fld l /\
                      (!v. r v w /\ ~(v = w) ==> ~l x (g v))
               then @x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (g v))
               else @x. x IN fld l) [21]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),2,8,13,12,14;
      (!x y. x IN fld r /\ y IN fld r ==> r x y \/ r y x) /\
      WF (\x y. r x y /\ ~(x = y))
      ==> (?f.
               !w.
                   f w =
                   (if ?x.
                           x IN fld l /\
                           (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    then @x.
                             x IN fld l /\
                             (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    else @x. x IN fld l)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MATCH_MP_TAC (MATCH_MP WF_REC)) CONJUNCT2)),2,8,13,12,21;
      woset r
      ==> (?f.
               !w.
                   f w =
                   (if ?x.
                           x IN fld l /\
                           (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    then @x.
                             x IN fld l /\
                             (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    else @x. x IN fld l)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [WOSET_WF; properly]),2,8,13,12,22;
      ?f.
          !w.
              f w =
              (if ?x.
                      x IN fld l /\
                      (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               then @x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (f v))
               else @x. x IN fld l) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ORDINAL_IMP_WOSET))),2,8,13,12,23;
      !f.
          (!w.
               f w =
               (if ?x.
                       x IN fld l /\
                       (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                then @x.
                         x IN fld l /\
                         (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                else @x. x IN fld l))
          ==> (?w.
                   (!x y. w x y ==> l x y) /\
                   woset w /\
                   (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [25]
      proof
        let f be (A->bool)->A;
        assume !w.
                   f w =
                   (if ?x.
                           x IN fld l /\
                           (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    then @x.
                             x IN fld l /\
                             (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                    else @x. x IN fld l) [26];
        !w. f w IN fld l [27]
        proof
          let w be A->bool;
          (?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v)))
          ==> (@x.
                   x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))) IN
              fld l [28]
          proof
            assume ?x.
                       x IN fld l /\
                       (!v. r v w /\ ~(v = w) ==> ~l x (f v)) [29];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,13,12,26,29;
          ~(?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v)))
          ==> (@x. x IN fld l) IN fld l [30]
          proof
            assume ~(?x.
                         x IN fld l /\
                         (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [31];
            ?x. x IN fld l [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY]),2,8,13,12,26,31;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),2,8,13,12,26,31,32;
          (if ?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v))
           then @x.
                    x IN fld l /\
                    (!v. r v w /\ ~(v = w) ==> ~l x (f v))
           else @x. x IN fld l) IN
          fld l [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,8,13,12,26,28,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),2,8,13,12,26,33;
        (!w. f w IN fld l)
        ==> (?w.
                 (!x y. w x y ==> l x y) /\
                 woset w /\
                 (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [34]
        proof
          assume !w. f w IN fld l [35];
          !w.
              (!x. x IN fld l ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))
              ==> fld r w [36]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,8,13,12,26,35;
          (!w.
               ?x. x IN fld l /\ (!v. r v w /\ ~(v = w) ==> ~l x (f v)))
          ==> F [37]
          proof
            assume !w.
                       ?x.
                           x IN fld l /\
                           (!v. r v w /\ ~(v = w) ==> ~l x (f v)) [38];
            !v w. (f v = f w ==> v = w) ==> f w = f v ==> w = v [39]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),2,8,13,26,35,38;
            !v w. r v w ==> f v = f w ==> v = w [40]
            proof
              let v w be A->bool;
              r v w ==> f v = f w ==> v = w [41]
              proof
                assume r v w [42];
                ~(v = w) ==> ~(f v = f w) [43]
                proof
                  assume ~(v = w) [44];
                  ~(v = w)
                  ==> r v w
                  ==> (!w.
                           ?x.
                               x IN fld l /\
                               (!v. r v w /\ ~(v = w) ==> ~l x (f v)))
                  ==> (!w. f w IN fld l)
                  ==> ordinal r
                  ==> ~(fld l = {})
                  ==> poset l /\
                      (!x y.
                           x IN fld l /\ y IN fld l ==> l x y \/ l y x)
                  ==> ~(!v'. r v' w /\ ~(v' = w) ==> ~l (f v) (f v')) [45]
                  proof
                    assume ~(v = w) [46];
                    assume r v w [47];
                    assume !w.
                               ?x.
                                   x IN fld l /\
                                   (!v.
                                        r v w /\ ~(v = w)
                                        ==> ~l x (f v)) [48];
                    assume !w. f w IN fld l [49];
                    assume ordinal r [50];
                    assume ~(fld l = {}) [51];
                    assume poset l /\
                           (!x y.
                                x IN fld l /\ y IN fld l
                                ==> l x y \/ l y x) [52];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),52,51,50,49,48,47,46;
                  ~(!v'. r v' w /\ ~(v' = w) ==> ~l (f v) (f v')) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [TOSET_POSET])),2,8,13,35,38,42,44,45;
                  ((?x.
                        x IN fld l /\
                        (!v. r v w /\ ~(v = w) ==> ~l x (f v)))
                   ==> f v IN fld l /\
                       (!v'. r v' w /\ ~(v' = w) ==> ~l (f v) (f v')))
                  ==> F [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),2,8,13,35,38,42,44,53;
                  ~(f v =
                    (@x.
                         x IN fld l /\
                         (!v. r v w /\ ~(v = w) ==> ~l x (f v)))) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP (MESON [] (parse_term "(y = @x. P x) ==> (?x. P x) ==> P y"))))),2,8,13,35,38,42,44,54;
                  ~(f v =
                    (if ?x.
                            x IN fld l /\
                            (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                     then @x.
                              x IN fld l /\
                              (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                     else @x. x IN fld l)) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),2,8,13,35,38,42,44,55;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun t -> GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [t])),2,8,13,26,35,38,42,44,56;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),2,8,13,26,35,38,42,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,8,13,26,35,38,41;
            (!v w. (f v = f w ==> v = w) ==> f w = f v ==> w = v) /\
            (!v w. r v w ==> f v = f w ==> v = w) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,26,35,38,39,40;
            (!x y. r x y \/ r y x) ==> (!v w. f v = f w ==> v = w) [58]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x y. P x y ==> P y x) /\\ (!x y. R x y ==> P x y)\n        ==> (!x y. R x y \\/ R y x) ==> (!x y. P x y)"))),2,8,13,26,35,38,57;
            (!x y. (:A->bool) x /\ (:A->bool) y ==> r x y \/ r y x)
            ==> (!v w. f v = f w ==> v = w) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIV]),2,8,13,26,35,38,58;
            (!x y. fld r x /\ fld r y ==> r x y \/ r y x)
            ==> (!v w. f v = f w ==> v = w) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),2,8,13,12,26,35,38,59;
            !v w. f v = f w ==> v = w [61] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) ((o) ((o) MP_TAC (el 3)) CONJUNCTS)
        (REWRITE_RULE
           [REWRITE_RULE [SUBSET; GSYM MEMBER_NOT_EMPTY; IN] woset]))
     (MATCH_MP ORDINAL_IMP_WOSET))),2,8,13,12,26,35,38,60;
            !g. ~(!v. g (f v) = v) [62]
            proof
              let g be A->A->bool;
              ~(!x. g (f (\x. ~g x x)) x = ~g x x) [63]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),2,8,13,12,26,35,38;
              g (f (\x. ~g x x)) = (\x. ~g x x) ==> F [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),2,8,13,12,26,35,38,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\x:A. ~(g x x)")))),2,8,13,12,26,35,38,64;
            (!v w. f v = f w ==> v = w) ==> F [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INJECTIVE_LEFT_INVERSE; NOT_EXISTS_THM]),2,8,13,12,26,35,38,62;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!v w:A->bool. f v:A = f w ==> v = w") MP_TAC),2,8,13,12,26,35,38,61,65;
          ~(!w.
                ?x.
                    x IN fld l /\
                    (!v. r v w /\ ~(v = w) ==> ~l x (f v))) [66]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),2,8,13,12,26,35,37;
          ~(!w.
                ?x.
                    ~(x IN fld l
                      ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))) [67]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_IMP;
  NOT_EXISTS_THM;
  TAUT (parse_term "~(p /\\ q /\\ r) <=> (p /\\ q ==> ~r)")]),2,8,13,12,26,35,66;
          ~(!w.
                ~(!x.
                      x IN fld l
                      ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))) [68]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [NOT_FORALL_THM]),2,8,13,12,26,35,67;
          ?w. !x. x IN fld l ==> (?v. r v w /\ ~(v = w) /\ l x (f v)) [69]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "(?w. P w) <=> ~(!w. ~P w)")]),2,8,13,12,26,35,68;
          (!w.
               (!x.
                    x IN fld l ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))
               ==> fld r w) /\
          (?w. !x. x IN fld l ==> (?v. r v w /\ ~(v = w) /\ l x (f v))) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,26,35,36,69;
          ?w.
              (!x. x IN fld l ==> (?v. r v w /\ ~(v = w) /\ l x (f v))) /\
              (!z.
                   (!x.
                        x IN fld l
                        ==> (?v. r v z /\ ~(v = z) /\ l x (f v)))
                   ==> r w z) [71] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) ((o) ((o) MATCH_MP_TAC last) CONJUNCTS)
        (REWRITE_RULE
           [REWRITE_RULE [SUBSET; GSYM MEMBER_NOT_EMPTY; IN] woset]))
     (MATCH_MP ORDINAL_IMP_WOSET))),2,8,13,12,26,35,70;
          !w.
              (!z.
                   (!x.
                        x IN fld l
                        ==> (?v. r v z /\ ~(v = z) /\ l x (f v)))
                   ==> r w z)
              ==> (!x.
                       x IN fld l
                       ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))
              ==> (?w.
                       (!x y. w x y ==> l x y) /\
                       woset w /\
                       (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [72]
          proof
            let w be A->bool;
            assume !z.
                       (!x.
                            x IN fld l
                            ==> (?v. r v z /\ ~(v = z) /\ l x (f v)))
                       ==> r w z [73];
            assume !x.
                       x IN fld l
                       ==> (?v. r v w /\ ~(v = w) /\ l x (f v)) [74];
            !x y. ~(y = w) ==> r y w ==> r x y ==> l (f x) (f y) [75]
            proof
              let x y be A->bool;
              assume ~(y = w) [76];
              assume r y w [77];
              assume r x y [78];
              ~(y = w)
              ==> r y w
              ==> r x y
              ==> (!z.
                       (!x.
                            x IN fld l
                            ==> (?v. r v z /\ ~(v = z) /\ l x (f v)))
                       ==> r w z)
              ==> (!x.
                       x IN fld l
                       ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))
              ==> (!w. f w IN fld l)
              ==> (!w.
                       f w =
                       (if ?x.
                               x IN fld l /\
                               (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                        then @x.
                                 x IN fld l /\
                                 (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                        else @x. x IN fld l))
              ==> fld r = (:A->bool)
              ==> ordinal r
              ==> ~(fld l = {})
              ==> poset l /\
                  (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
              ==> l (f x) (f y) \/ l (f y) (f x) [79]
              proof
                assume ~(y = w) [80];
                assume r y w [81];
                assume r x y [82];
                assume !z.
                           (!x.
                                x IN fld l
                                ==> (?v.
                                         r v z /\ ~(v = z) /\ l x (f v)))
                           ==> r w z [83];
                assume !x.
                           x IN fld l
                           ==> (?v. r v w /\ ~(v = w) /\ l x (f v)) [84];
                assume !w. f w IN fld l [85];
                assume !w.
                           f w =
                           (if ?x.
                                   x IN fld l /\
                                   (!v.
                                        r v w /\ ~(v = w)
                                        ==> ~l x (f v))
                            then @x.
                                     x IN fld l /\
                                     (!v.
                                          r v w /\ ~(v = w)
                                          ==> ~l x (f v))
                            else @x. x IN fld l) [86];
                assume fld r = (:A->bool) [87];
                assume ordinal r [88];
                assume ~(fld l = {}) [89];
                assume poset l /\
                       (!x y.
                            x IN fld l /\ y IN fld l ==> l x y \/ l y x) [90];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),90,89,88,87,86,85,84,83,82,81,80;
              l (f x) (f y) \/ l (f y) (f x) [91]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [TOSET_POSET])),2,8,13,12,26,35,74,73,78,77,76,79;
              ~(y = x) ==> ~l (f y) (f x) [92]
              proof
                assume ~(y = x) [93];
                (?x.
                     x IN fld l /\
                     (!v. r v y /\ ~(v = y) ==> ~l x (f v)))
                ==> ~l
                     (@x.
                          x IN fld l /\
                          (!v. r v y /\ ~(v = y) ==> ~l x (f v)))
                     (f x) [94]
                proof
                  assume ?x.
                             x IN fld l /\
                             (!v. r v y /\ ~(v = y) ==> ~l x (f v)) [95];
                  r x y /\ ~(x = y) [96]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),2,8,13,12,35,74,73,78,77,76,93;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) ((o) MATCH_MP_TAC CONJUNCT2) SELECT_RULE)),2,8,13,12,35,74,73,78,77,76,93,95,96;
                ~(?x.
                      x IN fld l /\
                      (!v. r v y /\ ~(v = y) ==> ~l x (f v)))
                ==> ~l (@x. x IN fld l) (f x) [97]
                proof
                  assume ~(?x.
                               x IN fld l /\
                               (!v. r v y /\ ~(v = y) ==> ~l x (f v))) [98];
                  (!x. fld r x ==> r x x) /\
                  (!x y z. r x y /\ r y z ==> r x z) /\
                  (!x y. r x y /\ r y x ==> x = y) /\
                  (!x y. fld r x /\ fld r y ==> r x y \/ r y x) /\
                  (!s.
                       (!x. s x ==> fld r x) /\ (?x. s x)
                       ==> (?x. s x /\ (!y. s y ==> r x y)))
                  ==> ~l (@x. x IN fld l) (f x) [99]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,8,13,12,35,74,73,78,77,76,93,98;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o)
     ((o) MP_TAC
        (REWRITE_RULE
           [REWRITE_RULE [SUBSET; GSYM MEMBER_NOT_EMPTY; IN] woset]))
     (MATCH_MP ORDINAL_IMP_WOSET))),2,8,13,12,35,74,73,78,77,76,93,98,99;
                ~l
                 (if ?x.
                         x IN fld l /\
                         (!v. r v y /\ ~(v = y) ==> ~l x (f v))
                  then @x.
                           x IN fld l /\
                           (!v. r v y /\ ~(v = y) ==> ~l x (f v))
                  else @x. x IN fld l)
                 (f x) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),2,8,13,12,35,74,73,78,77,76,93,94,97;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [th])),2,8,13,12,26,35,74,73,78,77,76,93,100;
              ~(f y = f x) ==> ~l (f y) (f x) [101]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ASSUME_TAC
     (MATCH_MP (MESON [] (parse_term "~(f x = f y) ==> ~(x = y)"))))),2,8,13,12,26,35,74,73,78,77,76,92;
              (l (f x) (f y) \/ l (f y) (f x)) /\
              (~(f y = f x) ==> ~l (f y) (f x)) [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,26,35,74,73,78,77,76,91,101;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term "(l a b \\/ l b a) /\\ (~(b = a) ==> ~l b a) ==> l a b"))),2,8,13,12,26,35,74,73,78,77,76,102;
            !x y. r x y /\ r y w /\ ~(y = w) ==> l (f x) (f y) [103]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),2,8,13,12,26,35,74,73,75;
            (!x y. r x y /\ r y w /\ ~(y = w) ==> l (f x) (f y))
            ==> (?w.
                     (!x y. w x y ==> l x y) /\
                     woset w /\
                     (!x. x IN fld l ==> (?y. y IN fld w /\ l x y))) [104]
            proof
              assume !x y. r x y /\ r y w /\ ~(y = w) ==> l (f x) (f y) [105];
              (!x y. r x y /\ r y w /\ ~(y = w) ==> l (f x) (f y))
              ==> (!z.
                       (!x.
                            x IN fld l
                            ==> (?v. r v z /\ ~(v = z) /\ l x (f v)))
                       ==> r w z)
              ==> (!x.
                       x IN fld l
                       ==> (?v. r v w /\ ~(v = w) /\ l x (f v)))
              ==> (!w. f w IN fld l)
              ==> (!w.
                       f w =
                       (if ?x.
                               x IN fld l /\
                               (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                        then @x.
                                 x IN fld l /\
                                 (!v. r v w /\ ~(v = w) ==> ~l x (f v))
                        else @x. x IN fld l))
              ==> fld r = (:A->bool)
              ==> ordinal r
              ==> ~(fld l = {})
              ==> poset l /\
                  (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
              ==> (!x.
                       (?y.
                            (?x'. x = f x' /\ r x' w /\ ~(x' = w)) /\
                            (?x. y = f x /\ r x w /\ ~(x = w)) /\
                            l x y \/
                            (?x. y = f x /\ r x w /\ ~(x = w)) /\
                            (?x'. x = f x' /\ r x' w /\ ~(x' = w)) /\
                            l y x) =
                       (?x'. x = f x' /\ r x' w /\ ~(x' = w))) [106]
              proof
                assume !x y.
                           r x y /\ r y w /\ ~(y = w) ==> l (f x) (f y) [107];
                assume !z.
                           (!x.
                                x IN fld l
                                ==> (?v.
                                         r v z /\ ~(v = z) /\ l x (f v)))
                           ==> r w z [108];
                assume !x.
                           x IN fld l
                           ==> (?v. r v w /\ ~(v = w) /\ l x (f v)) [109];
                assume !w. f w IN fld l [110];
                assume !w.
                           f w =
                           (if ?x.
                                   x IN fld l /\
                                   (!v.
                                        r v w /\ ~(v = w)
                                        ==> ~l x (f v))
                            then @x.
                                     x IN fld l /\
                                     (!v.
                                          r v w /\ ~(v = w)
                                          ==> ~l x (f v))
                            else @x. x IN fld l) [111];
                assume fld r = (:A->bool) [112];
                assume ordinal r [113];
                assume ~(fld l = {}) [114];
                assume poset l /\
                       (!x y.
                            x IN fld l /\ y IN fld l ==> l x y \/ l y x) [115];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),115,114,113,112,111,110,109,108,107;
              !x.
                  (?y.
                       (?x'. x = f x' /\ r x' w /\ ~(x' = w)) /\
                       (?x. y = f x /\ r x w /\ ~(x = w)) /\
                       l x y \/
                       (?x. y = f x /\ r x w /\ ~(x = w)) /\
                       (?x'. x = f x' /\ r x' w /\ ~(x' = w)) /\
                       l y x) =
                  (?x'. x = f x' /\ r x' w /\ ~(x' = w)) [116]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [TOSET_POSET])),2,8,13,12,26,35,74,73,105,106;
              !x.
                  (x IN
                   fld
                   (\x y.
                        (?x'. x = f x' /\ r x' w /\ ~(x' = w)) /\
                        (?x. y = f x /\ r x w /\ ~(x = w)) /\
                        l x y)) =
                  (?x'. x = f x' /\ r x' w /\ ~(x' = w)) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN; REWRITE_RULE [IN] IN_FLD]),2,8,13,12,26,35,74,73,105,116;
              !x.
                  (x IN
                   fld
                   (\x y.
                        x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                        y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                        l x y)) =
                  (x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),2,8,13,12,26,35,74,73,105,117;
              fld
              (\x y.
                   x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   l x y) =
              IMAGE f {v' | r v' w /\ ~(v' = w)} [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),2,8,13,12,26,35,74,73,105,118;
              fld
              (\x y.
                   x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   l x y) =
              IMAGE f {v' | r v' w /\ ~(v' = w)}
              ==> (!x y.
                       (\x y.
                            x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            l x y)
                       x
                       y
                       ==> l x y) /\
                  woset
                  (\x y.
                       x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                       y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                       l x y) /\
                  (!x.
                       x IN fld l
                       ==> (?y.
                                y IN
                                fld
                                (\x y.
                                     x IN
                                     IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                     y IN
                                     IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                     l x y) /\
                                l x y)) [120]
              proof
                assume fld
                       (\x y.
                            x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            l x y) =
                       IMAGE f {v' | r v' w /\ ~(v' = w)} [121];
                !x y.
                    (\x y.
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l x y)
                    x
                    y
                    ==> l x y [122]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [SUBSET; FORALL_PAIR_THM; IN])),2,8,13,12,26,35,74,73,105,121;
                (!x y. x IN fld l /\ y IN fld l ==> l x y \/ l y x)
                ==> poset l
                ==> (!x.
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                         ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             l x x) /\
                    (!x y z.
                         (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                          y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                          l x y) /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l y z
                         ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             l x z) /\
                    (!x y.
                         (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                          y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                          l x y) /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l y x
                         ==> x = y) /\
                    (!x y.
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                         ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             l x y \/
                             y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             l y x) /\
                    (!s.
                         (!x.
                              s x
                              ==> x IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                         (?x. s x)
                         ==> (?x.
                                  s x /\
                                  (!y.
                                       s y
                                       ==> x IN
                                           IMAGE f
                                           {v' | r v' w /\ ~(v' = w)} /\
                                           y IN
                                           IMAGE f
                                           {v' | r v' w /\ ~(v' = w)} /\
                                           l x y))) [123]
                proof
                  assume !x y.
                             x IN fld l /\ y IN fld l
                             ==> l x y \/ l y x [124];
                  assume poset l [125];
                  (!x y. l x y /\ l y x ==> x = y)
                  ==> (!x y z. l x y /\ l y z ==> l x z)
                  ==> (!x. x IN fld l ==> l x x)
                  ==> (!x.
                           x IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                           ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               l x x) /\
                      (!x y z.
                           (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            l x y) /\
                           y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                           z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                           l y z
                           ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               l x z) /\
                      (!x y.
                           (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                            l x y) /\
                           y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                           x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                           l y x
                           ==> x = y) /\
                      (!x y.
                           x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                           y IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                           ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               l x y \/
                               y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               l y x) /\
                      (!s.
                           (!x.
                                s x
                                ==> x IN
                                    IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                           (?x. s x)
                           ==> (?x.
                                    s x /\
                                    (!y.
                                         s y
                                         ==> x IN
                                             IMAGE f
                                             {v' | r v' w /\ ~(v' = w)} /\
                                             y IN
                                             IMAGE f
                                             {v' | r v' w /\ ~(v' = w)} /\
                                             l x y))) [126]
                  proof
                    assume !x y. l x y /\ l y x ==> x = y [127];
                    assume !x y z. l x y /\ l y z ==> l x z [128];
                    assume !x. x IN fld l ==> l x x [129];
                    (((!x.
                           x IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                           ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               l x x) /\
                      (!x y z.
                           ((((x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                              l x y) /\
                             y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                            z IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                           l y z
                           ==> (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                z IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                               l x z)) /\
                     (!x y.
                          ((((x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                              y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                             l x y) /\
                            y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                           x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                          l y x
                          ==> x = y)) /\
                    (!x y.
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                         ==> (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                              y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                             l x y \/
                             (y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                              x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                             l y x) [130]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127;
                    !P.
                        (!x.
                             P x
                             ==> x IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                        (?x. P x)
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [131]
                    proof
                      let P be A->bool;
                      !x.
                          P x
                          ==> (!x.
                                   P x
                                   ==> x IN
                                       IMAGE f
                                       {v' | r v' w /\ ~(v' = w)})
                          ==> (?x.
                                   P x /\
                                   (!y.
                                        P y
                                        ==> x IN
                                            IMAGE f
                                            {v' | r v' w /\ ~(v' = w)} /\
                                            l x y)) [132]
                      proof
                        let x be A;
                        assume P x [133];
                        assume !x.
                                   P x
                                   ==> x IN
                                       IMAGE f
                                       {v' | r v' w /\ ~(v' = w)} [134];
                        (!x. P (f x) ==> fld r x) /\ (?x. P (f x)) [135]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133;
                        !z.
                            (!y. P (f y) ==> r z y)
                            ==> P (f z)
                            ==> (?x.
                                     P x /\
                                     (!y.
                                          P y
                                          ==> x IN
                                              IMAGE f
                                              {v' | r v' w /\ ~(v' = w)} /\
                                              l x y)) [136]
                        proof
                          let z be A->bool;
                          assume !y. P (f y) ==> r z y [137];
                          assume P (f z) [138];
                          !y.
                              y IN {v' | r v' w /\ ~(v' = w)} /\
                              P (f y)
                              ==> f z IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                  l (f z) (f y) [139]
                          proof
                            let y be A->bool;
                            P (f y)
                            ==> ~(y = w)
                            ==> r y w
                            ==> f z IN
                                IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                l (f z) (f y) [140]
                            proof
                              assume P (f y) [141];
                              assume ~(y = w) [142];
                              assume r y w [143];
                              f z IN IMAGE f {v' | r v' w /\ ~(v' = w)} [144]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,143,142,141,138;
                              l (f z) (f y) [145]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,143,142,141;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,143,142,141,144,145;
                            (r y w /\ ~(y = w)) /\ P (f y)
                            ==> f z IN
                                IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                l (f z) (f y) [146]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,140;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,146;
                          !x.
                              x IN {v' | r v' w /\ ~(v' = w)} /\
                              P (f x)
                              ==> f z IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                  l (f z) (f x) [147]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:A->bool")),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,139;
                          !y.
                              P y
                              ==> f z IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                  l (f z) y [148]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (SET_RULE
           (parse_term
              "(!z. P z ==> z IN IMAGE f s)\n    ==> (!x. x IN s /\\ P(f x) ==> Q(f x))\n        ==> !y. P y ==> Q y"))))),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,147;
                          P (f z) /\
                          (!y.
                               P y
                               ==> f z IN
                                   IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                   l (f z) y) [149]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,138,148;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(f:(A->bool)->A) z")),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,138,137,149;
                        (?x. P (f x) /\ (!y. P (f y) ==> r x y))
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [150]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "z:A->bool") STRIP_ASSUME_TAC)),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,136;
                        ((!x. P (f x) ==> fld r x) /\ (?x. P (f x))
                         ==> (?x. P (f x) /\ (!y. P (f y) ==> r x y)))
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [151]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,135,150;
                        ((!x. (\x. P (f x)) x ==> fld r x) /\
                         (?x. (\x. P (f x)) x)
                         ==> (?x.
                                  (\x. P (f x)) x /\
                                  (!y. (\x. P (f x)) y ==> r x y)))
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [152]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,151;
                        (!x. fld r x ==> r x x) /\
                        (!x y z. r x y /\ r y z ==> r x z) /\
                        (!x y. r x y /\ r y x ==> x = y) /\
                        (!x y. fld r x /\ fld r y ==> r x y \/ r y x) /\
                        (!s.
                             (!x. s x ==> fld r x) /\ (?x. s x)
                             ==> (?x. s x /\ (!y. s y ==> r x y)))
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [153]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o)
     ((o) ((o) MP_TAC (SPEC (parse_term "\\x:A->bool. (P:A->bool) (f x)")))
        last) CONJUNCTS)),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,152;
                        woset r
                        ==> (?x.
                                 P x /\
                                 (!y.
                                      P y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [154]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REWRITE_RULE [SUBSET; GSYM MEMBER_NOT_EMPTY; IN] woset]),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,153;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ORDINAL_IMP_WOSET))),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,134,133,154;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,132;
                    !s.
                        (!x.
                             s x
                             ==> x IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                        (?x. s x)
                        ==> (?x.
                                 s x /\
                                 (!y.
                                      s y
                                      ==> x IN
                                          IMAGE f
                                          {v' | r v' w /\ ~(v' = w)} /\
                                          l x y)) [155]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "P:A->bool")),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,131;
                    !s.
                        (!x.
                             s x
                             ==> x IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                        (?x. s x)
                        ==> (?x.
                                 s x /\
                                 (!y.
                                      s y
                                      ==> (x IN
                                           IMAGE f
                                           {v' | r v' w /\ ~(v' = w)} /\
                                           y IN
                                           IMAGE f
                                           {v' | r v' w /\ ~(v' = w)}) /\
                                          l x y)) [156]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,155;
                    ((((!x.
                            x IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                            ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                l x x) /\
                       (!x y z.
                            ((((x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                               l x y) /\
                              y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                             z IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                            l y z
                            ==> (x IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                 z IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                                l x z)) /\
                      (!x y.
                           ((((x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                              l x y) /\
                             y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                            x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                           l y x
                           ==> x = y)) /\
                     (!x y.
                          x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                          y IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                          ==> (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               y IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                              l x y \/
                              (y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                               x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                              l y x)) /\
                    (!s.
                         (!x.
                              s x
                              ==> x IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                         (?x. s x)
                         ==> (?x.
                                  s x /\
                                  (!y.
                                       s y
                                       ==> (x IN
                                            IMAGE f
                                            {v' | r v' w /\ ~(v' = w)} /\
                                            y IN
                                            IMAGE f
                                            {v' | r v' w /\ ~(v' = w)}) /\
                                           l x y))) [157]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,130,156;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC]),2,8,13,12,26,35,74,73,105,121,125,124,129,128,127,157;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [poset]))),2,8,13,12,26,35,74,73,105,121,125,124,126;
                (!x.
                     x IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                     ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l x x) /\
                (!x y z.
                     (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                      y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                      l x y) /\
                     y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     l y z
                     ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         z IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l x z) /\
                (!x y.
                     (x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                      y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                      l x y) /\
                     y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     l y x
                     ==> x = y) /\
                (!x y.
                     x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     y IN IMAGE f {v' | r v' w /\ ~(v' = w)}
                     ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l x y \/
                         y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                         l y x) /\
                (!s.
                     (!x.
                          s x
                          ==> x IN IMAGE f {v' | r v' w /\ ~(v' = w)}) /\
                     (?x. s x)
                     ==> (?x.
                              s x /\
                              (!y.
                                   s y
                                   ==> x IN
                                       IMAGE f
                                       {v' | r v' w /\ ~(v' = w)} /\
                                       y IN
                                       IMAGE f
                                       {v' | r v' w /\ ~(v' = w)} /\
                                       l x y))) [158]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) STRIP_ASSUME_TAC (GEN_REWRITE_RULE I [TOSET_POSET]))),2,8,13,12,26,35,74,73,105,121,123;
                woset
                (\x y.
                     x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                     l x y) [159]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [REWRITE_RULE [SET_RULE (parse_term "fld l x <=> x IN fld l")]
     (REWRITE_RULE [SUBSET; GSYM MEMBER_NOT_EMPTY; IN] woset)]),2,8,13,12,26,35,74,73,105,121,158;
                !x.
                    x IN fld l
                    ==> (?x'.
                             x' IN {v' | r v' w /\ ~(v' = w)} /\
                             l x (f x')) [160]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),2,8,13,12,26,35,74,73,105,121;
                !x.
                    x IN fld l
                    ==> (?y.
                             y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                             l x y) [161]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE]),2,8,13,12,26,35,74,73,105,121,160;
                !x.
                    x IN fld l
                    ==> (?y.
                             y IN
                             fld
                             (\x y.
                                  x IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                  y IN
                                  IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                  l x y) /\
                             l x y) [162]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,8,13,12,26,35,74,73,105,121,161;
              qed
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC)),2,8,13,12,26,35,74,73,105,121,122,159,162;
              (!x y.
                   (\x y.
                        x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                        y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                        l x y)
                   x
                   y
                   ==> l x y) /\
              woset
              (\x y.
                   x IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   y IN IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                   l x y) /\
              (!x.
                   x IN fld l
                   ==> (?y.
                            y IN
                            fld
                            (\x y.
                                 x IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                 y IN
                                 IMAGE f {v' | r v' w /\ ~(v' = w)} /\
                                 l x y) /\
                            l x y)) [163] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "fld(\\ x y. x IN IMAGE (f:(A->bool)->A) {v | r v w /\\ ~(v = w)} /\\\n               y IN IMAGE (f:(A->bool)->A) {v | r v w /\\ ~(v = w)} /\\\n               l x y) =\n    IMAGE f {v | r v w /\\ ~(v = w)}")
  ASSUME_TAC)),2,8,13,12,26,35,74,73,105,119,120;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\x y. x IN IMAGE (f:(A->bool)->A) {v | r v w /\\ ~(v = w)} /\\\n                    y IN IMAGE (f:(A->bool)->A) {v | r v w /\\ ~(v = w)} /\\\n                    l x y")),2,8,13,12,26,35,74,73,105,163;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x y. r x y /\\ r y w /\\ ~(y = w) ==> l((f:(A->bool)->A) x) (f y)")
  ASSUME_TAC),2,8,13,12,26,35,74,73,103,104;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?w:A->bool. (!x. x IN fld l ==> ?v. r v w /\\ ~(v = w) /\\ l (x:A) (f v)) /\\\n                !z. (!x. x IN fld l ==> ?v. r v z /\\ ~(v = z) /\\ l x (f v))\n                    ==> r w z")
  STRIP_ASSUME_TAC),2,8,13,12,26,35,71,72;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!w. (f:(A->bool)->A) w IN fld l") ASSUME_TAC),2,8,13,12,26,27,34;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?f. !w. f w = if ?x:A. x IN fld l /\\\n                           !v:A->bool. r v w /\\ ~(v = w) ==> ~l x (f v)\n                  then @x:A. x IN fld l /\\\n                             !v. r v w /\\ ~(v = w) ==> ~l x (f v)\n                  else @x:A. x IN fld l")
  STRIP_ASSUME_TAC),2,8,13,12,24,25;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "?r. ordinal r /\\ fld r = (:A->bool)")
  STRIP_ASSUME_TAC),2,8,10,11;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "fld l:A->bool = {}")),2,3,7;
|miz}));;

(* ========================================================================= *)
(* All you wanted to know about reflexive symmetric and transitive closures. *)
(* ========================================================================= *)

prioritize_num();;

let RULE_INDUCT_TAC =
  MATCH_MP_TAC o DISCH_ALL o SPEC_ALL o UNDISCH o SPEC_ALL;;

(* ------------------------------------------------------------------------- *)
(* Little lemmas about equivalent forms of symmetry and transitivity.        *)
(* ------------------------------------------------------------------------- *)

let SYM_ALT = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) <=> (!x y. R x y <=> R y x)`,
  ("@binding:Library/rstc.ml:14:4:SYM_ALT:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> R y x) <=> (forall x y. R x y <=> R y x))
proof
  let R be A->A->bool;
  now [forward]
    assume forall x y. R x y ==> R y x [hyp];
    let x y be A;
    thus R x y <=> R y x
    proof
      now [forward2]
        assume R x y [hyp2];
        thus R y x by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp2;
      end;
      now [backward]
        assume R y x [hyp3];
        thus R x y by (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp3;
      end;
    qed by EQ_TAC, forward2, backward;
  end;
  now [backward2]
    assume forall x y. R x y <=> R y x [hyp4];
    let x y be A;
    assume R x y [hyp5];
    thus R y x by (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [th]) THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp4, hyp5;
  end;
qed by EQ_TAC, forward, backward2;
|miz}));;

let TRANS_ALT = Miz3_inline.prove
 (`!(R:A->A->bool) (S:A->A->bool) U.
        (!x z. (?y. R x y /\ S y z) ==> U x z) <=>
        (!x y z. R x y /\ S y z ==> U x z)`,
  ("@binding:Library/rstc.ml:21:4:TRANS_ALT:0", {miz|!(R:A->A->bool) (S:A->A->bool) U. ((forall x z. (exists y. R x y /\ S y z) ==> U x z) <=>
(forall x y z. R x y /\ S y z ==> U x z))
proof
  let R S U be A->A->bool;
  now [forward]
    assume forall x z y. R x y /\ S y z ==> U x z [hyp];
    thus forall x y z. R x y /\ S y z ==> U x z by ASM_REWRITE_TAC [], hyp;
  end;
  now [backward]
    assume forall x y z. R x y /\ S y z ==> U x z [hyp2];
    thus forall x z y. R x y /\ S y z ==> U x z by ASM_REWRITE_TAC [], hyp2;
  end;
  (forall x z y. R x y /\ S y z ==> U x z) <=>
  (forall x y z. R x y /\ S y z ==> U x z) [sufficient] by EQ_TAC, forward, backward;
qed by ONCE_REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive closure                                                         *)
(* ------------------------------------------------------------------------- *)

let RC_RULES,RC_INDUCT,RC_CASES = new_inductive_definition
  `(!x y. R x y ==> RC R x y) /\
   (!x:A. RC R x x)`;;

let RC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RC R x y`,
  ("@binding:Library/rstc.ml:36:4:RC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> RC R x y) by REWRITE_TAC [RC_RULES];
|miz}));;

let RC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RC R x x`,
  ("@binding:Library/rstc.ml:40:4:RC_REFL:0", {miz|!(R:A->A->bool) x. (RC R x x) by REWRITE_TAC [RC_RULES];
|miz}));;

let RC_EXPLICIT = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RC R x y <=> R x y \/ (x = y)`,
  ("@binding:Library/rstc.ml:44:4:RC_EXPLICIT:0", {miz|!(R:A->A->bool) x y. (RC R x y <=> R x y \/ x = y) by REWRITE_TAC [RC_CASES; EQ_SYM_EQ];
|miz}));;

let RC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
            (!x y. RC R x y ==> RC S x y)`,
  ("@binding:Library/rstc.ml:48:4:RC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. RC R x y ==> RC S x y)) by MESON_TAC [RC_CASES];
|miz}));;

let RC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RC R = R) <=> !x. R x x`,
  ("@binding:Library/rstc.ml:54:4:RC_CLOSED:0", {miz|!(R:A->A->bool). (RC R = R <=> (forall x. R x x)) by (REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT] THEN MESON_TAC []);
|miz}));;

let RC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RC(RC R) = RC R`,
  ("@binding:Library/rstc.ml:58:4:RC_IDEMP:0", {miz|!(R:A->A->bool). (RC (RC R) = RC R) by REWRITE_TAC [RC_CLOSED; RC_REFL];
|miz}));;

let RC_SYM = Miz3_inline.prove
 (`!R:A->A->bool.
        (!x y. R x y ==> R y x) ==> (!x y. RC R x y ==> RC R y x)`,
  ("@binding:Library/rstc.ml:62:4:RC_SYM:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> R y x) ==> (forall x y. RC R x y ==> RC R y x)) by MESON_TAC [RC_CASES];
|miz}));;

let RC_TRANS = Miz3_inline.prove
 (`!R:A->A->bool.
        (!x y z. R x y /\ R y z ==> R x z) ==>
        (!x y z. RC R x y /\ RC R y z ==> RC R x z)`,
  ("@binding:Library/rstc.ml:67:4:RC_TRANS:0", {miz|!(R:A->A->bool). ((forall x y z. R x y /\ R y z ==> R x z)
==> (forall x y z. RC R x y /\ RC R y z ==> RC R x z)) by (REWRITE_TAC [RC_CASES] THEN MESON_TAC []);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Symmetric closure                                                         *)
(* ------------------------------------------------------------------------- *)

let SC_RULES,SC_INDUCT,SC_CASES = new_inductive_definition
  `(!x y. R x y ==> SC R x y) /\
   (!x:A y. SC R x y ==> SC R y x)`;;

let SC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> SC R x y`,
  ("@binding:Library/rstc.ml:81:4:SC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> SC R x y) by REWRITE_TAC [SC_RULES];
|miz}));;

let SC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC R x y ==> SC R y x`,
  ("@binding:Library/rstc.ml:85:4:SC_SYM:0", {miz|!(R:A->A->bool) x y. (SC R x y ==> SC R y x) by REWRITE_TAC [SC_RULES];
|miz}));;

let SC_EXPLICIT = Miz3_inline.prove
 (`!R:A->A->bool. SC(R) x y <=> R x y \/ R y x`,
  ("@binding:Library/rstc.ml:89:4:SC_EXPLICIT:0", {miz|parameter y x be A;
forall R. SC R x y <=> R x y \/ R y x
proof
  let R be A->A->bool;
  SC R x y ==> R x y \/ R y x [forward]
  proof
    (forall x y. R x y ==> R x y \/ R y x) /\
    (forall x y. R x y \/ R y x ==> R y x \/ R x y) [sufficient] by MESON_TAC [];
  qed by RULE_INDUCT_TAC SC_INDUCT, sufficient;
  R x y \/ R y x ==> SC R x y [backward] by MESON_TAC [SC_CASES];
qed by EQ_TAC, forward, backward;
|miz}));;

let SC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. SC R x y ==> SC S x y)`,
  ("@binding:Library/rstc.ml:94:4:SC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. SC R x y ==> SC S x y)) by MESON_TAC [SC_EXPLICIT];
|miz}));;

let SC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (SC R = R) <=> !x y. R x y ==> R y x`,
  ("@binding:Library/rstc.ml:100:4:SC_CLOSED:0", {miz|!(R:A->A->bool). (SC R = R <=> (forall x y. R x y ==> R y x)) by (REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT] THEN MESON_TAC []);
|miz}));;

let SC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. SC(SC R) = SC R`,
  ("@binding:Library/rstc.ml:104:4:SC_IDEMP:0", {miz|!(R:A->A->bool). (SC (SC R) = SC R) by REWRITE_TAC [SC_CLOSED; SC_SYM];
|miz}));;

let SC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> (!x. SC R x x)`,
  ("@binding:Library/rstc.ml:108:4:SC_REFL:0", {miz|!(R:A->A->bool). ((forall x. R x x) ==> (forall x. SC R x x)) by MESON_TAC [SC_EXPLICIT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Transitive closure                                                        *)
(* ------------------------------------------------------------------------- *)

let TC_RULES,TC_INDUCT,TC_CASES = new_inductive_definition
   `(!x y. R x y ==> TC R x y) /\
    (!(x:A) y z. TC R x y /\ TC R y z ==> TC R x z)`;;

let TC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> TC R x y`,
  ("@binding:Library/rstc.ml:120:4:TC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> TC R x y) by REWRITE_TAC [TC_RULES];
|miz}));;

let TC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. TC R x y /\ TC R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:124:4:TC_TRANS:0", {miz|!(R:A->A->bool) x y z. (TC R x y /\ TC R y z ==> TC R x z) by REWRITE_TAC [TC_RULES];
|miz}));;

let TC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. TC R x y ==> TC S x y)`,
  ("@binding:Library/rstc.ml:128:4:TC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. TC R x y ==> TC S x y))
proof
  let R S be A->A->bool;
  assume forall x y. R x y ==> S x y [hyp];
  (forall x y. R x y ==> TC S x y) /\
  (forall x y z. TC S x y /\ TC S y z ==> TC S x z) [sufficient] by ASM_MESON_TAC [TC_RULES], hyp;
qed by MATCH_MP_TAC TC_INDUCT, sufficient;
|miz}));;

let TC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (TC R = R) <=> !x y z. R x y /\ R y z ==> R x z`,
  ("@binding:Library/rstc.ml:135:4:TC_CLOSED:0", {miz|!(R:A->A->bool). (TC R = R <=> (forall x y z. R x y /\ R y z ==> R x z))
proof
  let R be A->A->bool;
  (forall x x'. TC R x x' <=> R x x')
  ==> (forall x y z. R x y /\ R y z ==> R x z) [forward] by MESON_TAC [TC_RULES];
  now [backward]
    assume forall x y z. R x y /\ R y z ==> R x z [hyp];
    let x x' be A;
    thus TC R x x' <=> R x x'
    proof
      TC R x x' ==> R x x' [forward2]
      proof
        (forall x y. R x y ==> R x y) /\
        (forall x y z. R x y /\ R y z ==> R x z) [sufficient2] by ASM_MESON_TAC [], hyp;
      qed by RULE_INDUCT_TAC TC_INDUCT, hyp, sufficient2;
      R x x' ==> TC R x x' [backward2] by MESON_TAC [TC_RULES], hyp;
    qed by EQ_TAC, forward2, backward2;
  end;
  (forall x x'. TC R x x' <=> R x x') <=>
  (forall x y z. R x y /\ R y z ==> R x z) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let TC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. TC(TC R) = TC R`,
  ("@binding:Library/rstc.ml:143:4:TC_IDEMP:0", {miz|!(R:A->A->bool). (TC (TC R) = TC R) by REWRITE_TAC [TC_CLOSED; TC_TRANS];
|miz}));;

let TC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> (!x. TC R x x)`,
  ("@binding:Library/rstc.ml:147:4:TC_REFL:0", {miz|!(R:A->A->bool). ((forall x. R x x) ==> (forall x. TC R x x)) by MESON_TAC [TC_INC];
|miz}));;

let TC_SYM = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) ==> (!x y. TC R x y ==> TC R y x)`,
  ("@binding:Library/rstc.ml:151:4:TC_SYM:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> R y x) ==> (forall x y. TC R x y ==> TC R y x))
proof
  let R be A->A->bool;
  assume forall x y. R x y ==> R y x [hyp];
  (forall x y. R x y ==> TC R y x) /\
  (forall x y z. TC R y x /\ TC R z y ==> TC R z x) [sufficient] by ASM_MESON_TAC [TC_RULES], hyp;
qed by MATCH_MP_TAC TC_INDUCT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Commutativity properties of the three basic closure operations            *)
(* ------------------------------------------------------------------------- *)

let RC_SC = Miz3_inline.prove
 (`!R:A->A->bool. RC(SC R) = SC(RC R)`,
  ("@binding:Library/rstc.ml:160:4:RC_SC:0", {miz|!(R:A->A->bool). (RC (SC R) = SC (RC R)) by (REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT; SC_EXPLICIT] THEN MESON_TAC []);
|miz}));;

let SC_RC = Miz3_inline.prove
 (`!R:A->A->bool. SC(RC R) = RC(SC R)`,
  ("@binding:Library/rstc.ml:164:4:SC_RC:0", {miz|!(R:A->A->bool). (SC (RC R) = RC (SC R)) by REWRITE_TAC [RC_SC];
|miz}));;

let RC_TC = Miz3_inline.prove
 (`!R:A->A->bool. RC(TC R) = TC(RC R)`,
  ("@binding:Library/rstc.ml:168:4:RC_TC:0", {miz|!(R:A->A->bool). (RC (TC R) = TC (RC R))
proof
  (!(R :A->A->bool). forall x x'. RC (TC R) x x' <=> TC (RC R) x x') [sufficient]
  proof
    let R be A->A->bool;
    let x x' be A;
    RC (TC R) x x' ==> TC (RC R) x x' [forward]
    proof
      (forall x y. TC R x y ==> TC (RC R) x y) /\ (forall x. TC (RC R) x x) [sufficient2] by MESON_TAC [TC_RULES; RC_RULES; TC_MONO];
    qed by RULE_INDUCT_TAC RC_INDUCT, sufficient2;
    TC (RC R) x x' ==> RC (TC R) x x' [backward]
    proof
      (forall x y. RC R x y ==> RC (TC R) x y) /\
      (forall x y z. RC (TC R) x y /\ RC (TC R) y z ==> RC (TC R) x z) [sufficient3] by MESON_TAC [RC_TRANS; TC_RULES; RC_MONO];
    qed by RULE_INDUCT_TAC TC_INDUCT, sufficient3;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let TC_RC = Miz3_inline.prove
 (`!R:A->A->bool. TC(RC R) = RC(TC R)`,
  ("@binding:Library/rstc.ml:174:4:TC_RC:0", {miz|!(R:A->A->bool). (TC (RC R) = RC (TC R)) by REWRITE_TAC [RC_TC];
|miz}));;

let TC_SC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC(TC R) x y ==> TC(SC R) x y`,
  ("@binding:Library/rstc.ml:178:4:TC_SC:0", {miz|!(R:A->A->bool) x y. (SC (TC R) x y ==> TC (SC R) x y)
proof
  let R be A->A->bool;
  (forall x y. TC R x y ==> TC (SC R) x y) /\
  (forall x y. TC (SC R) x y ==> TC (SC R) y x) [sufficient] by MESON_TAC [TC_MONO; TC_SYM; SC_RULES];
qed by MATCH_MP_TAC SC_INDUCT, sufficient;
|miz}));;

let SC_TC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. SC(TC R) x y ==> TC(SC R) x y`,
  ("@binding:Library/rstc.ml:183:4:SC_TC:0", {miz|!(R:A->A->bool) x y. (SC (TC R) x y ==> TC (SC R) x y) by REWRITE_TAC [TC_SC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Left and right variants of TC.                                            *)
(* ------------------------------------------------------------------------- *)

let TC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. TC R x y /\ R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:191:4:TC_TRANS_L:0", {miz|!(R:A->A->bool) x y z. (TC R x y /\ R y z ==> TC R x z) by MESON_TAC [TC_RULES];
|miz}));;

let TC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ TC R y z ==> TC R x z`,
  ("@binding:Library/rstc.ml:195:4:TC_TRANS_R:0", {miz|!(R:A->A->bool) x y z. (R x y /\ TC R y z ==> TC R x z) by MESON_TAC [TC_RULES];
|miz}));;

let TC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. TC R x z <=> R x z \/ (?y. TC R x y /\ R y z)`,
  ("@binding:Library/rstc.ml:199:4:TC_CASES_L:0", {miz|!(R:A->A->bool) x z. (TC R x z <=> R x z \/ (exists y. TC R x y /\ R y z))
proof
  let R be A->A->bool;
  let x z be A;
  TC R x z ==> R x z \/ (exists y. TC R x y /\ R y z) [forward]
  proof
    (forall x y. R x y ==> R x y \/ (exists y'. TC R x y' /\ R y' y)) /\
    (forall x y z.
         (R x y \/ (exists y'. TC R x y' /\ R y' y)) /\
         (R y z \/ (exists y'. TC R y y' /\ R y' z))
         ==> R x z \/ (exists y. TC R x y /\ R y z)) [sufficient] by MESON_TAC [TC_RULES];
  qed by RULE_INDUCT_TAC TC_INDUCT, sufficient;
  R x z \/ (exists y. TC R x y /\ R y z) ==> TC R x z [backward] by MESON_TAC [TC_RULES];
qed by EQ_TAC, forward, backward;
|miz}));;

let TC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. TC R x z <=> R x z \/ (?y. R x y /\ TC R y z)`,
  ("@binding:Library/rstc.ml:204:4:TC_CASES_R:0", {miz|!(R:A->A->bool) x z. (TC R x z <=> R x z \/ (exists y. R x y /\ TC R y z))
proof
  let R be A->A->bool;
  let x z be A;
  TC R x z ==> R x z \/ (exists y. R x y /\ TC R y z) [forward]
  proof
    (forall x y. R x y ==> R x y \/ (exists y'. R x y' /\ TC R y' y)) /\
    (forall x y z.
         (R x y \/ (exists y'. R x y' /\ TC R y' y)) /\
         (R y z \/ (exists y'. R y y' /\ TC R y' z))
         ==> R x z \/ (exists y. R x y /\ TC R y z)) [sufficient] by MESON_TAC [TC_RULES];
  qed by RULE_INDUCT_TAC TC_INDUCT, sufficient;
  R x z \/ (exists y. R x y /\ TC R y z) ==> TC R x z [backward] by MESON_TAC [TC_RULES];
qed by EQ_TAC, forward, backward;
|miz}));;

let TC_INDUCT_L = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x y z. P x y /\ R y z ==> P x z) ==>
            (!x y. TC R x y ==> P x y)`,
  ("@binding:Library/rstc.ml:209:4:TC_INDUCT_L:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x y z. P x y /\ R y z ==> P x z)
==> (forall x y. TC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x y. R x y ==> P x y) /\
  (forall x y z. P x y /\ R y z ==> P x z) [hyp];
  forall y z. TC R y z ==> (forall x. P x y ==> P x z) [first]
  proof
    (forall x y. R x y ==> (forall x'. P x' x ==> P x' y)) /\
    (forall x y z.
         (forall x'. P x' x ==> P x' y) /\ (forall x. P x y ==> P x z)
         ==> (forall x'. P x' x ==> P x' z)) [sufficient] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC TC_INDUCT, sufficient;
  (forall y z. TC R y z ==> (forall x. P x y ==> P x z))
  ==> (forall x y. TC R x y ==> P x y) [second] by ASM_MESON_TAC [TC_CASES_R], hyp;
qed by SUBGOAL_THEN `!y:A z. TC(R) y z ==> !x:A. P x y ==> P x z`
  MP_TAC, hyp, first, second;
|miz}));;

let TC_INDUCT_R = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x z. (?y. R x y /\ P y z) ==> P x z) ==>
            (!x y. TC R x y ==> P x y)`,
  ("@binding:Library/rstc.ml:218:4:TC_INDUCT_R:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x z. (exists y. R x y /\ P y z) ==> P x z)
==> (forall x y. TC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x y. R x y ==> P x y) /\
  (forall x z. (exists y. R x y /\ P y z) ==> P x z) [hyp];
  forall x y. TC R x y ==> (forall z. P y z ==> P x z) [first]
  proof
    (forall x y. R x y ==> (forall z. P y z ==> P x z)) /\
    (forall x y z.
         (forall z. P y z ==> P x z) /\ (forall z'. P z z' ==> P y z')
         ==> (forall z'. P z z' ==> P x z')) [sufficient] by ASM_MESON_TAC [], hyp;
  qed by MATCH_MP_TAC TC_INDUCT, sufficient;
  (forall x y. TC R x y ==> (forall z. P y z ==> P x z))
  ==> (forall x y. TC R x y ==> P x y) [second] by ASM_MESON_TAC [TC_CASES_L], hyp;
qed by SUBGOAL_THEN `!x:A y. TC(R) x y ==> !z:A. P y z ==> P x z`
  MP_TAC, hyp, first, second;
|miz}));;

let WF_TC = Miz3_inline.prove
 (`!R:A->A->bool. WF(TC R) <=> WF(R)`,
  ("@binding:Library/rstc.ml:227:4:WF_TC:0", {miz|!(R:A->A->bool). (WF (TC R) <=> WF R)
proof
  let R be A->A->bool;
  WF (TC R) ==> WF R [forward] by MESON_TAC [WF_SUBSET; TC_INC];
  WF R ==> WF (TC R) [backward]
  proof
    (forall P.
         (exists x. P x) ==> (exists x. P x /\ (forall y. R y x ==> ~P y)))
    ==> (forall P.
             (exists x. P x)
             ==> (exists x. P x /\ (forall y. TC R y x ==> ~P y))) [sufficient]
    proof
      assume forall P.
          (exists x. P x) ==> (exists x. P x /\ (forall y. R y x ==> ~P y)) [hyp];
      let P be A->bool;
      (exists x. (\y. exists z. P z /\ TC R z y) x)
      ==> (exists x.
               (\y. exists z. P z /\ TC R z y) x /\
               (forall y. R y x ==> ~(\y. exists z. P z /\ TC R z y) y)) [fact] by SPEC `\y:A. ?z. P z /\ TC(R) z y`, hyp;
      ((exists x. (\y. exists z. P z /\ TC R z y) x)
       ==> (exists x.
                (\y. exists z. P z /\ TC R z y) x /\
                (forall y. R y x ==> ~(\y. exists z. P z /\ TC R z y) y)))
      ==> (exists x. P x)
      ==> (exists x. P x /\ (forall y. TC R y x ==> ~P y)) [sufficient2] by (REWRITE_TAC [] THEN MESON_TAC [TC_CASES_L]);
    qed by MATCH_MP_TAC, sufficient2, fact;
  qed by REWRITE_TAC [WF], sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive symmetric closure                                               *)
(* ------------------------------------------------------------------------- *)

let RSC = new_definition
  `RSC(R:A->A->bool) = RC(SC R)`;;

let RSC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:242:4:RSC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> RSC R x y) by (REWRITE_TAC [RSC] THEN MESON_TAC [RC_INC; SC_INC]);
|miz}));;

let RSC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RSC R x x`,
  ("@binding:Library/rstc.ml:246:4:RSC_REFL:0", {miz|!(R:A->A->bool) x. (RSC R x x) by REWRITE_TAC [RSC; RC_REFL];
|miz}));;

let RSC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSC R x y ==> RSC R y x`,
  ("@binding:Library/rstc.ml:250:4:RSC_SYM:0", {miz|!(R:A->A->bool) x y. (RSC R x y ==> RSC R y x) by REWRITE_TAC [RSC; RC_SC; SC_SYM];
|miz}));;

let RSC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSC R x y <=> (x = y) \/ R x y \/ R y x`,
  ("@binding:Library/rstc.ml:254:4:RSC_CASES:0", {miz|!(R:A->A->bool) x y. (RSC R x y <=> x = y \/ R x y \/ R y x) by REWRITE_TAC [RSC; RC_EXPLICIT; SC_EXPLICIT; DISJ_ACI];
|miz}));;

let RSC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y. P x y ==> P y x)
        ==>  !x y. RSC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:258:4:RSC_INDUCT:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x. P x x) /\
(forall x y. P x y ==> P y x)
==> (forall x y. RSC R x y ==> P x y)) by (REWRITE_TAC [RSC; RC_EXPLICIT; SC_EXPLICIT] THEN MESON_TAC []);
|miz}));;

let RSC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RSC R x y ==> RSC S x y)`,
  ("@binding:Library/rstc.ml:266:4:RSC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. RSC R x y ==> RSC S x y)) by (REWRITE_TAC [RSC] THEN MESON_TAC [SC_MONO; RC_MONO]);
|miz}));;

let RSC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RSC R = R) <=> (!x. R x x) /\ (!x y. R x y ==> R y x)`,
  ("@binding:Library/rstc.ml:272:4:RSC_CLOSED:0", {miz|!(R:A->A->bool). (RSC R = R <=> (forall x. R x x) /\ (forall x y. R x y ==> R y x)) by (REWRITE_TAC [FUN_EQ_THM; RSC; RC_EXPLICIT; SC_EXPLICIT] THEN MESON_TAC []);
|miz}));;

let RSC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RSC(RSC R) = RSC R`,
  ("@binding:Library/rstc.ml:276:4:RSC_IDEMP:0", {miz|!(R:A->A->bool). (RSC (RSC R) = RSC R) by REWRITE_TAC [RSC_CLOSED; RSC_REFL; RSC_SYM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive transitive closure                                              *)
(* ------------------------------------------------------------------------- *)

let RTC = new_definition
  `RTC(R:A->A->bool) = RC(TC R)`;;

let RTC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:287:4:RTC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> RTC R x y) by (REWRITE_TAC [RTC] THEN MESON_TAC [RC_INC; TC_INC]);
|miz}));;

let RTC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RTC R x x`,
  ("@binding:Library/rstc.ml:291:4:RTC_REFL:0", {miz|!(R:A->A->bool) x. (RTC R x x) by REWRITE_TAC [RTC; RC_REFL];
|miz}));;

let RTC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RTC R x y /\ RTC R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:295:4:RTC_TRANS:0", {miz|!(R:A->A->bool) x y z. (RTC R x y /\ RTC R y z ==> RTC R x z) by REWRITE_TAC [RTC; RC_TC; TC_TRANS];
|miz}));;

let RTC_RULES = Miz3_inline.prove
 (`!(R:A->A->bool).
        (!x y. R x y ==> RTC R x y) /\
        (!x. RTC R x x) /\
        (!x y z. RTC R x y /\ RTC R y z ==> RTC R x z)`,
  ("@binding:Library/rstc.ml:299:4:RTC_RULES:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> RTC R x y) /\
(forall x. RTC R x x) /\
(forall x y z. RTC R x y /\ RTC R y z ==> RTC R x z)) by REWRITE_TAC [RTC_INC; RTC_REFL; RTC_TRANS];
|miz}));;

let RTC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RTC R x y /\ R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:306:4:RTC_TRANS_L:0", {miz|!(R:A->A->bool) x y z. (RTC R x y /\ R y z ==> RTC R x z) by (REWRITE_TAC [RTC; RC_TC] THEN MESON_TAC [TC_TRANS_L; RC_INC]);
|miz}));;

let RTC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ RTC R y z ==> RTC R x z`,
  ("@binding:Library/rstc.ml:310:4:RTC_TRANS_R:0", {miz|!(R:A->A->bool) x y z. (R x y /\ RTC R y z ==> RTC R x z) by (REWRITE_TAC [RTC; RC_TC] THEN MESON_TAC [TC_TRANS_R; RC_INC]);
|miz}));;

let RTC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. RTC R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:314:4:RTC_CASES:0", {miz|!(R:A->A->bool) x z. (RTC R x z <=> x = z \/ (exists y. RTC R x y /\ RTC R y z)) by (REWRITE_TAC [RTC; RC_EXPLICIT] THEN MESON_TAC [TC_TRANS]);
|miz}));;

let RTC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. RTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:318:4:RTC_CASES_L:0", {miz|!(R:A->A->bool) x z. (RTC R x z <=> x = z \/ (exists y. RTC R x y /\ R y z)) by (REWRITE_TAC [RTC; RC_EXPLICIT] THEN MESON_TAC [TC_CASES_L; TC_TRANS_L]);
|miz}));;

let RTC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RTC R x z <=> (x = z) \/ ?y. R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:322:4:RTC_CASES_R:0", {miz|!(R:A->A->bool) x z. (RTC R x z <=> x = z \/ (exists y. R x y /\ RTC R y z)) by (REWRITE_TAC [RTC; RC_EXPLICIT] THEN MESON_TAC [TC_CASES_R; TC_TRANS_R]);
|miz}));;

let RTC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y z. P x y /\ P y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:326:4:RTC_INDUCT:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x. P x x) /\
(forall x y z. P x y /\ P y z ==> P x z)
==> (forall x y. RTC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x y. R x y ==> P x y) /\
  (forall x. P x x) /\
  (forall x y z. P x y /\ P y z ==> P x z) [hyp];
  (forall x y. RC R x y ==> P x y) /\
  (forall x y z. P x y /\ P y z ==> P x z) [sufficient2] by (REWRITE_TAC [RC_EXPLICIT] THEN ASM_MESON_TAC []), hyp;
  forall x y. TC (RC R) x y ==> P x y [sufficient] by MATCH_MP_TAC TC_INDUCT, sufficient2;
qed by REWRITE_TAC [RTC; RC_TC], sufficient;
|miz}));;

let RTC_INDUCT_L = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x. P x x) /\
        (!x y z. P x y /\ R y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:335:4:RTC_INDUCT_L:0", {miz|!(R:A->A->bool) P. ((forall x. P x x) /\ (forall x y z. P x y /\ R y z ==> P x z)
==> (forall x y. RTC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x. P x x) /\ (forall x y z. P x y /\ R y z ==> P x z) [hyp];
  (forall x y. RC R x y ==> P x y) /\
  (forall x y z. P x y /\ RC R y z ==> P x z) [sufficient2] by (REWRITE_TAC [RC_EXPLICIT] THEN ASM_MESON_TAC []), hyp;
  forall x y. TC (RC R) x y ==> P x y [sufficient] by MATCH_MP_TAC TC_INDUCT_L, sufficient2;
qed by REWRITE_TAC [RTC; RC_TC], sufficient;
|miz}));;

let RTC_INDUCT_R = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x. P x x) /\
        (!x y z. R x y /\ P y z ==> P x z)
        ==> !x y. RTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:344:4:RTC_INDUCT_R:0", {miz|!(R:A->A->bool) P. ((forall x. P x x) /\ (forall x y z. R x y /\ P y z ==> P x z)
==> (forall x y. RTC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x. P x x) /\ (forall x y z. R x y /\ P y z ==> P x z) [hyp];
  (forall x y. RC R x y ==> P x y) /\
  (forall x z. (exists y. RC R x y /\ P y z) ==> P x z) [sufficient2] by (REWRITE_TAC [RC_EXPLICIT] THEN ASM_MESON_TAC []), hyp;
  forall x y. TC (RC R) x y ==> P x y [sufficient] by MATCH_MP_TAC TC_INDUCT_R, sufficient2;
qed by REWRITE_TAC [RTC; RC_TC], sufficient;
|miz}));;

let RTC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RTC R x y ==> RTC S x y)`,
  ("@binding:Library/rstc.ml:353:4:RTC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. RTC R x y ==> RTC S x y)) by (REWRITE_TAC [RTC] THEN MESON_TAC [RC_MONO; TC_MONO]);
|miz}));;

let RTC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RTC R = R) <=> (!x. R x x) /\
                                  (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:359:4:RTC_CLOSED:0", {miz|!(R:A->A->bool). (RTC R = R <=>
(forall x. R x x) /\ (forall x y z. R x y /\ R y z ==> R x z)) by (REWRITE_TAC [FUN_EQ_THM; RTC; RC_EXPLICIT] THEN MESON_TAC [TC_CLOSED; TC_RULES]);
|miz}));;

let RTC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RTC(RTC R) = RTC R`,
  ("@binding:Library/rstc.ml:365:4:RTC_IDEMP:0", {miz|!(R:A->A->bool). (RTC (RTC R) = RTC R) by REWRITE_TAC [RTC_CLOSED; RTC_REFL; RTC_TRANS];
|miz}));;

let RTC_SYM = Miz3_inline.prove
 (`!R:A->A->bool. (!x y. R x y ==> R y x) ==> (!x y. RTC R x y ==> RTC R y x)`,
  ("@binding:Library/rstc.ml:369:4:RTC_SYM:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> R y x) ==> (forall x y. RTC R x y ==> RTC R y x)) by (REWRITE_TAC [RTC] THEN MESON_TAC [RC_SYM; TC_SYM]);
|miz}));;

let RTC_STUTTER = Miz3_inline.prove
 (`RTC R = RTC (\x y. R x y /\ ~(x = y))`,
  ("@binding:Library/rstc.ml:373:4:RTC_STUTTER:0", {miz|parameter R be ?145090->?145090->bool;
RTC R = RTC (\x y. R x y /\ ~(x = y))
proof
  forall x x'. RC R x x' <=> RC (\x y. R x y /\ ~(x = y)) x x' [sufficient3] by (REWRITE_TAC [RC_CASES] THEN MESON_TAC []);
  RC R = RC (\x y. R x y /\ ~(x = y)) [sufficient2] by REWRITE_TAC [FUN_EQ_THM], sufficient3;
  TC (RC R) = TC (RC (\x y. R x y /\ ~(x = y))) [sufficient] by AP_TERM_TAC, sufficient2;
qed by REWRITE_TAC [RC_TC; RTC], sufficient;
|miz}));;

let TC_RTC_CASES_L = Miz3_inline.prove
 (`TC R x z <=> ?y. RTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:379:4:TC_RTC_CASES_L:0", {miz|parameter x z be ?145110;
parameter R be ?145110->?145110->bool;
TC R x z <=> (exists y. RTC R x y /\ R y z) by (REWRITE_TAC [RTC; RC_CASES] THEN MESON_TAC [TC_CASES_L; TC_INC]);
|miz}));;

let TC_RTC_CASES_R = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:383:4:TC_RTC_CASES_R:0", {miz|!(R:?145137->?145137->bool) x z. (TC R x z <=> (exists y. R x y /\ RTC R y z)) by (REWRITE_TAC [RTC; RC_CASES] THEN MESON_TAC [TC_CASES_R; TC_INC]);
|miz}));;

let TC_TC_RTC_CASES = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. TC R x y /\ RTC R y z`,
  ("@binding:Library/rstc.ml:387:4:TC_TC_RTC_CASES:0", {miz|!(R:?145158->?145158->bool) x z. (TC R x z <=> (exists y. TC R x y /\ RTC R y z)) by (REWRITE_TAC [RTC; RC_CASES] THEN MESON_TAC [TC_TRANS]);
|miz}));;

let TC_RTC_TC_CASES = Miz3_inline.prove
 (`!R x z. TC R x z <=> ?y. RTC R x y /\ TC R y z`,
  ("@binding:Library/rstc.ml:391:4:TC_RTC_TC_CASES:0", {miz|!(R:?145191->?145191->bool) x z. (TC R x z <=> (exists y. RTC R x y /\ TC R y z)) by (REWRITE_TAC [RTC; RC_CASES] THEN MESON_TAC [TC_TRANS]);
|miz}));;

let RTC_NE_IMP_TC = Miz3_inline.prove
 (`!R x y. RTC R x y /\ ~(x = y) ==> TC R x y`,
  ("@binding:Library/rstc.ml:395:4:RTC_NE_IMP_TC:0", {miz|!(R:?145231->?145231->bool) x y. (RTC R x y /\ ~(x = y) ==> TC R x y)
proof
  let R be ?145231->?145231->bool;
  (forall x y. R x y ==> ~(x = y) ==> TC R x y) /\
  (forall x. ~(x = x) ==> TC R x x) /\
  (forall x y z.
       (~(x = y) ==> TC R x y) /\ (~(y = z) ==> TC R y z)
       ==> ~(x = z)
       ==> TC R x z) [sufficient2] by (REWRITE_TAC [] THEN MESON_TAC [TC_INC; TC_CASES]);
  forall x y. RTC R x y ==> ~(x = y) ==> TC R x y [sufficient] by MATCH_MP_TAC RTC_INDUCT, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM IMP_IMP], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Symmetric transitive closure                                              *)
(* ------------------------------------------------------------------------- *)

let STC = new_definition
  `STC(R:A->A->bool) = TC(SC R)`;;

let STC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:408:4:STC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> STC R x y) by (REWRITE_TAC [STC] THEN MESON_TAC [SC_INC; TC_INC]);
|miz}));;

let STC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. STC R x y ==> STC R y x`,
  ("@binding:Library/rstc.ml:412:4:STC_SYM:0", {miz|!(R:A->A->bool) x y. (STC R x y ==> STC R y x) by (REWRITE_TAC [STC] THEN MESON_TAC [TC_SYM; SC_SYM]);
|miz}));;

let STC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. STC R x y /\ STC R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:416:4:STC_TRANS:0", {miz|!(R:A->A->bool) x y z. (STC R x y /\ STC R y z ==> STC R x z) by REWRITE_TAC [STC; TC_TRANS];
|miz}));;

let STC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. STC R x y /\ R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:420:4:STC_TRANS_L:0", {miz|!(R:A->A->bool) x y z. (STC R x y /\ R y z ==> STC R x z) by (REWRITE_TAC [STC] THEN MESON_TAC [TC_TRANS_L; SC_INC]);
|miz}));;

let STC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ STC R y z ==> STC R x z`,
  ("@binding:Library/rstc.ml:424:4:STC_TRANS_R:0", {miz|!(R:A->A->bool) x y z. (R x y /\ STC R y z ==> STC R x z) by (REWRITE_TAC [STC] THEN MESON_TAC [TC_TRANS_R; SC_INC]);
|miz}));;

let STC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. STC R x y /\ STC R y z`,
  ("@binding:Library/rstc.ml:428:4:STC_CASES:0", {miz|!(R:A->A->bool) x z. (STC R x z <=> R x z \/ STC R z x \/ (exists y. STC R x y /\ STC R y z)) by (REWRITE_TAC [STC] THEN MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC]);
|miz}));;

let STC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. STC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:433:4:STC_CASES_L:0", {miz|!(R:A->A->bool) x z. (STC R x z <=> R x z \/ STC R z x \/ (exists y. STC R x y /\ R y z)) by (REWRITE_TAC [STC] THEN MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC]);
|miz}));;

let STC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. STC R x z <=> R x z \/ STC R z x \/
                                      ?y. R x y /\ STC R y z`,
  ("@binding:Library/rstc.ml:438:4:STC_CASES_R:0", {miz|!(R:A->A->bool) x z. (STC R x z <=> R x z \/ STC R z x \/ (exists y. R x y /\ STC R y z)) by (REWRITE_TAC [STC] THEN MESON_TAC [SC_SYM; TC_SYM; TC_INC; TC_TRANS; SC_INC]);
|miz}));;

let STC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x y. P x y ==> P y x) /\
        (!x y z. P x y /\ P y z ==> P x z) ==>
                !x y. STC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:443:4:STC_INDUCT:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x y. P x y ==> P y x) /\
(forall x y z. P x y /\ P y z ==> P x z)
==> (forall x y. STC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x y. R x y ==> P x y) /\
  (forall x y. P x y ==> P y x) /\
  (forall x y z. P x y /\ P y z ==> P x z) [hyp];
  (forall x y. SC R x y ==> P x y) /\
  (forall x y z. P x y /\ P y z ==> P x z) [sufficient2] by ASM_MESON_TAC [SC_EXPLICIT], hyp;
  forall x y. TC (SC R) x y ==> P x y [sufficient] by MATCH_MP_TAC TC_INDUCT, sufficient2;
qed by REWRITE_TAC [STC], sufficient;
|miz}));;

let STC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. STC R x y ==> STC S x y)`,
  ("@binding:Library/rstc.ml:452:4:STC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y) ==> (forall x y. STC R x y ==> STC S x y)) by (REWRITE_TAC [STC] THEN MESON_TAC [SC_MONO; TC_MONO]);
|miz}));;

let STC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (STC R = R) <=> (!x y. R x y ==> R y x) /\
                                  (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:458:4:STC_CLOSED:0", {miz|!(R:A->A->bool). (STC R = R <=>
(forall x y. R x y ==> R y x) /\
(forall x y z. R x y /\ R y z ==> R x z))
proof
  let R be A->A->bool;
  TC (SC R) = R
  ==> (forall x y. R x y ==> R y x) /\
      (forall x y z. R x y /\ R y z ==> R x z) [forward] by (DISCH_THEN ((o) SUBST1_TAC SYM) THEN MESON_TAC [TC_TRANS; TC_SYM; SC_SYM]);
  (forall x y. R x y ==> R y x) /\
  (forall x y z. R x y /\ R y z ==> R x z)
  ==> TC (SC R) = R [backward] by (REWRITE_TAC [GSYM SC_CLOSED; GSYM TC_CLOSED] THEN MESON_TAC []);
  TC (SC R) = R <=>
  (forall x y. R x y ==> R y x) /\
  (forall x y z. R x y /\ R y z ==> R x z) [sufficient] by EQ_TAC, forward, backward;
qed by REWRITE_TAC [STC; SC_EXPLICIT], sufficient;
|miz}));;

let STC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. STC(STC R) = STC R`,
  ("@binding:Library/rstc.ml:465:4:STC_IDEMP:0", {miz|!(R:A->A->bool). (STC (STC R) = STC R) by REWRITE_TAC [STC_CLOSED; STC_SYM; STC_TRANS];
|miz}));;

let STC_REFL = Miz3_inline.prove
 (`!R:A->A->bool. (!x. R x x) ==> !x. STC R x x`,
  ("@binding:Library/rstc.ml:469:4:STC_REFL:0", {miz|!(R:A->A->bool). ((forall x. R x x) ==> (forall x. STC R x x)) by MESON_TAC [STC_INC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Reflexive symmetric transitive closure (smallest equivalence relation)    *)
(* ------------------------------------------------------------------------- *)

let RSTC = new_definition
  `RSTC(R:A->A->bool) = RC(TC(SC R))`;;

let RSTC_INC = Miz3_inline.prove
 (`!(R:A->A->bool) x y. R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:480:4:RSTC_INC:0", {miz|!(R:A->A->bool) x y. (R x y ==> RSTC R x y) by (REWRITE_TAC [RSTC] THEN MESON_TAC [RC_INC; TC_INC; SC_INC]);
|miz}));;

let RSTC_REFL = Miz3_inline.prove
 (`!(R:A->A->bool) x. RSTC R x x`,
  ("@binding:Library/rstc.ml:484:4:RSTC_REFL:0", {miz|!(R:A->A->bool) x. (RSTC R x x) by REWRITE_TAC [RSTC; RC_REFL];
|miz}));;

let RSTC_SYM = Miz3_inline.prove
 (`!(R:A->A->bool) x y. RSTC R x y ==> RSTC R y x`,
  ("@binding:Library/rstc.ml:488:4:RSTC_SYM:0", {miz|!(R:A->A->bool) x y. (RSTC R x y ==> RSTC R y x) by (REWRITE_TAC [RSTC] THEN MESON_TAC [SC_SYM; TC_SYM; RC_SYM]);
|miz}));;

let RSTC_TRANS = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RSTC R x y /\ RSTC R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:492:4:RSTC_TRANS:0", {miz|!(R:A->A->bool) x y z. (RSTC R x y /\ RSTC R y z ==> RSTC R x z) by REWRITE_TAC [RSTC; RC_TC; TC_TRANS];
|miz}));;

let RSTC_RULES = Miz3_inline.prove
 (`!(R:A->A->bool).
        (!x y. R x y ==> RSTC R x y) /\
        (!x. RSTC R x x) /\
        (!x y. RSTC R x y ==> RSTC R y x) /\
        (!x y z. RSTC R x y /\ RSTC R y z ==> RSTC R x z)`,
  ("@binding:Library/rstc.ml:496:4:RSTC_RULES:0", {miz|!(R:A->A->bool). ((forall x y. R x y ==> RSTC R x y) /\
(forall x. RSTC R x x) /\
(forall x y. RSTC R x y ==> RSTC R y x) /\
(forall x y z. RSTC R x y /\ RSTC R y z ==> RSTC R x z)) by REWRITE_TAC [RSTC_INC; RSTC_REFL; RSTC_SYM; RSTC_TRANS];
|miz}));;

let RSTC_TRANS_L = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. RSTC R x y /\ R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:504:4:RSTC_TRANS_L:0", {miz|!(R:A->A->bool) x y z. (RSTC R x y /\ R y z ==> RSTC R x z) by (REWRITE_TAC [RSTC; RC_TC] THEN MESON_TAC [TC_TRANS_L; RC_INC; SC_INC]);
|miz}));;

let RSTC_TRANS_R = Miz3_inline.prove
 (`!(R:A->A->bool) x y z. R x y /\ RSTC R y z ==> RSTC R x z`,
  ("@binding:Library/rstc.ml:508:4:RSTC_TRANS_R:0", {miz|!(R:A->A->bool) x y z. (R x y /\ RSTC R y z ==> RSTC R x z) by (REWRITE_TAC [RSTC; RC_TC] THEN MESON_TAC [TC_TRANS_R; RC_INC; SC_INC]);
|miz}));;

let RSTC_CASES = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                       ?y. RSTC R x y /\ RSTC R y z`,
  ("@binding:Library/rstc.ml:512:4:RSTC_CASES:0", {miz|!(R:A->A->bool) x z. (RSTC R x z <=>
x = z \/ R x z \/ RSTC R z x \/ (exists y. RSTC R x y /\ RSTC R y z))
proof
  (!(R :A->A->bool).
   forall x z.
       TC (SC (RC R)) x z <=>
       x = z \/
       R x z \/
       TC (SC (RC R)) z x \/
       (exists y. TC (SC (RC R)) x y /\ TC (SC (RC R)) y z)) [sufficient] by (REWRITE_TAC [GSYM STC] THEN MESON_TAC [STC_CASES; RC_CASES]);
qed by REWRITE_TAC [RSTC; RC_TC; RC_SC], sufficient;
|miz}));;

let RSTC_CASES_L = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                     ?y. RSTC R x y /\ R y z`,
  ("@binding:Library/rstc.ml:518:4:RSTC_CASES_L:0", {miz|!(R:A->A->bool) x z. (RSTC R x z <=>
x = z \/ R x z \/ RSTC R z x \/ (exists y. RSTC R x y /\ R y z))
proof
  (!(R :A->A->bool).
   forall x z.
       TC (SC (RC R)) x z <=>
       x = z \/
       R x z \/
       TC (SC (RC R)) z x \/
       (exists y. TC (SC (RC R)) x y /\ R y z)) [sufficient] by (REWRITE_TAC [GSYM STC] THEN MESON_TAC [STC_CASES_L; RC_CASES]);
qed by REWRITE_TAC [RSTC; RC_TC; RC_SC], sufficient;
|miz}));;

let RSTC_CASES_R = Miz3_inline.prove
 (`!(R:A->A->bool) x z. RSTC R x z <=> (x = z) \/ R x z \/ RSTC R z x \/
                                       ?y. R x y /\ RSTC R y z`,
  ("@binding:Library/rstc.ml:524:4:RSTC_CASES_R:0", {miz|!(R:A->A->bool) x z. (RSTC R x z <=>
x = z \/ R x z \/ RSTC R z x \/ (exists y. R x y /\ RSTC R y z))
proof
  (!(R :A->A->bool).
   forall x z.
       TC (SC (RC R)) x z <=>
       x = z \/
       R x z \/
       TC (SC (RC R)) z x \/
       (exists y. R x y /\ TC (SC (RC R)) y z)) [sufficient] by (REWRITE_TAC [GSYM STC] THEN MESON_TAC [STC_CASES_R; RC_CASES]);
qed by REWRITE_TAC [RSTC; RC_TC; RC_SC], sufficient;
|miz}));;

let RSTC_INDUCT = Miz3_inline.prove
 (`!(R:A->A->bool) P.
        (!x y. R x y ==> P x y) /\
        (!x. P x x) /\
        (!x y. P x y ==> P y x) /\
        (!x y z. P x y /\ P y z ==> P x z)
        ==> !x y. RSTC R x y ==> P x y`,
  ("@binding:Library/rstc.ml:530:4:RSTC_INDUCT:0", {miz|!(R:A->A->bool) P. ((forall x y. R x y ==> P x y) /\
(forall x. P x x) /\
(forall x y. P x y ==> P y x) /\
(forall x y z. P x y /\ P y z ==> P x z)
==> (forall x y. RSTC R x y ==> P x y))
proof
  let R P be A->A->bool;
  assume (forall x y. R x y ==> P x y) /\
  (forall x. P x x) /\
  (forall x y. P x y ==> P y x) /\
  (forall x y z. P x y /\ P y z ==> P x z) [hyp];
  (forall x y. RC R x y ==> P x y) /\
  (forall x y. P x y ==> P y x) /\
  (forall x y z. P x y /\ P y z ==> P x z) [sufficient3] by (REWRITE_TAC [RC_EXPLICIT] THEN ASM_MESON_TAC []), hyp;
  forall x y. STC (RC R) x y ==> P x y [sufficient2] by MATCH_MP_TAC STC_INDUCT, sufficient3;
  forall x y. TC (SC (RC R)) x y ==> P x y [sufficient] by REWRITE_TAC [GSYM STC], sufficient2;
qed by REWRITE_TAC [RSTC; RC_TC; RC_SC], sufficient;
|miz}));;

let RSTC_MONO = Miz3_inline.prove
 (`!(R:A->A->bool) S.
        (!x y. R x y ==> S x y) ==>
        (!x y. RSTC R x y ==> RSTC S x y)`,
  ("@binding:Library/rstc.ml:541:4:RSTC_MONO:0", {miz|!(R:A->A->bool) S. ((forall x y. R x y ==> S x y)
==> (forall x y. RSTC R x y ==> RSTC S x y)) by (REWRITE_TAC [RSTC] THEN MESON_TAC [RC_MONO; SC_MONO; TC_MONO]);
|miz}));;

let RSTC_CLOSED = Miz3_inline.prove
 (`!R:A->A->bool. (RSTC R = R) <=> (!x. R x x) /\
                                   (!x y. R x y ==> R y x) /\
                                   (!x y z. R x y /\ R y z ==> R x z)`,
  ("@binding:Library/rstc.ml:547:4:RSTC_CLOSED:0", {miz|!(R:A->A->bool). (RSTC R = R <=>
(forall x. R x x) /\
(forall x y. R x y ==> R y x) /\
(forall x y z. R x y /\ R y z ==> R x z))
proof
  (!(R :A->A->bool). RC (STC R) = R <=> (forall x. R x x) /\ STC R = R) [sufficient2] by (REWRITE_TAC [RC_EXPLICIT; FUN_EQ_THM] THEN MESON_TAC [STC_INC]);
  (!(R :A->A->bool).
   RC (TC (SC R)) = R <=>
   (forall x. R x x) /\
   (forall x y. R x y ==> R y x) /\
   (forall x y z. R x y /\ R y z ==> R x z)) [sufficient] by REWRITE_TAC [GSYM STC; GSYM STC_CLOSED], sufficient2;
qed by REWRITE_TAC [RSTC], sufficient;
|miz}));;

let RSTC_IDEMP = Miz3_inline.prove
 (`!R:A->A->bool. RSTC(RSTC R) = RSTC R`,
  ("@binding:Library/rstc.ml:554:4:RSTC_IDEMP:0", {miz|!(R:A->A->bool). (RSTC (RSTC R) = RSTC R) by REWRITE_TAC [RSTC_CLOSED; RSTC_REFL; RSTC_SYM; RSTC_TRANS];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finally, we prove the inclusion properties for composite closures         *)
(* ------------------------------------------------------------------------- *)

let RSC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:562:4:RSC_INC_RC:0", {miz|!(R:A->A->bool) x y. (RC R x y ==> RSC R x y) by REWRITE_TAC [RSC; RC_SC; SC_INC];
|miz}));;

let RSC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> RSC R x y`,
  ("@binding:Library/rstc.ml:566:4:RSC_INC_SC:0", {miz|!(R:A->A->bool) x y. (SC R x y ==> RSC R x y) by REWRITE_TAC [RSC; RC_INC];
|miz}));;

let RTC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:570:4:RTC_INC_RC:0", {miz|!(R:A->A->bool) x y. (RC R x y ==> RTC R x y) by REWRITE_TAC [RTC; RC_TC; TC_INC];
|miz}));;

let RTC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> RTC R x y`,
  ("@binding:Library/rstc.ml:574:4:RTC_INC_TC:0", {miz|!(R:A->A->bool) x y. (TC R x y ==> RTC R x y) by REWRITE_TAC [RTC; RC_INC];
|miz}));;

let STC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:578:4:STC_INC_SC:0", {miz|!(R:A->A->bool) x y. (SC R x y ==> STC R x y) by REWRITE_TAC [STC; TC_INC];
|miz}));;

let STC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> STC R x y`,
  ("@binding:Library/rstc.ml:582:4:STC_INC_TC:0", {miz|!(R:A->A->bool) x y. (TC R x y ==> STC R x y) by (REWRITE_TAC [STC] THEN MESON_TAC [TC_MONO; SC_INC]);
|miz}));;

let RSTC_INC_RC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:586:4:RSTC_INC_RC:0", {miz|!(R:A->A->bool) x y. (RC R x y ==> RSTC R x y) by REWRITE_TAC [RSTC; RC_TC; RC_SC; GSYM STC; STC_INC];
|miz}));;

let RSTC_INC_SC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. SC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:590:4:RSTC_INC_SC:0", {miz|!(R:A->A->bool) x y. (SC R x y ==> RSTC R x y) by REWRITE_TAC [RSTC; GSYM RTC; RTC_INC];
|miz}));;

let RSTC_INC_TC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. TC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:594:4:RSTC_INC_TC:0", {miz|!(R:A->A->bool) x y. (TC R x y ==> RSTC R x y) by (REWRITE_TAC [RSTC; RC_TC; GSYM RSC] THEN MESON_TAC [TC_MONO; RSC_INC]);
|miz}));;

let RSTC_INC_RSC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RSC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:598:4:RSTC_INC_RSC:0", {miz|!(R:A->A->bool) x y. (RSC R x y ==> RSTC R x y) by REWRITE_TAC [RSC; RSTC; RC_TC; TC_INC];
|miz}));;

let RSTC_INC_RTC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. RTC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:602:4:RSTC_INC_RTC:0", {miz|!(R:A->A->bool) x y. (RTC R x y ==> RSTC R x y) by (REWRITE_TAC [GSYM RTC; RSTC] THEN MESON_TAC [RTC_MONO; SC_INC]);
|miz}));;

let RSTC_INC_STC = Miz3_inline.prove
 (`!R:A->A->bool. !x y. STC R x y ==> RSTC R x y`,
  ("@binding:Library/rstc.ml:606:4:RSTC_INC_STC:0", {miz|!(R:A->A->bool) x y. (STC R x y ==> RSTC R x y) by REWRITE_TAC [GSYM STC; RSTC; RC_INC];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Handy things about reverse relations.                                     *)
(* ------------------------------------------------------------------------- *)

let INV = new_definition
  `INV R (x:A) (y:B) <=> R y x`;;

let RC_INV = Miz3_inline.prove
 (`RC(INV R) = INV(RC R)`,
  ("@binding:Library/rstc.ml:617:4:RC_INV:0", {miz|parameter R be ?146605->?146605->bool;
RC (INV R) = INV (RC R) by REWRITE_TAC [FUN_EQ_THM; RC_EXPLICIT; INV; EQ_SYM_EQ];
|miz}));;

let SC_INV = Miz3_inline.prove
 (`SC(INV R) = INV(SC R)`,
  ("@binding:Library/rstc.ml:621:4:SC_INV:0", {miz|parameter R be ?146619->?146619->bool;
SC (INV R) = INV (SC R) by REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT; INV; DISJ_SYM];
|miz}));;

let SC_INV_STRONG = Miz3_inline.prove
 (`SC(INV R) = SC R`,
  ("@binding:Library/rstc.ml:625:4:SC_INV_STRONG:0", {miz|parameter R be ?146630->?146630->bool;
SC (INV R) = SC R by REWRITE_TAC [FUN_EQ_THM; SC_EXPLICIT; INV; DISJ_SYM];
|miz}));;

let TC_INV = Miz3_inline.prove
 (`TC(INV R) = INV(TC R)`,
  ("@binding:Library/rstc.ml:629:4:TC_INV:0", {miz|parameter R be ?146644->?146644->bool;
TC (INV R) = INV (TC R)
proof
  forall x x'. TC (INV R) x x' <=> TC R x' x [sufficient]
  proof
    let x x' be ?146644;
    TC (INV R) x x' ==> TC R x' x [forward]
    proof
      (forall x y. INV R x y ==> TC R y x) /\
      (forall x y z. TC R y x /\ TC R z y ==> TC R z x) [sufficient2] by MESON_TAC [INV; TC_RULES];
    qed by RULE_INDUCT_TAC TC_INDUCT, sufficient2;
    TC R x' x ==> TC (INV R) x x' [backward]
    proof
      (forall x y. R x y ==> TC (INV R) y x) /\
      (forall x y z. TC (INV R) y x /\ TC (INV R) z y ==> TC (INV R) z x) [sufficient3] by MESON_TAC [INV; TC_RULES];
    qed by RULE_INDUCT_TAC TC_INDUCT, sufficient3;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [FUN_EQ_THM; INV], sufficient;
|miz}));;

let RSC_INV = Miz3_inline.prove
 (`RSC(INV R) = INV(RSC R)`,
  ("@binding:Library/rstc.ml:634:4:RSC_INV:0", {miz|parameter R be ?146658->?146658->bool;
RSC (INV R) = INV (RSC R) by REWRITE_TAC [RSC; RC_INV; SC_INV];
|miz}));;

let RTC_INV = Miz3_inline.prove
 (`RTC(INV R) = INV(RTC R)`,
  ("@binding:Library/rstc.ml:638:4:RTC_INV:0", {miz|parameter R be ?146672->?146672->bool;
RTC (INV R) = INV (RTC R) by REWRITE_TAC [RTC; RC_INV; TC_INV];
|miz}));;

let STC_INV = Miz3_inline.prove
 (`STC(INV R) = INV(STC R)`,
  ("@binding:Library/rstc.ml:642:4:STC_INV:0", {miz|parameter R be ?146686->?146686->bool;
STC (INV R) = INV (STC R) by REWRITE_TAC [STC; SC_INV; TC_INV];
|miz}));;

let RSTC_INV = Miz3_inline.prove
 (`RSTC(INV R) = INV(RSTC R)`,
  ("@binding:Library/rstc.ml:646:4:RSTC_INV:0", {miz|parameter R be ?146700->?146700->bool;
RSTC (INV R) = INV (RSTC R) by REWRITE_TAC [RSTC; RC_INV; SC_INV; TC_INV];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An iterative version of (R)TC.                                            *)
(* ------------------------------------------------------------------------- *)

let RELPOW = new_recursive_definition num_RECURSION
  `(RELPOW 0 (R:A->A->bool) x y <=> (x = y)) /\
   (RELPOW (SUC n) R x y <=> ?z. RELPOW n R x z /\ R z y)`;;

let RELPOW_R = Miz3_inline.prove
 (`(RELPOW 0 (R:A->A->bool) x y <=> (x = y)) /\
   (RELPOW (SUC n) R x y <=> ?z. R x z /\ RELPOW n R z y)`,
  ("@binding:Library/rstc.ml:658:4:RELPOW_R:0", {miz|parameter x y be A;
parameter n be num;
parameter R be A->A->bool;
(RELPOW 0 R x y <=> x = y) /\
(RELPOW (SUC n) R x y <=> (exists z. R x z /\ RELPOW n R z y))
proof
  thus RELPOW 0 R x y <=> x = y by REWRITE_TAC [RELPOW];
  thus RELPOW (SUC n) R x y <=> (exists z. R x z /\ RELPOW n R z y)
  proof
    forall y x.
        RELPOW (SUC 0) R x y <=> (exists z. R x z /\ RELPOW 0 R z y) [base] by ASM_MESON_TAC [RELPOW];
    now [step]
      let n be num;
      assume forall y x.
          RELPOW (SUC n) R x y <=> (exists z. R x z /\ RELPOW n R z y) [hyp];
      thus forall y x.
          RELPOW (SUC (SUC n)) R x y <=>
          (exists z. R x z /\ RELPOW (SUC n) R z y) by ASM_MESON_TAC [RELPOW], hyp;
    end;
    forall n y x.
        RELPOW (SUC n) R x y <=> (exists z. R x z /\ RELPOW n R z y) [sufficient] by INDUCT_TAC, base, step;
  qed by MAP_EVERY (fun t -> SPEC_TAC (t, t))
    [`x:A`; `y:A`; `n:num`], sufficient;
end;
|miz}));;

let RELPOW_M = Miz3_inline.prove
 (`!m n x:A y. RELPOW (m + n) R x y <=> ?z. RELPOW m R x z /\ RELPOW n R z y`,
  ("@binding:Library/rstc.ml:665:4:RELPOW_M:0", {miz|parameter R be A->A->bool;
forall m n x y.
    RELPOW (m + n) R x y <=>
    (exists z. RELPOW m R x z /\ RELPOW n R z y)
proof
  forall n x y.
      RELPOW (0 + n) R x y <=>
      (exists z. RELPOW 0 R x z /\ RELPOW n R z y) [base] by ASM_REWRITE_TAC [ADD_CLAUSES; RELPOW_R; UNWIND_THM1];
  now [step]
    let m be num;
    assume forall n x y.
        RELPOW (m + n) R x y <=>
        (exists z. RELPOW m R x z /\ RELPOW n R z y) [hyp];
    thus forall n x y.
        RELPOW (SUC m + n) R x y <=>
        (exists z. RELPOW (SUC m) R x z /\ RELPOW n R z y) by (ASM_REWRITE_TAC [ADD_CLAUSES; RELPOW_R; UNWIND_THM1] THEN MESON_TAC []), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let RTC_RELPOW = Miz3_inline.prove
 (`!R (x:A) y. RTC R x y <=> ?n. RELPOW n R x y`,
  ("@binding:Library/rstc.ml:670:4:RTC_RELPOW:0", {miz|!(R:A->A->bool) x y. (RTC R x y <=> (exists n. RELPOW n R x y))
proof
  let R be A->A->bool;
  let x y be A;
  RTC R x y ==> (exists n. RELPOW n R x y) [forward]
  proof
    (forall x. exists n. RELPOW n R x x) /\
    (forall x y z.
         (exists n. RELPOW n R x y) /\ R y z ==> (exists n. RELPOW n R x z)) [sufficient] by MESON_TAC [RELPOW];
  qed by RULE_INDUCT_TAC RTC_INDUCT_L, sufficient;
  (exists n. RELPOW n R x y) ==> RTC R x y [backward]
  proof
    forall y. RELPOW 0 R x y ==> RTC R x y [base] by (REWRITE_TAC [RELPOW] THEN ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L]);
    now [step]
      let n be num;
      assume forall y. RELPOW n R x y ==> RTC R x y [hyp];
      thus forall y. RELPOW (SUC n) R x y ==> RTC R x y by (REWRITE_TAC [RELPOW] THEN ASM_MESON_TAC [RTC_REFL; RTC_TRANS_L]), hyp;
    end;
    forall n y. RELPOW n R x y ==> RTC R x y [sufficient4] by INDUCT_TAC, base, step;
    forall y n. RELPOW n R x y ==> RTC R x y [sufficient3] by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient4;
    forall n. RELPOW n R x y ==> RTC R x y [sufficient2] by SPEC_TAC (`y:A`, `y:A`), sufficient3;
  qed by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient2;
qed by EQ_TAC, forward, backward;
|miz}));;

let TC_RELPOW = Miz3_inline.prove
 (`!R (x:A) y. TC R x y <=> ?n. RELPOW (SUC n) R x y`,
  ("@binding:Library/rstc.ml:678:4:TC_RELPOW:0", {miz|!(R:A->A->bool) x y. (TC R x y <=> (exists n. RELPOW (SUC n) R x y))
proof
  (!(R :A->A->bool).
   forall x y.
       R x y \/ (exists y'. TC R x y' /\ R y' y) <=>
       (exists z. RTC R x z /\ R z y)) [sufficient4] by (REWRITE_TAC [RTC; RC_EXPLICIT] THEN MESON_TAC []);
  (!(R :A->A->bool).
   forall x y. TC R x y <=> (exists z. RTC R x z /\ R z y)) [sufficient3] by ONCE_REWRITE_TAC [TC_CASES_L], sufficient4;
  (!(R :A->A->bool).
   forall x y. TC R x y <=> (exists z n. RELPOW n R x z /\ R z y)) [sufficient2] by REWRITE_TAC [LEFT_EXISTS_AND_THM; GSYM RTC_RELPOW], sufficient3;
  (!(R :A->A->bool).
   forall x y. TC R x y <=> (exists n z. RELPOW n R x z /\ R z y)) [sufficient] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient2;
qed by REWRITE_TAC [RELPOW], sufficient;
|miz}));;

let RELPOW_SEQUENCE = Miz3_inline.prove
 (`!R n x y. RELPOW n R x y <=> ?f. (f(0) = x:A) /\ (f(n) = y) /\
                                    !i. i < n ==> R (f i) (f(SUC i))`,
  ("@binding:Library/rstc.ml:685:4:RELPOW_SEQUENCE:0", {miz|!(R:A->A->bool) n x y. (RELPOW n R x y <=>
(exists f.
     f 0 = x /\ f n = y /\ (forall i. i < n ==> R (f i) (f (SUC i))))) by thenl_ (then_ (then_ GEN_TAC INDUCT_TAC) (ASM_REWRITE_TAC [LT; RELPOW]))
  [thenl_ (then_ (REPEAT GEN_TAC) EQ_TAC)
     [then_
        (then_ (DISCH_THEN SUBST1_TAC)
           (EXISTS_TAC `\n:num. y:A`)) (REWRITE_TAC []);
     MESON_TAC []];
  thenl_ (then_ (then_ (REPEAT GEN_TAC) EQ_TAC) (REPEAT STRIP_TAC))
    [thenl_ (DISJ_CASES_TAC (ARITH_RULE `(n = 0) \/ 0 < n`))
       [then_
          (then_
             (then_
                (then_
                   (EXISTS_TAC `\i. if i = 0 then x else y:A`)
                   (ASM_REWRITE_TAC [ARITH; LT])) (REPEAT STRIP_TAC))
             (ASM_REWRITE_TAC [NOT_SUC])) (ASM_MESON_TAC []);
       then_
         (then_
            (then_
               (then_
                  (then_
                     (then_
                        (then_
                           (EXISTS_TAC
                              `\i. if i <= n then f(i) else (y:A)`)
                           (ASM_REWRITE_TAC
                              [LE_0; ARITH_RULE `~(SUC n <= n)`]))
                        (REPEAT STRIP_TAC))
                     (ASM_REWRITE_TAC
                        [LE_REFL; ARITH_RULE `~(SUC n <= n)`]))
                  (ASM_REWRITE_TAC [LE_SUC_LT])) (ASM_REWRITE_TAC [LE_LT]))
            (FIRST_ASSUM MATCH_MP_TAC)) (ASM_REWRITE_TAC [])];
    thenl_ (then_ (EXISTS_TAC `(f:num->A) n`) CONJ_TAC)
      [then_
         (then_
            (then_
               (then_ (EXISTS_TAC `f:num->A`)
                  (ASM_REWRITE_TAC [])) (REPEAT STRIP_TAC))
            (FIRST_ASSUM MATCH_MP_TAC)) (ASM_REWRITE_TAC []);
      ASM_MESON_TAC []]]];
|miz}));;

(* ========================================================================= *)
(* Extensional, classical reasoning with AC starts now!                      *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "ind_defs.ml";;

(* ------------------------------------------------------------------------- *)
(* Eta-axiom, corresponding conversion, and extensionality.                  *)
(* ------------------------------------------------------------------------- *)

let ETA_AX = new_axiom
  `!t:A->B. (\x. t x) = t`;;

let ETA_CONV =
  let t = `t:A->B` in
  let pth = Miz3_inline.prove(`(\x. (t:A->B) x) = t`,("@binding:class.ml:21:12:__miz3_local_1007:0", {miz|parameter t be A->B;
(\x. t x) = t by MATCH_ACCEPT_TAC ETA_AX;
|miz})) in
  fun tm ->
    try let bv,bod = dest_abs tm in
        let l,r = dest_comb bod in
        if r = bv && not (vfree_in bv l) then
          TRANS (REFL tm) (PINST [type_of bv,aty; type_of bod,bty] [l,t] pth)
        else fail()
    with Failure _ -> failwith "ETA_CONV";;

let EQ_EXT = Miz3_inline.prove
 (`!(f:A->B) g. (!x. f x = g x) ==> f = g`,
  ("@binding:class.ml:30:4:EQ_EXT:0", {miz|!(f:A->B) g. ((forall x. f x = g x) ==> f = g)
proof
  let f g be A->B;
qed by (DISCH_THEN
  ((o) ((o) MP_TAC (ABS `x:A`)) (SPEC `x:A`)) THEN REWRITE_TAC [ETA_AX]);
|miz}));;

let FUN_EQ_THM = Miz3_inline.prove
 (`!(f:A->B) g. f = g <=> (!x. f x = g x)`,
  ("@binding:class.ml:35:4:FUN_EQ_THM:0", {miz|!(f:A->B) g. (f = g <=> (forall x. f x = g x))
proof
  let f g be A->B;
  f = g ==> (forall x. f x = g x) [forward]
  proof
    forall x. g x = g x [sufficient]
    proof
      let x be A;
    qed by REFL_TAC;
  qed by DISCH_THEN SUBST1_TAC, sufficient;
  (forall x. f x = g x) ==> f = g [backward] by MATCH_ACCEPT_TAC EQ_EXT;
qed by EQ_TAC, forward, backward;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Indefinite descriptor (giving AC).                                        *)
(* ------------------------------------------------------------------------- *)

new_constant("@",`:(A->bool)->A`);;

parse_as_binder "@";;

let is_select = is_binder "@";;
let dest_select = dest_binder "@";;
let mk_select = mk_binder "@";;

let SELECT_AX = new_axiom
 `!P (x:A). P x ==> P((@) P)`;;

(* ------------------------------------------------------------------------- *)
(* Useful for compatibility. (The old EXISTS_DEF.)                           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_THM = Miz3_inline.prove
 (`(?) = \P:A->bool. P ((@) P)`,
  ("@binding:class.ml:60:4:EXISTS_THM:0", {miz|(exists) = (\(P :A->bool). (P :A->bool) ((@) (P :A->bool)))
proof
  forall (x :A->bool).
      (exists) (x :A->bool) <=> (\P. P ((@) P)) (x :A->bool) [sufficient]
  proof
    forall (x :A->bool).
        (exists) (x :A->bool) <=> (x :A->bool) ((@) (x :A->bool)) [sufficient2]
    proof
      now [sufficient3]
        let P be A->bool;
        thus (exists) P <=> P ((@) P)
        proof
          (exists x. P x) <=> P ((@) P) [sufficient4]
          proof
            (exists x. P x) ==> P ((@) P) [forward]
            proof
              now [sufficient5]
                let x be A;
                thus P x ==> P ((@) P) by MATCH_ACCEPT_TAC SELECT_AX;
              end;
            qed by DISCH_THEN (CHOOSE_THEN MP_TAC), sufficient5;
            now [backward]
              assume P ((@) P) [hyp];
              thus exists x. P x
              proof
                take (@) P;
              qed by POP_ASSUM ACCEPT_TAC, hyp;
            end;
          qed by EQ_TAC, forward, backward;
        qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX], sufficient4;
      end;
    qed by X_GEN_TAC `P:A->bool`, sufficient3;
  qed by BETA_TAC, sufficient2;
qed by MATCH_MP_TAC EQ_EXT, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rules and so on for the select operator.                                  *)
(* ------------------------------------------------------------------------- *)

let SELECT_RULE =
  let P = `P:A->bool` in
  let pth = Miz3_inline.prove
   (`(?) (P:A->bool) ==> P((@) P)`,
    ("@binding:class.ml:74:12:__miz3_local_3024:0", {miz|parameter P be A->bool;
(exists) P ==> P ((@) P) by SIMP_TAC [SELECT_AX; ETA_AX];
|miz})) in
  fun th ->
    try let abs = rand(concl th) in
        let ty = type_of(bndvar abs) in
        CONV_RULE BETA_CONV (MP (PINST [ty,aty] [abs,P] pth) th)
    with Failure _ -> failwith "SELECT_RULE";;

let SELECT_CONV =
  let P = `P:A->bool` in
  let pth = Miz3_inline.prove
   (`(P:A->bool)((@) P) = (?) P`,
    ("@binding:class.ml:85:12:__miz3_local_3358:0", {miz|parameter P be A->bool;
P ((@) P) <=> (exists) P by REWRITE_TAC [EXISTS_THM];
|miz})) in
   fun tm ->
     try let is_epsok t = is_select t &&
                          let bv,bod = dest_select t in
                          aconv tm (vsubst [t,bv] bod) in
         let pickeps = find_term is_epsok tm in
         let abs = rand pickeps in
         let ty = type_of (bndvar abs) in
         CONV_RULE (LAND_CONV BETA_CONV) (PINST [ty,aty] [abs,P] pth)
     with Failure _ -> failwith "SELECT_CONV";;

(* ------------------------------------------------------------------------- *)
(* Some basic theorems.                                                      *)
(* ------------------------------------------------------------------------- *)

let SELECT_REFL = Miz3_inline.prove
 (`!x:A. (@y. y = x) = x`,
  ("@binding:class.ml:102:4:SELECT_REFL:0", {miz|!(x:A). ((@y. y = x) = x)
proof
  let x be A;
  exists y. y = x [sufficient]
  proof
    take x;
  qed by REFL_TAC;
qed by CONV_TAC SELECT_CONV, sufficient;
|miz}));;

let SELECT_UNIQUE = Miz3_inline.prove
 (`!P x. (!y:A. P y = (y = x)) ==> ((@) P = x)`,
  ("@binding:class.ml:107:4:SELECT_UNIQUE:0", {miz|!(P:A->bool) x. ((forall y. P y <=> y = x) ==> (@) P = x)
proof
  let P be A->bool;
  let x be A;
  assume forall y. P y <=> y = x [hyp];
qed by (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX] THEN ASM_REWRITE_TAC [SELECT_REFL]), hyp;
|miz}));;

extend_basic_rewrites [SELECT_REFL];;

(* ------------------------------------------------------------------------- *)
(* Now we can derive type definitions from existence; check benignity.       *)
(* ------------------------------------------------------------------------- *)

let the_type_definitions = ref ([]:((string*string*string)*(thm*thm))list);;

let new_type_definition tyname (absname,repname) th =
  try let th',tth' = assoc (tyname,absname,repname) (!the_type_definitions) in
      if concl th' <> concl th then failwith "" else
      (warn true "Benign redefinition of type"; tth')
  with Failure _ ->
    let th0 =
     CONV_RULE (RATOR_CONV (REWR_CONV EXISTS_THM) THENC BETA_CONV) th in
    let th1,th2 = new_basic_type_definition tyname (absname,repname) th0 in
    let tth = CONJ (GEN_ALL th1)
                   (GEN_ALL (CONV_RULE(LAND_CONV (TRY_CONV BETA_CONV)) th2)) in
    the_type_definitions := ((tyname,absname,repname),(th,tth))::
                            (!the_type_definitions);
    tth;;

(* ------------------------------------------------------------------------- *)
(* Derive excluded middle. The proof is an optimization due to Mark Adams of *)
(* the original Diaconescu proof as presented in Beeson's book.              *)
(* ------------------------------------------------------------------------- *)

let EXCLUDED_MIDDLE = Miz3_inline.prove
 (`!t. t \/ ~t`,
  ("@binding:class.ml:140:4:EXCLUDED_MIDDLE:0", {miz|forall t. t \/ ~t
proof
  let t be bool;
  (((@x. (x <=> false) \/ t) <=> false) \/ t) /\
  (((@x. (x <=> true) \/ t) <=> true) \/ t) [first]
  proof
    thus ((@x. (x <=> false) \/ t) <=> false) \/ t
    proof
      exists x. (x <=> false) \/ t [sufficient3]
      proof
        take false;
        false <=> false [sufficient4] by REFL_TAC;
      qed by DISJ1_TAC, sufficient4;
    qed by CONV_TAC SELECT_CONV, sufficient3;
    thus ((@x. (x <=> true) \/ t) <=> true) \/ t
    proof
      exists x. (x <=> true) \/ t [sufficient]
      proof
        take true;
        true <=> true [sufficient2] by REFL_TAC;
      qed by DISJ1_TAC, sufficient2;
    qed by CONV_TAC SELECT_CONV, sufficient;
  end;
  (((@x. (x <=> false) \/ t) <=> false) \/ t) /\
  (((@x. (x <=> true) \/ t) <=> true) \/ t)
  ==> t \/ ~t [second]
  proof
    now [branch]
      assume false <=> (@x. (x <=> false) \/ t) [hyp];
      assume true <=> (@x. (x <=> true) \/ t) [hyp2];
      thus t \/ ~t
      proof
        ~t [sufficient5]
        proof
          now [sufficient6]
            assume t [hyp3];
            thus false
            proof
              ~(true <=> false) ==> false [sufficient7] by (PURE_ONCE_ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [ITAUT `p \/ T <=> T`]), hyp, hyp2, hyp3;
            qed by MP_TAC (ITAUT `~(T <=> F)`), hyp, hyp2, hyp3, sufficient7;
          end;
        qed by DISCH_TAC, hyp, hyp2, sufficient6;
      qed by DISJ2_TAC, hyp, hyp2, sufficient5;
    end;
    now [branch2]
      assume false <=> (@x. (x <=> false) \/ t) [hyp4];
      assume t [hyp5];
      thus t \/ ~t by TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC)), hyp4, hyp5;
    end;
    now [branch3]
      assume t [hyp6];
      assume true <=> (@x. (x <=> true) \/ t) [hyp7];
      thus t \/ ~t by TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC)), hyp6, hyp7;
    end;
    now [branch4]
      assume t [hyp8];
      thus t \/ ~t by TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC)), hyp8;
    end;
  qed by DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM), branch, branch2, branch3, branch4;
qed by SUBGOAL_THEN
  `(((@x. (x <=> F) \/ t) <=> F) \/ t) /\ (((@x. (x <=> T) \/ t) <=> T) \/ t)`
  MP_TAC, first, second;
|miz}));;

let BOOL_CASES_AX = Miz3_inline.prove
 (`!t. (t <=> T) \/ (t <=> F)`,
  ("@binding:class.ml:154:4:BOOL_CASES_AX:0", {miz|forall t. (t <=> true) \/ (t <=> false)
proof
  let t be bool;
  cases;
  suppose t [case_hyp];
  qed by ASM_REWRITE_TAC [], case_hyp;
  suppose ~t [case_hyp2];
  qed by ASM_REWRITE_TAC [], case_hyp2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Classically based tactics. (See also COND_CASES_TAC later on.)            *)
(* ------------------------------------------------------------------------- *)

let BOOL_CASES_TAC p = STRUCT_CASES_TAC (SPEC p BOOL_CASES_AX);;

let ASM_CASES_TAC t = DISJ_CASES_TAC(SPEC t EXCLUDED_MIDDLE);;

(* ------------------------------------------------------------------------- *)
(* Set up a reasonable tautology checker for classical logic.                *)
(* ------------------------------------------------------------------------- *)

let TAUT =
  let PROP_REWRITE_TAC = REWRITE_TAC[] in
  let RTAUT_TAC (asl,w) =
    let ok t = type_of t = bool_ty && can (find_term is_var) t && free_in t w in
    (PROP_REWRITE_TAC THEN
     W((fun t1 t2 -> t1 THEN t2) (REWRITE_TAC[]) o BOOL_CASES_TAC o
       hd o sort free_in o find_terms ok o snd)) (asl,w) in
  let TAUT_TAC = REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN REPEAT RTAUT_TAC in
  fun tm -> prove(tm,TAUT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A few useful classical tautologies.                                       *)
(* ------------------------------------------------------------------------- *)

let DE_MORGAN_THM = (Miz3_inline.theorem "@binding:class.ml:185:4:DE_MORGAN_THM:0" {miz|!(t1:bool) (t2:bool).
    ~((t1:bool) /\ (t2:bool)) = (~(t1:bool) \/ ~(t2:bool)) /\
    ~((t1:bool) \/ (t2:bool)) = (~(t1:bool) /\ ~(t2:bool)) [1] by ACCEPT_TAC (TAUT
  (parse_term
     "!t1 t2. (~(t1 /\\ t2) <=> ~t1 \\/ ~t2) /\\ (~(t1 \\/ t2) <=> ~t1 /\\ ~t2)"));
|miz});;

let NOT_CLAUSES =
  (Miz3_inline.theorem "@binding:class.ml:188:4:NOT_CLAUSES:0" {miz|(!(t:bool). ~ ~(t:bool) = (t:bool)) /\
~(T:bool) = (F:bool) /\
~(F:bool) = (T:bool) [1] by ACCEPT_TAC (TAUT (parse_term "(!t. ~ ~t <=> t) /\\ (~T <=> F) /\\ (~F <=> T)"));
|miz});;

let NOT_IMP = (Miz3_inline.theorem "@binding:class.ml:191:4:NOT_IMP:0" {miz|!(t1:bool) (t2:bool).
    ~((t1:bool) ==> (t2:bool)) = ((t1:bool) /\ ~(t2:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. ~(t1 ==> t2) <=> t1 /\\ ~t2"));
|miz});;

let CONTRAPOS_THM = (Miz3_inline.theorem "@binding:class.ml:193:4:CONTRAPOS_THM:0" {miz|!(t1:bool) (t2:bool).
    (~(t1:bool) ==> ~(t2:bool)) = ((t2:bool) ==> (t1:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. (~t1 ==> ~t2) <=> (t2 ==> t1)"));
|miz});;

extend_basic_rewrites [CONJUNCT1 NOT_CLAUSES];;

(* ------------------------------------------------------------------------- *)
(* Some classically based rules.                                             *)
(* ------------------------------------------------------------------------- *)

let CCONTR =
  let P = `P:bool` in
  let pth = TAUT `(~P ==> F) ==> P` in
  fun tm th ->
    try let tm' = mk_neg tm in
        MP (INST [tm,P] pth) (DISCH tm' th)
    with Failure _ -> failwith "CCONTR";;

let CONTRAPOS_CONV =
  let a = `a:bool` and b = `b:bool` in
  let pth = TAUT `(a ==> b) <=> (~b ==> ~a)` in
  fun tm ->
    try let P,Q = dest_imp tm in
        INST [P,a; Q,b] pth
    with Failure _ -> failwith "CONTRAPOS_CONV";;

(* ------------------------------------------------------------------------- *)
(* A classicalal "refutation" tactic.                                        *)
(* ------------------------------------------------------------------------- *)

let REFUTE_THEN =
  let f_tm = `F`
  and conv = REWR_CONV(TAUT `p <=> ~p ==> F`) in
  fun ttac (asl,w as gl) ->
    if w = f_tm then ALL_TAC gl
    else if is_neg w then DISCH_THEN ttac gl
    else (CONV_TAC conv THEN DISCH_THEN ttac) gl;;

(* ------------------------------------------------------------------------- *)
(* Infinite de Morgan laws.                                                  *)
(* ------------------------------------------------------------------------- *)

let NOT_EXISTS_THM = Miz3_inline.prove
 (`!P. ~(?x:A. P x) <=> (!x. ~(P x))`,
  ("@binding:class.ml:233:4:NOT_EXISTS_THM:0", {miz|!(P:A->bool). (~(exists x. P x) <=> (forall x. ~P x))
proof
  let P be A->bool;
  now [forward]
    assume ~(exists x. P x) [hyp];
    thus forall x. ~P x
    proof
      let x be A;
      now [sufficient]
        assume P x [hyp2];
        thus false
        proof
          exists x. P x [sufficient3] by (EXISTS_TAC `x:A` THEN POP_ASSUM ACCEPT_TAC), hyp2;
          ~(exists x. P x) ==> false [sufficient2] by REWRITE_TAC [], sufficient3;
        qed by MATCH_MP_TAC, sufficient2, hyp;
      end;
    qed by DISCH_TAC, hyp, sufficient;
  end;
  now [backward]
    assume forall x. ~P x [hyp3];
    thus ~(exists x. P x)
    proof
      now [sufficient4]
        let x be A;
        thus P x ==> false by ASM_REWRITE_TAC [], hyp3;
      end;
    qed by DISCH_THEN (CHOOSE_THEN MP_TAC), hyp3, sufficient4;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_NOT_THM = Miz3_inline.prove
 (`!P. (?x:A. ~(P x)) <=> ~(!x. P x)`,
  ("@binding:class.ml:240:4:EXISTS_NOT_THM:0", {miz|!(P:A->bool). ((exists x. ~P x) <=> ~(forall x. P x)) by (ONCE_REWRITE_TAC [TAUT `(a <=> ~b) <=> (~a <=> b)`] THEN REWRITE_TAC [NOT_EXISTS_THM]);
|miz}));;

let NOT_FORALL_THM = Miz3_inline.prove
 (`!P. ~(!x. P x) <=> (?x:A. ~(P x))`,
  ("@binding:class.ml:245:4:NOT_FORALL_THM:0", {miz|!(P:A->bool). (~(forall x. P x) <=> (exists x. ~P x)) by MATCH_ACCEPT_TAC (GSYM EXISTS_NOT_THM);
|miz}));;

let FORALL_NOT_THM = Miz3_inline.prove
 (`!P. (!x. ~(P x)) <=> ~(?x:A. P x)`,
  ("@binding:class.ml:249:4:FORALL_NOT_THM:0", {miz|!(P:A->bool). ((forall x. ~P x) <=> ~(exists x. P x)) by MATCH_ACCEPT_TAC (GSYM NOT_EXISTS_THM);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand quantification over Booleans.                                      *)
(* ------------------------------------------------------------------------- *)

let FORALL_BOOL_THM = Miz3_inline.prove
  (`(!b. P b) <=> P T /\ P F`,
   ("@binding:class.ml:257:4:FORALL_BOOL_THM:0", {miz|parameter P be bool->bool;
(forall b. P b) <=> P true /\ P false
proof
  now [forward]
    assume forall b. P b [hyp];
    thus P true /\ P false by ASM_REWRITE_TAC [], hyp;
  end;
  now [backward]
    assume P true /\ P false [hyp2];
    thus forall b. P b
    proof
      let b be bool;
      P true [first] by ASM_REWRITE_TAC [], hyp2;
      P false [second] by ASM_REWRITE_TAC [], hyp2;
    qed by BOOL_CASES_TAC `b:bool`, hyp2, first, second;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_BOOL_THM = Miz3_inline.prove
 (`(?b. P b) <=> P T \/ P F`,
  ("@binding:class.ml:262:4:EXISTS_BOOL_THM:0", {miz|parameter P be bool->bool;
(exists b. P b) <=> P true \/ P false
proof
  ~(exists b. P b) <=> ~(P true \/ P false) [sufficient] by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_BOOL_THM];
qed by MATCH_MP_TAC (TAUT `(~p <=> ~q) ==> (p <=> q)`), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Universal quantifier and disjunction                                      *)
(* ------------------------------------------------------------------------- *)

let LEFT_FORALL_OR_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x \/ Q) <=> (!x. P x) \/ Q`,
  ("@binding:class.ml:271:4:LEFT_FORALL_OR_THM:0", {miz|!(P:A->bool) Q. ((forall x. P x \/ Q) <=> (forall x. P x) \/ Q)
proof
  let P be A->bool;
  let Q be bool;
qed by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [NOT_FORALL_THM; DE_MORGAN_THM; LEFT_EXISTS_AND_THM]);
|miz}));;

let RIGHT_FORALL_OR_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P \/ Q x) <=> P \/ (!x. Q x)`,
  ("@binding:class.ml:276:4:RIGHT_FORALL_OR_THM:0", {miz|!P (Q:A->bool). ((forall x. P \/ Q x) <=> P \/ (forall x. Q x))
proof
  let P be bool;
  let Q be A->bool;
qed by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [NOT_FORALL_THM; DE_MORGAN_THM; RIGHT_EXISTS_AND_THM]);
|miz}));;

let LEFT_OR_FORALL_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x) \/ Q <=> (!x. P x \/ Q)`,
  ("@binding:class.ml:281:4:LEFT_OR_FORALL_THM:0", {miz|!(P:A->bool) Q. ((forall x. P x) \/ Q <=> (forall x. P x \/ Q)) by MATCH_ACCEPT_TAC (GSYM LEFT_FORALL_OR_THM);
|miz}));;

let RIGHT_OR_FORALL_THM = Miz3_inline.prove
 (`!P Q. P \/ (!x:A. Q x) <=> (!x. P \/ Q x)`,
  ("@binding:class.ml:285:4:RIGHT_OR_FORALL_THM:0", {miz|!P (Q:A->bool). (P \/ (forall x. Q x) <=> (forall x. P \/ Q x)) by MATCH_ACCEPT_TAC (GSYM RIGHT_FORALL_OR_THM);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Implication and quantifiers.                                              *)
(* ------------------------------------------------------------------------- *)

let LEFT_IMP_FORALL_THM = Miz3_inline.prove
 (`!P Q. ((!x:A. P x) ==> Q) <=> (?x. P x ==> Q)`,
  ("@binding:class.ml:293:4:LEFT_IMP_FORALL_THM:0", {miz|!(P:A->bool) Q. ((forall x. P x) ==> Q <=> (exists x. P x ==> Q))
proof
  let P be A->bool;
  let Q be bool;
qed by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [NOT_EXISTS_THM; NOT_IMP; LEFT_AND_FORALL_THM]);
|miz}));;

let LEFT_EXISTS_IMP_THM = Miz3_inline.prove
 (`!P Q. (?x. P x ==> Q) <=> ((!x:A. P x) ==> Q)`,
  ("@binding:class.ml:298:4:LEFT_EXISTS_IMP_THM:0", {miz|!(P:A->bool) Q. ((exists x. P x ==> Q) <=> (forall x. P x) ==> Q) by MATCH_ACCEPT_TAC (GSYM LEFT_IMP_FORALL_THM);
|miz}));;

let RIGHT_IMP_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (P ==> ?x:A. Q x) <=> (?x:A. P ==> Q x)`,
  ("@binding:class.ml:302:4:RIGHT_IMP_EXISTS_THM:0", {miz|!P (Q:A->bool). (P ==> (exists x. Q x) <=> (exists x. P ==> Q x))
proof
  let P be bool;
  let Q be A->bool;
qed by (ONCE_REWRITE_TAC [TAUT `(a <=> b) <=> (~a <=> ~b)`] THEN REWRITE_TAC [NOT_EXISTS_THM; NOT_IMP; RIGHT_AND_FORALL_THM]);
|miz}));;

let RIGHT_EXISTS_IMP_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P ==> Q x) <=> (P ==> ?x:A. Q x)`,
  ("@binding:class.ml:307:4:RIGHT_EXISTS_IMP_THM:0", {miz|!P (Q:A->bool). ((exists x. P ==> Q x) <=> P ==> (exists x. Q x)) by MATCH_ACCEPT_TAC (GSYM RIGHT_IMP_EXISTS_THM);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The conditional.                                                          *)
(* ------------------------------------------------------------------------- *)

let COND_DEF = new_definition
  `COND = \t t1 t2. @x:A. ((t <=> T) ==> (x = t1)) /\
                          ((t <=> F) ==> (x = t2))`;;

let COND_CLAUSES = Miz3_inline.prove
 (`!(t1:A) t2. ((if T then t1 else t2) = t1) /\
               ((if F then t1 else t2) = t2)`,
  ("@binding:class.ml:319:4:COND_CLAUSES:0", {miz|!(t1:A) t2. ((if true then t1 else t2) = t1 /\ (if false then t1 else t2) = t2) by REWRITE_TAC [COND_DEF];
|miz}));;

let is_cond tm =
  try fst(dest_const(rator(rator (rator tm)))) = "COND"
  with Failure _ -> false;;

let mk_cond (b,x,y) =
  try let c = mk_const("COND",[type_of x,aty]) in
      mk_comb(mk_comb(mk_comb(c,b),x),y)
  with Failure _ -> failwith "mk_cond";;

let dest_cond tm =
  try let tm1,y = dest_comb tm in
      let tm2,x = dest_comb tm1 in
      let c,b = dest_comb tm2 in
      if fst(dest_const c) = "COND" then (b,(x,y)) else fail()
  with Failure _ -> failwith "dest_cond";;

extend_basic_rewrites [COND_CLAUSES];;

let COND_EXPAND = Miz3_inline.prove
 (`!b t1 t2. (if b then t1 else t2) <=> (~b \/ t1) /\ (b \/ t2)`,
  ("@binding:class.ml:342:4:COND_EXPAND:0", {miz|forall b t1 t2. (if b then t1 else t2) <=> (~b \/ t1) /\ (b \/ t2)
proof
  let b t1 t2 be bool;
  (if true then t1 else t2) <=> (~true \/ t1) /\ (true \/ t2) [first] by REWRITE_TAC [];
  (if false then t1 else t2) <=> (~false \/ t1) /\ (false \/ t2) [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `b:bool`, first, second;
|miz}));;

let COND_ID = Miz3_inline.prove
 (`!b (t:A). (if b then t else t) = t`,
  ("@binding:class.ml:347:4:COND_ID:0", {miz|!b (t:A). ((if b then t else t) = t)
proof
  let b be bool;
  let t be A;
  (if true then t else t) = t [first] by REWRITE_TAC [];
  (if false then t else t) = t [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `b:bool`, first, second;
|miz}));;

let COND_RAND = Miz3_inline.prove
 (`!b (f:A->B) x y. f (if b then x else y) = (if b then f x else f y)`,
  ("@binding:class.ml:351:4:COND_RAND:0", {miz|!b (f:A->B) x y. (f (if b then x else y) = (if b then f x else f y))
proof
  let b be bool;
  let f be A->B;
  let x y be A;
  f (if true then x else y) = (if true then f x else f y) [first] by REWRITE_TAC [];
  f (if false then x else y) = (if false then f x else f y) [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `b:bool`, first, second;
|miz}));;

let COND_RATOR = Miz3_inline.prove
 (`!b (f:A->B) g x. (if b then f else g)(x) = (if b then f x else g x)`,
  ("@binding:class.ml:355:4:COND_RATOR:0", {miz|!b (f:A->B) g x. ((if b then f else g) x = (if b then f x else g x))
proof
  let b be bool;
  let f g be A->B;
  let x be A;
  (if true then f else g) x = (if true then f x else g x) [first] by REWRITE_TAC [];
  (if false then f else g) x = (if false then f x else g x) [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `b:bool`, first, second;
|miz}));;

let COND_ABS = Miz3_inline.prove
 (`!b (f:A->B) g. (\x. if b then f x else g x) = (if b then f else g)`,
  ("@binding:class.ml:359:4:COND_ABS:0", {miz|!b (f:A->B) g. ((\x. if b then f x else g x) = (if b then f else g))
proof
  let b be bool;
  let f g be A->B;
  (\x. if true then f x else g x) = (if true then f else g) [first] by REWRITE_TAC [ETA_AX];
  (\x. if false then f x else g x) = (if false then f else g) [second] by REWRITE_TAC [ETA_AX];
qed by BOOL_CASES_TAC `b:bool`, first, second;
|miz}));;

let COND_SWAP = Miz3_inline.prove
 (`!p x y:A. (if ~p then x else y) = (if p then y else x)`,
  ("@binding:class.ml:363:4:COND_SWAP:0", {miz|!p (x:A) y. ((if ~p then x else y) = (if p then y else x))
proof
  let p be bool;
  let x y be A;
  (if ~true then x else y) = (if true then y else x) [first] by REWRITE_TAC [];
  (if ~false then x else y) = (if false then y else x) [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `p:bool`, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Redefine TAUT to freeze in the rewrites including COND.                   *)
(* ------------------------------------------------------------------------- *)

let TAUT =
  let PROP_REWRITE_TAC = REWRITE_TAC[] in
  let RTAUT_TAC (asl,w) =
    let ok t = type_of t = bool_ty && can (find_term is_var) t && free_in t w in
    (PROP_REWRITE_TAC THEN
     W((fun t1 t2 -> t1 THEN t2) (REWRITE_TAC[]) o BOOL_CASES_TAC o
       hd o sort free_in o find_terms ok o snd)) (asl,w) in
  let TAUT_TAC = REPEAT(GEN_TAC ORELSE CONJ_TAC) THEN REPEAT RTAUT_TAC in
  fun tm ->
    try prove(tm,TAUT_TAC)
    with Failure _ ->
      failwith ("TAUT `" ^ (string_of_term tm) ^ "`: cannot solve");;

(* ------------------------------------------------------------------------- *)
(* Throw monotonicity in.                                                    *)
(* ------------------------------------------------------------------------- *)

let MONO_COND = Miz3_inline.prove
 (`(A ==> B) /\ (C ==> D) ==> (if b then A else C) ==> (if b then B else D)`,
  ("@binding:class.ml:388:4:MONO_COND:0", {miz|parameter A C b B D be bool;
(A ==> B) /\ (C ==> D)
==> (if b then A else C)
==> (if b then B else D)
proof
  assume (A ==> B) /\ (C ==> D) [hyp];
  (if true then A else C) ==> (if true then B else D) [first] by ASM_REWRITE_TAC [], hyp;
  (if false then A else C) ==> (if false then B else D) [second] by ASM_REWRITE_TAC [], hyp;
qed by BOOL_CASES_TAC `b:bool`, hyp, first, second;
|miz}));;

monotonicity_theorems := MONO_COND::(!monotonicity_theorems);;

(* ------------------------------------------------------------------------- *)
(* Tactic for splitting over an arbitrarily chosen conditional.              *)
(* ------------------------------------------------------------------------- *)

let COND_ELIM_THM = Miz3_inline.prove
 (`(P:A->bool) (if c then x else y) <=> (c ==> P x) /\ (~c ==> P y)`,
  ("@binding:class.ml:399:4:COND_ELIM_THM:0", {miz|parameter x y be A;
parameter c be bool;
parameter P be A->bool;
P (if c then x else y) <=> (c ==> P x) /\ (~c ==> P y)
proof
  P (if true then x else y) <=> (true ==> P x) /\ (~true ==> P y) [first] by REWRITE_TAC [];
  P (if false then x else y) <=> (false ==> P x) /\ (~false ==> P y) [second] by REWRITE_TAC [];
qed by BOOL_CASES_TAC `c:bool`, first, second;
|miz}));;

let COND_ELIM_CONV = HIGHER_REWRITE_CONV[COND_ELIM_THM] true;;

let (COND_CASES_TAC :tactic) =
  let DENEG_RULE = GEN_REWRITE_RULE I [TAUT `~ ~ p <=> p`] in
  CONV_TAC COND_ELIM_CONV THEN CONJ_TAC THENL
    [DISCH_THEN(fun th -> ASSUME_TAC th THEN SUBST1_TAC(EQT_INTRO th));
     DISCH_THEN(fun th -> try let th' = DENEG_RULE th in
                              ASSUME_TAC th' THEN SUBST1_TAC(EQT_INTRO th')
                          with Failure _ ->
                              ASSUME_TAC th THEN SUBST1_TAC(EQF_INTRO th))];;

(* ------------------------------------------------------------------------- *)
(* Skolemization.                                                            *)
(* ------------------------------------------------------------------------- *)

let SKOLEM_THM = Miz3_inline.prove
 (`!P. (!x:A. ?y:B. P x y) <=> (?y. !x. P x (y x))`,
  ("@binding:class.ml:418:4:SKOLEM_THM:0", {miz|!(P:A->B->bool). ((forall x. exists y. P x y) <=> (exists y. forall x. P x (y x)))
proof
  now [first]
    let P be A->B->bool;
    assume forall x. exists y. P x y [hyp];
    thus exists y. forall x. P x (y x)
    proof
      take \x. @y. P x y;
      let x be A;
      P x (@y. P x y) [sufficient] by (CONV_TAC SELECT_CONV THEN POP_ASSUM MATCH_ACCEPT_TAC), hyp;
    qed by BETA_TAC, hyp, sufficient;
  end;
  now [second]
    let y be A->B;
    let P be A->B->bool;
    let x be A;
    assume forall x. P x (y x) [hyp2];
    thus exists y. P x y
    proof
      take y x;
    qed by POP_ASSUM MATCH_ACCEPT_TAC, hyp2;
  end;
qed by REPEAT (orelse_ STRIP_TAC EQ_TAC), first, second;
|miz}));;

let SKOLEM_THM_GEN = Miz3_inline.prove
 (`!P R. (!x:A. P x ==> ?y:B. R x y) <=> (?f. !x. P x ==> R x (f x))`,
  ("@binding:class.ml:426:4:SKOLEM_THM_GEN:0", {miz|!P (R:A->B->bool). ((forall x. P x ==> (exists y. R x y)) <=>
(exists f. forall x. P x ==> R x (f x))) by REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* NB: this one is true intutionistically and intensionally.                 *)
(* ------------------------------------------------------------------------- *)

let UNIQUE_SKOLEM_ALT = Miz3_inline.prove
 (`!P:A->B->bool. (!x. ?!y. P x y) <=> ?f. !x y. P x y <=> (f x = y)`,
  ("@binding:class.ml:434:4:UNIQUE_SKOLEM_ALT:0", {miz|!(P:A->B->bool). ((forall x. existsunique y. P x y) <=>
(exists f. forall x y. P x y <=> f x = y))
proof
  let P be A->B->bool;
qed by REWRITE_TAC [EXISTS_UNIQUE_ALT; SKOLEM_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* and this one intuitionistically and extensionally.                        *)
(* ------------------------------------------------------------------------- *)

let UNIQUE_SKOLEM_THM = Miz3_inline.prove
 (`!P. (!x:A. ?!y:B. P x y) <=> (?!f. !x. P x (f x))`,
  ("@binding:class.ml:442:4:UNIQUE_SKOLEM_THM:0", {miz|!(P:A->B->bool).
    (!(x:A). ?!(y:B). (P:A->B->bool) (x:A) (y:B)) =
    (?!(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) [1]
proof
  let P be A->B->bool;
  (!(x:A) (y:B) (x':B).
       (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
       ==> (y:B) = (x':B))
  ==> (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A)))
  ==> (?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
      (!(f:A->B) (x':A->B).
           (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
           (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
           ==> (f:A->B) = (x':A->B)) [2]
  proof
    assume !(x:A) (y:B) (x':B).
               (P:A->B->bool) (x:A) (y:B) /\
               (P:A->B->bool) (x:A) (x':B)
               ==> (y:B) = (x':B) [3];
    assume ?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A)) [4];
    !(f:A->B) (x':A->B).
        (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
        ==> (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)))
        ==> (f:A->B) = (x':A->B) [5]
    proof
      let f x' be A->B;
      assume !(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)) [6];
      assume !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)) [7];
      !(x:A). (f:A->B) (x:A) = (x':A->B) (x:A) [8]
      proof
        let x be A;
        (P:A->B->bool) (x:A) ((f:A->B) (x:A)) /\
        (P:A->B->bool) (x:A) ((x':A->B) (x:A)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,7,6;
        ?(x'':A).
            (P:A->B->bool) (x'':A) ((f:A->B) (x:A)) /\
            (P:A->B->bool) (x'':A) ((x':A->B) (x:A)) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x:A")),4,3,7,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,7,6,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),4,3,7,6,8;
    !(f:A->B) (x':A->B).
        (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
        (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
        ==> (f:A->B) = (x':A->B) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,11;
  (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) /\
  (!(x:A) (y:B) (x':B).
       (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
       ==> (y:B) = (x':B))
  ==> (?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
      (!(f:A->B) (x':A->B).
           (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
           (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
           ==> (f:A->B) = (x':A->B)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),2;
  (!(f:A->B) (x':A->B).
       (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
       (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
       ==> (f:A->B) = (x':A->B))
  ==> (?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)))
  ==> (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) /\
      (!(x:A) (y:B) (x':B).
           (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
           ==> (y:B) = (x':B)) [13]
  proof
    assume !(f:A->B) (x':A->B).
               (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
               (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
               ==> (f:A->B) = (x':A->B) [14];
    assume ?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)) [15];
    !(x:A) (y1:B) (y2:B).
        (P:A->B->bool) (x:A) (y1:B) /\ (P:A->B->bool) (x:A) (y2:B)
        ==> (y1:B) = (y2:B) [16]
    proof
      let x be A;
      let y1 y2 be B;
      (P:A->B->bool) (x:A) (y2:B)
      ==> (P:A->B->bool) (x:A) (y1:B)
      ==> (y1:B) = (y2:B) [17]
      proof
        assume (P:A->B->bool) (x:A) (y2:B) [18];
        assume (P:A->B->bool) (x:A) (y1:B) [19];
        !(f:A->B).
            (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)))
            ==> (y1:B) = (y2:B) [20]
        proof
          let f be A->B;
          assume !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A)) [21];
          !(x':A).
              (P:A->B->bool) (x':A)
              ((\(z:A).
                    if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A))
              (x':A)) [22]
          proof
            let x' be A;
            (x':A) = (x:A) ==> (P:A->B->bool) (x':A) (y1:B) [23]
            proof
              assume (x':A) = (x:A) [24];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),15,14,19,18,21,24;
            ~((x':A) = (x:A))
            ==> (P:A->B->bool) (x':A) ((f:A->B) (x':A)) [25]
            proof
              assume ~((x':A) = (x:A)) [26];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),15,14,19,18,21,26;
            (P:A->B->bool) (x':A)
            (if (x':A) = (x:A) then (y1:B) else (f:A->B) (x':A)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),15,14,19,18,21,23,25;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),15,14,19,18,21,27;
          !(x':A).
              (P:A->B->bool) (x':A)
              ((\(z:A).
                    if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A))
              (x':A)) [28]
          proof
            let x' be A;
            (x':A) = (x:A) ==> (P:A->B->bool) (x':A) (y2:B) [29]
            proof
              assume (x':A) = (x:A) [30];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),15,14,19,18,21,30;
            ~((x':A) = (x:A))
            ==> (P:A->B->bool) (x':A) ((f:A->B) (x':A)) [31]
            proof
              assume ~((x':A) = (x:A)) [32];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),15,14,19,18,21,32;
            (P:A->B->bool) (x':A)
            (if (x':A) = (x:A) then (y2:B) else (f:A->B) (x':A)) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),15,14,19,18,21,29,31;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),15,14,19,18,21,33;
          (!(x':A).
               (P:A->B->bool) (x':A)
               ((\(z:A).
                     if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A))
               (x':A))) /\
          (!(x':A).
               (P:A->B->bool) (x':A)
               ((\(z:A).
                     if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A))
               (x':A))) [34]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC)),15,14,19,18,21,22,28;
          (\(z:A). if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A)) =
          (\(z:A). if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),15,14,19,18,21,34;
          (\(z:A). if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A))
          (x:A) =
          (\(z:A). if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A))
          (x:A)
          ==> (y1:B) = (y2:B) [36]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [])),15,14,19,18,21;
          (\(z:A). if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A)) =
          (\(z:A). if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A))
          ==> (y1:B) = (y2:B) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (C AP_THM (parse_term "x:A")))),15,14,19,18,21,36;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(\\z. if z = x then y1 else (f:A->B) z) =\n                  (\\z. if z = x then y2 else (f:A->B) z)")
  MP_TAC),15,14,19,18,21,35,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM (X_CHOOSE_TAC (parse_term "f:A->B"))),15,14,19,18,20;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),15,14,17;
    !(x:A) (y:B) (x':B).
        (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
        ==> (y:B) = (x':B) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "x:A"; parse_term "y1:B"; parse_term "y2:B"]),15,14,16;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,14,38;
  (?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
  (!(f:A->B) (x':A->B).
       (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
       (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
       ==> (f:A->B) = (x':A->B))
  ==> (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) /\
      (!(x:A) (y:B) (x':B).
           (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
           ==> (y:B) = (x':B)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC)),13;
  ((?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) /\
   (!(x:A) (y:B) (x':B).
        (P:A->B->bool) (x:A) (y:B) /\ (P:A->B->bool) (x:A) (x':B)
        ==> (y:B) = (x':B))) =
  ((?(f:A->B). !(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
   (!(f:A->B) (x':A->B).
        (!(x:A). (P:A->B->bool) (x:A) ((f:A->B) (x:A))) /\
        (!(x:A). (P:A->B->bool) (x:A) ((x':A->B) (x:A)))
        ==> (f:A->B) = (x':A->B))) [40]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),12,39;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; SKOLEM_THM; FORALL_AND_THM]),40;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extend default congruences for contextual rewriting.                      *)
(* ------------------------------------------------------------------------- *)

let COND_CONG =
  TAUT `(g = g') ==>
        (g' ==> (t = t')) ==>
        (~g' ==> (e = e')) ==>
        ((if g then t else e) = (if g' then t' else e'))` in
  extend_basic_congs [COND_CONG];;

let COND_EQ_CLAUSE = Miz3_inline.prove
 (`(if x = x then y else z) = y`,
  ("@binding:class.ml:470:21:__miz3_local_19430:0", {miz|parameter x be ?3094;
parameter z y be ?3087;
(if x = x then y else z) = y by REWRITE_TAC [];
|miz})) in
 extend_basic_rewrites [COND_EQ_CLAUSE];;

(* ------------------------------------------------------------------------- *)
(* We can now treat "bool" as an enumerated type for some purposes.          *)
(* ------------------------------------------------------------------------- *)

let bool_INDUCT = Miz3_inline.prove
 (`!P. P F /\ P T ==> !x. P x`,
  ("@binding:class.ml:479:4:bool_INDUCT:0", {miz|forall P. P false /\ P true ==> (forall x. P x)
proof
  let P be bool->bool;
  assume P false /\ P true [hyp];
  let x be bool;
  now [first]
    assume x <=> true [hyp2];
    thus P x by ASM_REWRITE_TAC [], hyp, hyp2;
  end;
  now [second]
    assume x <=> false [hyp3];
    thus P x by ASM_REWRITE_TAC [], hyp, hyp3;
  end;
qed by DISJ_CASES_TAC (SPEC `x:bool` BOOL_CASES_AX), hyp, first, second;
|miz}));;

let bool_RECURSION = Miz3_inline.prove
 (`!a b:A. ?f. f F = a /\ f T = b`,
  ("@binding:class.ml:484:4:bool_RECURSION:0", {miz|!(a:A) b. (exists f. f false = a /\ f true = b)
proof
  let a b be A;
  take \x. if x then b else a;
qed by REWRITE_TAC [];
|miz}));;

let inductive_type_store = ref
 ["bool",(2,bool_INDUCT,bool_RECURSION)];;

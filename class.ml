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
(\(x:A). (t:A->B) (x:A)) = (t:A->B) [1] by MATCH_ACCEPT_TAC ETA_AX;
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
  ("@binding:class.ml:30:4:EQ_EXT:0", {miz|!(f:A->B) (g:A->B).
    (!(x:A). (f:A->B) (x:A) = (g:A->B) (x:A)) ==> (f:A->B) = (g:A->B) [1]
proof
  let f g be A->B;
  (\(x:A). (f:A->B) (x:A)) = (\(x:A). (g:A->B) (x:A))
  ==> (f:A->B) = (g:A->B) [2] by REWRITE_TAC [ETA_AX];
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (ABS (parse_term "x:A"))) (SPEC (parse_term "x:A")))),2;
|miz}));;

let FUN_EQ_THM = Miz3_inline.prove
 (`!(f:A->B) g. f = g <=> (!x. f x = g x)`,
  ("@binding:class.ml:35:4:FUN_EQ_THM:0", {miz|!(f:A->B) (g:A->B).
    ((f:A->B) = (g:A->B)) = (!(x:A). (f:A->B) (x:A) = (g:A->B) (x:A)) [1]
proof
  let f g be A->B;
  !(x:A). (g:A->B) (x:A) = (g:A->B) (x:A) [2]
  proof
    let x be A;
  qed by REFL_TAC;
  (f:A->B) = (g:A->B) ==> (!(x:A). (f:A->B) (x:A) = (g:A->B) (x:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),2;
  (!(x:A). (f:A->B) (x:A) = (g:A->B) (x:A)) ==> (f:A->B) = (g:A->B) [4]
    by MATCH_ACCEPT_TAC EQ_EXT;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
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
  ("@binding:class.ml:60:4:EXISTS_THM:0", {miz|((?):(A->bool)->bool) =
(\(P:A->bool). (P:A->bool) (((@):(A->bool)->A) (P:A->bool))) [1]
proof
  !(P:A->bool).
      ((?):(A->bool)->bool) (P:A->bool) =
      (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [2]
  proof
    let P be A->bool;
    !(x:A).
        (P:A->bool) (x:A)
        ==> (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [3]
    proof
      let x be A;
    qed by MATCH_ACCEPT_TAC SELECT_AX;
    (?(x:A). (P:A->bool) (x:A))
    ==> (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),3;
    (P:A->bool) (((@):(A->bool)->A) (P:A->bool))
    ==> (?(x:A). (P:A->bool) (x:A)) [5]
    proof
      assume (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [6];
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "((@) P):A")),6,6;
    (?(x:A). (P:A->bool) (x:A)) =
    (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [7]
      by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX]),7;
  !(x:A->bool).
      ((?):(A->bool)->bool) (x:A->bool) =
      (x:A->bool) (((@):(A->bool)->A) (x:A->bool)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "P:A->bool")),2;
  !(x:A->bool).
      ((?):(A->bool)->bool) (x:A->bool) =
      (\(P:A->bool). (P:A->bool) (((@):(A->bool)->A) (P:A->bool)))
      (x:A->bool) [9] by MIZ3_HOL_BRANCHES [] 1 (BETA_TAC),8;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_EXT),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Rules and so on for the select operator.                                  *)
(* ------------------------------------------------------------------------- *)

let SELECT_RULE =
  let P = `P:A->bool` in
  let pth = Miz3_inline.prove
   (`(?) (P:A->bool) ==> P((@) P)`,
    ("@binding:class.ml:74:12:__miz3_local_3024:0", {miz|parameter P be A->bool;
((?):(A->bool)->bool) (P:A->bool)
==> (P:A->bool) (((@):(A->bool)->A) (P:A->bool)) [1] by SIMP_TAC [SELECT_AX; ETA_AX];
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
(P:A->bool) (((@):(A->bool)->A) (P:A->bool)) =
((?):(A->bool)->bool) (P:A->bool) [1] by REWRITE_TAC [EXISTS_THM];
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
  ("@binding:class.ml:102:4:SELECT_REFL:0", {miz|!(x:A). (@(y:A). (y:A) = (x:A)) = (x:A) [1]
proof
  let x be A;
  (x:A) = (x:A) [2] by REFL_TAC;
  ?(y:A). (y:A) = (x:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "x:A")),2;
qed by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),3;
|miz}));;

let SELECT_UNIQUE = Miz3_inline.prove
 (`!P x. (!y:A. P y = (y = x)) ==> ((@) P = x)`,
  ("@binding:class.ml:107:4:SELECT_UNIQUE:0", {miz|!(P:A->bool) (x:A).
    (!(y:A). (P:A->bool) (y:A) = (y:A) = (x:A))
    ==> ((@):(A->bool)->A) (P:A->bool) = (x:A) [1]
proof
  let P be A->bool;
  let x be A;
  assume !(y:A). (P:A->bool) (y:A) = (y:A) = (x:A) [2];
  (@(x':A). (P:A->bool) (x':A)) = (x:A) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [SELECT_REFL]),2;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX]),2,3;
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
  ("@binding:class.ml:140:4:EXCLUDED_MIDDLE:0", {miz|!(t:bool). (t:bool) \/ ~(t:bool) [1]
proof
  let t be bool;
  (F:bool) = (F:bool) [2] by REFL_TAC;
  (F:bool) = (F:bool) \/ (t:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISJ1_TAC),2;
  ?(x:bool). (x:bool) = (F:bool) \/ (t:bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "F")),3;
  (@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) = (F:bool) \/ (t:bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),4;
  (T:bool) = (T:bool) [6] by REFL_TAC;
  (T:bool) = (T:bool) \/ (t:bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISJ1_TAC),6;
  ?(x:bool). (x:bool) = (T:bool) \/ (t:bool) [8]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "T")),7;
  (@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) = (T:bool) \/ (t:bool) [9]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SELECT_CONV),8;
  ((@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) = (F:bool) \/ (t:bool)) /\
  ((@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) = (T:bool) \/ (t:bool)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,9;
  (T:bool) = (@(x:bool). (x:bool) = (T:bool) \/ (t:bool))
  ==> (F:bool) = (@(x:bool). (x:bool) = (F:bool) \/ (t:bool))
  ==> (t:bool) \/ ~(t:bool) [11]
  proof
    assume (T:bool) = (@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) [12];
    assume (F:bool) = (@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) [13];
    (t:bool) ==> (F:bool) [14]
    proof
      assume (t:bool) [15];
      ~((@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) =
        (@(x:bool). (x:bool) = (F:bool) \/ (t:bool)))
      ==> (@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [ITAUT (parse_term "p \\/ T <=> T")]),13,12,15;
      ~((T:bool) = (F:bool)) ==> (F:bool) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (PURE_ONCE_ASM_REWRITE_TAC []),13,12,15,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ITAUT (parse_term "~(T <=> F)"))),13,12,15,17;
    ~(t:bool) [18] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),13,12,14;
    (t:bool) \/ ~(t:bool) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),13,12,18;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC))),13,12,19;
  (t:bool)
  ==> (F:bool) = (@(x:bool). (x:bool) = (F:bool) \/ (t:bool))
  ==> (t:bool) \/ ~(t:bool) [20]
  proof
    assume (t:bool) [21];
    assume (F:bool) = (@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) [22];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC))),22,21;
  (T:bool) = (@(x:bool). (x:bool) = (T:bool) \/ (t:bool))
  ==> (t:bool)
  ==> (t:bool) \/ ~(t:bool) [23]
  proof
    assume (T:bool) = (@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) [24];
    assume (t:bool) [25];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC))),25,24;
  (t:bool) ==> (t:bool) \/ ~(t:bool) [26]
  proof
    assume (t:bool) [27];
  qed
    by MIZ3_HOL_CONTEXT [""] (TRY (then_ DISJ1_TAC (FIRST_ASSUM ACCEPT_TAC))),27;
  ((@(x:bool). (x:bool) = (F:bool) \/ (t:bool)) = (F:bool) \/ (t:bool)) /\
  ((@(x:bool). (x:bool) = (T:bool) \/ (t:bool)) = (T:bool) \/ (t:bool))
  ==> (t:bool) \/ ~(t:bool) [28]
    by MIZ3_HOL_BRANCHES [] 4 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),11,20,23,26;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "(((@x. (x <=> F) \\/ t) <=> F) \\/ t) /\\ (((@x. (x <=> T) \\/ t) <=> T) \\/ t)")
  MP_TAC),10,28;
|miz}));;

let BOOL_CASES_AX = Miz3_inline.prove
 (`!t. (t <=> T) \/ (t <=> F)`,
  ("@binding:class.ml:154:4:BOOL_CASES_AX:0", {miz|!(t:bool). (t:bool) = (T:bool) \/ (t:bool) = (F:bool) [1]
proof
  let t be bool;
  (t:bool) ==> (t:bool) = (T:bool) \/ (t:bool) = (F:bool) [2]
  proof
    assume (t:bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~(t:bool) ==> (t:bool) = (T:bool) \/ (t:bool) = (F:bool) [4]
  proof
    assume ~(t:bool) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPEC (parse_term "t:bool") EXCLUDED_MIDDLE)),2,4;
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
  ("@binding:class.ml:233:4:NOT_EXISTS_THM:0", {miz|!(P:A->bool).
    ~(?(x:A). (P:A->bool) (x:A)) = (!(x:A). ~(P:A->bool) (x:A)) [1]
proof
  let P be A->bool;
  ~(?(x:A). (P:A->bool) (x:A)) ==> (!(x:A). ~(P:A->bool) (x:A)) [2]
  proof
    assume ~(?(x:A). (P:A->bool) (x:A)) [3];
    let x be A;
    (P:A->bool) (x:A) ==> (F:bool) [4]
    proof
      assume (P:A->bool) (x:A) [5];
      ?(x:A). (P:A->bool) (x:A) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "x:A")),5,5;
      ~(?(x:A). (P:A->bool) (x:A)) ==> (F:bool) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(?x:A. P x)")),3,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),3,4;
  (!(x:A). ~(P:A->bool) (x:A)) ==> ~(?(x:A). (P:A->bool) (x:A)) [9]
  proof
    assume !(x:A). ~(P:A->bool) (x:A) [10];
    !(x:A). (P:A->bool) (x:A) ==> (F:bool) [11]
    proof
      let x be A;
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),10;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CHOOSE_THEN MP_TAC)),10,11;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,9;
|miz}));;

let EXISTS_NOT_THM = Miz3_inline.prove
 (`!P. (?x:A. ~(P x)) <=> ~(!x. P x)`,
  ("@binding:class.ml:240:4:EXISTS_NOT_THM:0", {miz|!(P:A->bool).
    (?(x:A). ~(P:A->bool) (x:A)) = ~(!(x:A). (P:A->bool) (x:A)) [1]
proof
  !(P:A->bool).
      ~(?(x:A). ~(P:A->bool) (x:A)) = (!(x:A). (P:A->bool) (x:A)) [2]
    by REWRITE_TAC [NOT_EXISTS_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a <=> ~b) <=> (~a <=> b)")]),2;
|miz}));;

let NOT_FORALL_THM = Miz3_inline.prove
 (`!P. ~(!x. P x) <=> (?x:A. ~(P x))`,
  ("@binding:class.ml:245:4:NOT_FORALL_THM:0", {miz|!(P:A->bool).
    ~(!(x:A). (P:A->bool) (x:A)) = (?(x:A). ~(P:A->bool) (x:A)) [1] by MATCH_ACCEPT_TAC (GSYM EXISTS_NOT_THM);
|miz}));;

let FORALL_NOT_THM = Miz3_inline.prove
 (`!P. (!x. ~(P x)) <=> ~(?x:A. P x)`,
  ("@binding:class.ml:249:4:FORALL_NOT_THM:0", {miz|!(P:A->bool).
    (!(x:A). ~(P:A->bool) (x:A)) = ~(?(x:A). (P:A->bool) (x:A)) [1] by MATCH_ACCEPT_TAC (GSYM NOT_EXISTS_THM);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expand quantification over Booleans.                                      *)
(* ------------------------------------------------------------------------- *)

let FORALL_BOOL_THM = Miz3_inline.prove
  (`(!b. P b) <=> P T /\ P F`,
   ("@binding:class.ml:257:4:FORALL_BOOL_THM:0", {miz|parameter P be bool->bool;
(!(b:bool). (P:bool->bool) (b:bool)) =
((P:bool->bool) (T:bool) /\ (P:bool->bool) (F:bool)) [1]
proof
  (!(b:bool). (P:bool->bool) (b:bool))
  ==> (P:bool->bool) (T:bool) /\ (P:bool->bool) (F:bool) [2]
  proof
    assume !(b:bool). (P:bool->bool) (b:bool) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  (P:bool->bool) (T:bool) /\ (P:bool->bool) (F:bool)
  ==> (!(b:bool). (P:bool->bool) (b:bool)) [4]
  proof
    assume (P:bool->bool) (T:bool) /\ (P:bool->bool) (F:bool) [5];
    let b be bool;
    (P:bool->bool) (T:bool) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
    (P:bool->bool) (F:bool) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),5,6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
|miz}));;

let EXISTS_BOOL_THM = Miz3_inline.prove
 (`(?b. P b) <=> P T \/ P F`,
  ("@binding:class.ml:262:4:EXISTS_BOOL_THM:0", {miz|parameter P be bool->bool;
(?(b:bool). (P:bool->bool) (b:bool)) =
((P:bool->bool) (T:bool) \/ (P:bool->bool) (F:bool)) [1]
proof
  ~(?(b:bool). (P:bool->bool) (b:bool)) =
  ~((P:bool->bool) (T:bool) \/ (P:bool->bool) (F:bool)) [2]
    by REWRITE_TAC [DE_MORGAN_THM; NOT_EXISTS_THM; FORALL_BOOL_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p <=> ~q) ==> (p <=> q)"))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Universal quantifier and disjunction                                      *)
(* ------------------------------------------------------------------------- *)

let LEFT_FORALL_OR_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x \/ Q) <=> (!x. P x) \/ Q`,
  ("@binding:class.ml:271:4:LEFT_FORALL_OR_THM:0", {miz|!(P:A->bool) (Q:bool).
    (!(x:A). (P:A->bool) (x:A) \/ (Q:bool)) =
    ((!(x:A). (P:A->bool) (x:A)) \/ (Q:bool)) [1]
proof
  let P be A->bool;
  let Q be bool;
  ~(!(x:A). (P:A->bool) (x:A) \/ (Q:bool)) =
  ~((!(x:A). (P:A->bool) (x:A)) \/ (Q:bool)) [2]
    by REWRITE_TAC [NOT_FORALL_THM; DE_MORGAN_THM; LEFT_EXISTS_AND_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),2;
|miz}));;

let RIGHT_FORALL_OR_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P \/ Q x) <=> P \/ (!x. Q x)`,
  ("@binding:class.ml:276:4:RIGHT_FORALL_OR_THM:0", {miz|!(P:bool) (Q:A->bool).
    (!(x:A). (P:bool) \/ (Q:A->bool) (x:A)) =
    ((P:bool) \/ (!(x:A). (Q:A->bool) (x:A))) [1]
proof
  let P be bool;
  let Q be A->bool;
  ~(!(x:A). (P:bool) \/ (Q:A->bool) (x:A)) =
  ~((P:bool) \/ (!(x:A). (Q:A->bool) (x:A))) [2]
    by REWRITE_TAC [NOT_FORALL_THM; DE_MORGAN_THM; RIGHT_EXISTS_AND_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),2;
|miz}));;

let LEFT_OR_FORALL_THM = Miz3_inline.prove
 (`!P Q. (!x:A. P x) \/ Q <=> (!x. P x \/ Q)`,
  ("@binding:class.ml:281:4:LEFT_OR_FORALL_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((!(x:A). (P:A->bool) (x:A)) \/ (Q:bool)) =
    (!(x:A). (P:A->bool) (x:A) \/ (Q:bool)) [1] by MATCH_ACCEPT_TAC (GSYM LEFT_FORALL_OR_THM);
|miz}));;

let RIGHT_OR_FORALL_THM = Miz3_inline.prove
 (`!P Q. P \/ (!x:A. Q x) <=> (!x. P \/ Q x)`,
  ("@binding:class.ml:285:4:RIGHT_OR_FORALL_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) \/ (!(x:A). (Q:A->bool) (x:A))) =
    (!(x:A). (P:bool) \/ (Q:A->bool) (x:A)) [1] by MATCH_ACCEPT_TAC (GSYM RIGHT_FORALL_OR_THM);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Implication and quantifiers.                                              *)
(* ------------------------------------------------------------------------- *)

let LEFT_IMP_FORALL_THM = Miz3_inline.prove
 (`!P Q. ((!x:A. P x) ==> Q) <=> (?x. P x ==> Q)`,
  ("@binding:class.ml:293:4:LEFT_IMP_FORALL_THM:0", {miz|!(P:A->bool) (Q:bool).
    ((!(x:A). (P:A->bool) (x:A)) ==> (Q:bool)) =
    (?(x:A). (P:A->bool) (x:A) ==> (Q:bool)) [1]
proof
  let P be A->bool;
  let Q be bool;
  ~((!(x:A). (P:A->bool) (x:A)) ==> (Q:bool)) =
  ~(?(x:A). (P:A->bool) (x:A) ==> (Q:bool)) [2]
    by REWRITE_TAC [NOT_EXISTS_THM; NOT_IMP; LEFT_AND_FORALL_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),2;
|miz}));;

let LEFT_EXISTS_IMP_THM = Miz3_inline.prove
 (`!P Q. (?x. P x ==> Q) <=> ((!x:A. P x) ==> Q)`,
  ("@binding:class.ml:298:4:LEFT_EXISTS_IMP_THM:0", {miz|!(P:A->bool) (Q:bool).
    (?(x:A). (P:A->bool) (x:A) ==> (Q:bool)) =
    ((!(x:A). (P:A->bool) (x:A)) ==> (Q:bool)) [1] by MATCH_ACCEPT_TAC (GSYM LEFT_IMP_FORALL_THM);
|miz}));;

let RIGHT_IMP_EXISTS_THM = Miz3_inline.prove
 (`!P Q. (P ==> ?x:A. Q x) <=> (?x:A. P ==> Q x)`,
  ("@binding:class.ml:302:4:RIGHT_IMP_EXISTS_THM:0", {miz|!(P:bool) (Q:A->bool).
    ((P:bool) ==> (?(x:A). (Q:A->bool) (x:A))) =
    (?(x:A). (P:bool) ==> (Q:A->bool) (x:A)) [1]
proof
  let P be bool;
  let Q be A->bool;
  ~((P:bool) ==> (?(x:A). (Q:A->bool) (x:A))) =
  ~(?(x:A). (P:bool) ==> (Q:A->bool) (x:A)) [2]
    by REWRITE_TAC [NOT_EXISTS_THM; NOT_IMP; RIGHT_AND_FORALL_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a <=> b) <=> (~a <=> ~b)")]),2;
|miz}));;

let RIGHT_EXISTS_IMP_THM = Miz3_inline.prove
 (`!P Q. (?x:A. P ==> Q x) <=> (P ==> ?x:A. Q x)`,
  ("@binding:class.ml:307:4:RIGHT_EXISTS_IMP_THM:0", {miz|!(P:bool) (Q:A->bool).
    (?(x:A). (P:bool) ==> (Q:A->bool) (x:A)) =
    ((P:bool) ==> (?(x:A). (Q:A->bool) (x:A))) [1] by MATCH_ACCEPT_TAC (GSYM RIGHT_IMP_EXISTS_THM);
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
  ("@binding:class.ml:319:4:COND_CLAUSES:0", {miz|!(t1:A) (t2:A).
    (if (T:bool) then (t1:A) else (t2:A)) = (t1:A) /\
    (if (F:bool) then (t1:A) else (t2:A)) = (t2:A) [1] by REWRITE_TAC [COND_DEF];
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
  ("@binding:class.ml:342:4:COND_EXPAND:0", {miz|!(b:bool) (t1:bool) (t2:bool).
    (if (b:bool) then (t1:bool) else (t2:bool)) =
    ((~(b:bool) \/ (t1:bool)) /\ ((b:bool) \/ (t2:bool))) [1]
proof
  !(t1:bool) (b:bool) (t2:bool).
      (if (b:bool) then (t1:bool) else (t2:bool)) =
      ((~(b:bool) \/ (t1:bool)) /\ ((b:bool) \/ (t2:bool))) [2]
  proof
    let t1 b t2 be bool;
    (if (T:bool) then (t1:bool) else (t2:bool)) =
    ((~(T:bool) \/ (t1:bool)) /\ ((T:bool) \/ (t2:bool))) [3]
      by REWRITE_TAC [];
    (if (F:bool) then (t1:bool) else (t2:bool)) =
    ((~(F:bool) \/ (t1:bool)) /\ ((F:bool) \/ (t2:bool))) [4]
      by REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COND_ID = Miz3_inline.prove
 (`!b (t:A). (if b then t else t) = t`,
  ("@binding:class.ml:347:4:COND_ID:0", {miz|!(b:bool) (t:A). (if (b:bool) then (t:A) else (t:A)) = (t:A) [1]
proof
  let b be bool;
  let t be A;
  (if (T:bool) then (t:A) else (t:A)) = (t:A) [2] by REWRITE_TAC [];
  (if (F:bool) then (t:A) else (t:A)) = (t:A) [3] by REWRITE_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),2,3;
|miz}));;

let COND_RAND = Miz3_inline.prove
 (`!b (f:A->B) x y. f (if b then x else y) = (if b then f x else f y)`,
  ("@binding:class.ml:351:4:COND_RAND:0", {miz|!(b:bool) (f:A->B) (x:A) (y:A).
    (f:A->B) (if (b:bool) then (x:A) else (y:A)) =
    (if (b:bool) then (f:A->B) (x:A) else (f:A->B) (y:A)) [1]
proof
  !(b:bool) (x:A) (y:A) (f:A->B).
      (f:A->B) (if (b:bool) then (x:A) else (y:A)) =
      (if (b:bool) then (f:A->B) (x:A) else (f:A->B) (y:A)) [2]
  proof
    let b be bool;
    let x y be A;
    let f be A->B;
    (f:A->B) (if (T:bool) then (x:A) else (y:A)) =
    (if (T:bool) then (f:A->B) (x:A) else (f:A->B) (y:A)) [3]
      by REWRITE_TAC [];
    (f:A->B) (if (F:bool) then (x:A) else (y:A)) =
    (if (F:bool) then (f:A->B) (x:A) else (f:A->B) (y:A)) [4]
      by REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let COND_RATOR = Miz3_inline.prove
 (`!b (f:A->B) g x. (if b then f else g)(x) = (if b then f x else g x)`,
  ("@binding:class.ml:355:4:COND_RATOR:0", {miz|!(b:bool) (f:A->B) (g:A->B) (x:A).
    (if (b:bool) then (f:A->B) else (g:A->B)) (x:A) =
    (if (b:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) [1]
proof
  let b be bool;
  let f g be A->B;
  let x be A;
  (if (T:bool) then (f:A->B) else (g:A->B)) (x:A) =
  (if (T:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) [2]
    by REWRITE_TAC [];
  (if (F:bool) then (f:A->B) else (g:A->B)) (x:A) =
  (if (F:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) [3]
    by REWRITE_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),2,3;
|miz}));;

let COND_ABS = Miz3_inline.prove
 (`!b (f:A->B) g. (\x. if b then f x else g x) = (if b then f else g)`,
  ("@binding:class.ml:359:4:COND_ABS:0", {miz|!(b:bool) (f:A->B) (g:A->B).
    (\(x:A). if (b:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
    (if (b:bool) then (f:A->B) else (g:A->B)) [1]
proof
  let b be bool;
  let f g be A->B;
  (\(x:A). if (T:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
  (if (T:bool) then (f:A->B) else (g:A->B)) [2] by REWRITE_TAC [ETA_AX];
  (\(x:A). if (F:bool) then (f:A->B) (x:A) else (g:A->B) (x:A)) =
  (if (F:bool) then (f:A->B) else (g:A->B)) [3] by REWRITE_TAC [ETA_AX];
qed by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "b:bool")),2,3;
|miz}));;

let COND_SWAP = Miz3_inline.prove
 (`!p x y:A. (if ~p then x else y) = (if p then y else x)`,
  ("@binding:class.ml:363:4:COND_SWAP:0", {miz|!(p:bool) (x:A) (y:A).
    (if ~(p:bool) then (x:A) else (y:A)) =
    (if (p:bool) then (y:A) else (x:A)) [1]
proof
  !(p:bool) (y:A) (x:A).
      (if ~(p:bool) then (x:A) else (y:A)) =
      (if (p:bool) then (y:A) else (x:A)) [2]
  proof
    let p be bool;
    let y x be A;
    (if ~(T:bool) then (x:A) else (y:A)) =
    (if (T:bool) then (y:A) else (x:A)) [3] by REWRITE_TAC [];
    (if ~(F:bool) then (x:A) else (y:A)) =
    (if (F:bool) then (y:A) else (x:A)) [4] by REWRITE_TAC [];
  qed
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "p:bool")),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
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
((A:bool) ==> (B:bool)) /\ ((C:bool) ==> (D:bool))
==> (if (b:bool) then (A:bool) else (C:bool))
==> (if (b:bool) then (B:bool) else (D:bool)) [1]
proof
  ((C:bool) ==> (D:bool))
  ==> ((A:bool) ==> (B:bool))
  ==> (if (b:bool) then (A:bool) else (C:bool))
  ==> (if (b:bool) then (B:bool) else (D:bool)) [2]
  proof
    assume (C:bool) ==> (D:bool) [3];
    assume (A:bool) ==> (B:bool) [4];
    (if (T:bool) then (A:bool) else (C:bool))
    ==> (if (T:bool) then (B:bool) else (D:bool)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    (if (F:bool) then (A:bool) else (C:bool))
    ==> (if (F:bool) then (B:bool) else (D:bool)) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (BOOL_CASES_TAC (parse_term "b:bool")),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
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
(P:A->bool) (if (c:bool) then (x:A) else (y:A)) =
(((c:bool) ==> (P:A->bool) (x:A)) /\ (~(c:bool) ==> (P:A->bool) (y:A))) [1]
proof
  (P:A->bool) (if (T:bool) then (x:A) else (y:A)) =
  (((T:bool) ==> (P:A->bool) (x:A)) /\
   (~(T:bool) ==> (P:A->bool) (y:A))) [2] by REWRITE_TAC [];
  (P:A->bool) (if (F:bool) then (x:A) else (y:A)) =
  (((F:bool) ==> (P:A->bool) (x:A)) /\
   (~(F:bool) ==> (P:A->bool) (y:A))) [3] by REWRITE_TAC [];
qed by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "c:bool")),2,3;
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
  ("@binding:class.ml:418:4:SKOLEM_THM:0", {miz|!(P:A->B->bool).
    (!(x:A). ?(y:B). (P:A->B->bool) (x:A) (y:B)) =
    (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) [1]
proof
  !(P:A->B->bool).
      (!(x:A). ?(y:B). (P:A->B->bool) (x:A) (y:B))
      ==> (?(y:A->B). !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A))) [2]
  proof
    let P be A->B->bool;
    assume !(x:A). ?(y:B). (P:A->B->bool) (x:A) (y:B) [3];
    !(x:A).
        (P:A->B->bool) (x:A)
        ((\(x':A). @(y:B). (P:A->B->bool) (x':A) (y:B)) (x:A)) [4]
    proof
      let x be A;
      ?(y:B). (P:A->B->bool) (x:A) (y:B) [5]
        by MIZ3_HOL_CONTEXT [""] (POP_ASSUM MATCH_ACCEPT_TAC),3;
      (P:A->B->bool) (x:A) (@(y:B). (P:A->B->bool) (x:A) (y:B)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC SELECT_CONV),3,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (BETA_TAC),3,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\x:A. @y:B. P x y")),3,4;
  !(y:A->B) (P:A->B->bool) (x:A).
      (!(x':A). (P:A->B->bool) (x':A) ((y:A->B) (x':A)))
      ==> (?(y':B). (P:A->B->bool) (x:A) (y':B)) [7]
  proof
    let y be A->B;
    let P be A->B->bool;
    let x be A;
    assume !(x:A). (P:A->B->bool) (x:A) ((y:A->B) (x:A)) [8];
    (P:A->B->bool) (x:A) ((y:A->B) (x:A)) [9]
      by MIZ3_HOL_CONTEXT [""] (POP_ASSUM MATCH_ACCEPT_TAC),8;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(y:A->B) x")),8,9;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT (orelse_ STRIP_TAC EQ_TAC)),2,7;
|miz}));;

let SKOLEM_THM_GEN = Miz3_inline.prove
 (`!P R. (!x:A. P x ==> ?y:B. R x y) <=> (?f. !x. P x ==> R x (f x))`,
  ("@binding:class.ml:426:4:SKOLEM_THM_GEN:0", {miz|!(P:A->bool) (R:A->B->bool).
    (!(x:A).
         (P:A->bool) (x:A) ==> (?(y:B). (R:A->B->bool) (x:A) (y:B))) =
    (?(f:A->B).
         !(x:A).
             (P:A->bool) (x:A)
             ==> (R:A->B->bool) (x:A) ((f:A->B) (x:A))) [1] by REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* NB: this one is true intutionistically and intensionally.                 *)
(* ------------------------------------------------------------------------- *)

let UNIQUE_SKOLEM_ALT = Miz3_inline.prove
 (`!P:A->B->bool. (!x. ?!y. P x y) <=> ?f. !x y. P x y <=> (f x = y)`,
  ("@binding:class.ml:434:4:UNIQUE_SKOLEM_ALT:0", {miz|!(P:A->B->bool).
    (!(x:A). ?!(y:B). (P:A->B->bool) (x:A) (y:B)) =
    (?(f:A->B).
         !(x:A) (y:B).
             (P:A->B->bool) (x:A) (y:B) = (f:A->B) (x:A) = (y:B)) [1]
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
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC),15,14,19,18,21,27;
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
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC),15,14,19,18,21,33;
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
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),15,14,19,18,21,22,28;
          (\(z:A). if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A)) =
          (\(z:A). if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A)) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),15,14,19,18,21,34;
          (\(z:A). if (z:A) = (x:A) then (y1:B) else (f:A->B) (z:A))
          (x:A) =
          (\(z:A). if (z:A) = (x:A) then (y2:B) else (f:A->B) (z:A))
          (x:A)
          ==> (y1:B) = (y2:B) [36]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),15,14,19,18,21;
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
(if (x:?3094) = (x:?3094) then (y:?3087) else (z:?3087)) = (y:?3087) [1] by REWRITE_TAC [];
|miz})) in
 extend_basic_rewrites [COND_EQ_CLAUSE];;

(* ------------------------------------------------------------------------- *)
(* We can now treat "bool" as an enumerated type for some purposes.          *)
(* ------------------------------------------------------------------------- *)

let bool_INDUCT = Miz3_inline.prove
 (`!P. P F /\ P T ==> !x. P x`,
  ("@binding:class.ml:479:4:bool_INDUCT:0", {miz|!(P:bool->bool).
    (P:bool->bool) (F:bool) /\ (P:bool->bool) (T:bool)
    ==> (!(x:bool). (P:bool->bool) (x:bool)) [1]
proof
  !(P:bool->bool) (x:bool).
      (P:bool->bool) (T:bool)
      ==> (P:bool->bool) (F:bool)
      ==> (P:bool->bool) (x:bool) [2]
  proof
    let P be bool->bool;
    let x be bool;
    assume (P:bool->bool) (T:bool) [3];
    assume (P:bool->bool) (F:bool) [4];
    (x:bool) = (T:bool) ==> (P:bool->bool) (x:bool) [5]
    proof
      assume (x:bool) = (T:bool) [6];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,6;
    (x:bool) = (F:bool) ==> (P:bool->bool) (x:bool) [7]
    proof
      assume (x:bool) = (F:bool) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,3,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (SPEC (parse_term "x:bool") BOOL_CASES_AX)),4,3,5,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let bool_RECURSION = Miz3_inline.prove
 (`!a b:A. ?f. f F = a /\ f T = b`,
  ("@binding:class.ml:484:4:bool_RECURSION:0", {miz|!(a:A) (b:A).
    ?(f:bool->A).
        (f:bool->A) (F:bool) = (a:A) /\ (f:bool->A) (T:bool) = (b:A) [1]
proof
  let a b be A;
  (\(x:bool). if (x:bool) then (b:A) else (a:A)) (F:bool) = (a:A) /\
  (\(x:bool). if (x:bool) then (b:A) else (a:A)) (T:bool) = (b:A) [2]
    by REWRITE_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\x. if x then b:A else a")),2;
|miz}));;

let inductive_type_store = ref
 ["bool",(2,bool_INDUCT,bool_RECURSION)];;

(* ========================================================================= *)
(* Syntax sugaring; theory of pairing, with a bit of support.                *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(*                 (c) Copyright, Marco Maggesi 2015                         *)
(* ========================================================================= *)

needs "impconv.ml";;

(* ------------------------------------------------------------------------- *)
(* Constants implementing (or at least tagging) syntactic sugar.             *)
(* ------------------------------------------------------------------------- *)

let LET_DEF = new_definition
 `LET (f:A->B) x = f x`;;

let LET_END_DEF = new_definition
 `LET_END (t:A) = t`;;

let GABS_DEF = new_definition
 `GABS (P:A->bool) = (@) P`;;

let GEQ_DEF = new_definition
 `GEQ a b = (a:A = b)`;;

let _SEQPATTERN = new_definition
 `_SEQPATTERN = \(r:A->B->bool) s x. if ?y. r x y then r x else s x`;;

let _UNGUARDED_PATTERN = new_definition
 `_UNGUARDED_PATTERN = \p r. p /\ r`;;

let _GUARDED_PATTERN = new_definition
 `_GUARDED_PATTERN = \p g r. p /\ g /\ r`;;

let _MATCH = new_definition
 `_MATCH =  \e (r:A->B->bool). if (?!) (r e) then (@) (r e) else @z. F`;;

let _FUNCTION = new_definition
 `_FUNCTION = \(r:A->B->bool) x. if (?!) (r x) then (@) (r x) else @z. F`;;

(* ------------------------------------------------------------------------- *)
(* Pair type.                                                                *)
(* ------------------------------------------------------------------------- *)

let mk_pair_def = new_definition
  `mk_pair (x:A) (y:B) = \a b. (a = x) /\ (b = y)`;;

let PAIR_EXISTS_THM = Miz3_inline.prove
 (`?x. ?(a:A) (b:B). x = mk_pair a b`,
  ("@binding:pair.ml:51:4:PAIR_EXISTS_THM:0", {miz|?(x:A->B->bool) (a:A) (b:B).
    (x:A->B->bool) = (mk_pair:A->B->A->B->bool) (a:A) (b:B) [1] by MESON_TAC [];
|miz}));;

let prod_tybij = new_type_definition
  "prod" ("ABS_prod","REP_prod") PAIR_EXISTS_THM;;

let REP_ABS_PAIR = Miz3_inline.prove
 (`!(x:A) (y:B). REP_prod (ABS_prod (mk_pair x y)) = mk_pair x y`,
  ("@binding:pair.ml:58:4:REP_ABS_PAIR:0", {miz|!(x:A) (y:B).
    (REP_prod:A#B->A->B->bool)
    ((ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) =
    (mk_pair:A->B->A->B->bool) (x:A) (y:B) [1] by MESON_TAC [prod_tybij];
|miz}));;

parse_as_infix (",",(14,"right"));;

let COMMA_DEF = new_definition
 `(x:A),(y:B) = ABS_prod(mk_pair x y)`;;

let FST_DEF = new_definition
 `FST (p:A#B) = @x. ?y. p = x,y`;;

let SND_DEF = new_definition
 `SND (p:A#B) = @y. ?x. p = x,y`;;

let PAIR_EQ = Miz3_inline.prove
 (`!(x:A) (y:B) a b. (x,y = a,b) <=> (x = a) /\ (y = b)`,
  ("@binding:pair.ml:73:4:PAIR_EQ:0", {miz|!(x:A) (y:B) (a:A) (b:B).
    ((x:A),(y:B) = (a:A),(b:B)) = ((x:A) = (a:A) /\ (y:B) = (b:B)) [1]
proof
  !(x:A) (a:A) (y:B) (b:B).
      ((x:A),(y:B) = (a:A),(b:B)) = ((x:A) = (a:A) /\ (y:B) = (b:B)) [2]
  proof
    let x a be A;
    let y b be B;
    (!(x':A) (x'':B).
     ((x':A) = (x:A) /\ (x'':B) = (y:B)) =
     ((x':A) = (a:A) /\ (x'':B) = (b:B)))
    ==> (x:A) = (a:A) /\ (y:B) = (b:B) [3] by MESON_TAC [];
    (mk_pair:A->B->A->B->bool) (x:A) (y:B) =
    (mk_pair:A->B->A->B->bool) (a:A) (b:B)
    ==> (x:A) = (a:A) /\ (y:B) = (b:B) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mk_pair_def; FUN_EQ_THM]),3;
    (REP_prod:A#B->A->B->bool)
    ((ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) =
    (REP_prod:A#B->A->B->bool)
    ((ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (a:A) (b:B)))
    ==> (x:A) = (a:A) /\ (y:B) = (b:B) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REP_ABS_PAIR]),4;
    (ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (x:A) (y:B)) =
    (ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (a:A) (b:B))
    ==> (x:A) = (a:A) /\ (y:B) = (b:B) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "REP_prod:A#B->A->B->bool")))),5;
    (x:A),(y:B) = (a:A),(b:B) ==> (x:A) = (a:A) /\ (y:B) = (b:B) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMMA_DEF]),6;
    (x:A) = (a:A) /\ (y:B) = (b:B) ==> (x:A),(y:B) = (a:A),(b:B) [8]
      by MESON_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let PAIR_SURJECTIVE = Miz3_inline.prove
 (`!p:A#B. ?x y. p = x,y`,
  ("@binding:pair.ml:82:4:PAIR_SURJECTIVE:0", {miz|!(p:A#B). ?(x:A) (y:B). (p:A#B) = (x:A),(y:B) [1]
proof
  let p be A#B;
  !(a:A) (b:B).
      (REP_prod:A#B->A->B->bool) (p:A#B) =
      (mk_pair:A->B->A->B->bool) (a:A) (b:B)
      ==> (?(x:A) (y:B).
               (p:A#B) =
               (ABS_prod:(A->B->bool)->A#B)
               ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) [2]
  proof
    let a be A;
    let b be B;
    (ABS_prod:(A->B->bool)->A#B) ((mk_pair:A->B->A->B->bool) (a:A) (b:B)) =
    (ABS_prod:(A->B->bool)->A#B) ((mk_pair:A->B->A->B->bool) (a:A) (b:B)) [3]
      by REFL_TAC;
    ?(x:A) (y:B).
        (ABS_prod:(A->B->bool)->A#B)
        ((mk_pair:A->B->A->B->bool) (a:A) (b:B)) =
        (ABS_prod:(A->B->bool)->A#B)
        ((mk_pair:A->B->A->B->bool) (x:A) (y:B)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY EXISTS_TAC [parse_term "a:A"; parse_term "b:B"]),3;
    (p:A#B) =
    (ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (a:A) (b:B))
    ==> (?(x:A) (y:B).
             (p:A#B) =
             (ABS_prod:(A->B->bool)->A#B)
             ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),4;
    (ABS_prod:(A->B->bool)->A#B) ((REP_prod:A#B->A->B->bool) (p:A#B)) =
    (ABS_prod:(A->B->bool)->A#B)
    ((mk_pair:A->B->A->B->bool) (a:A) (b:B))
    ==> (?(x:A) (y:B).
             (p:A#B) =
             (ABS_prod:(A->B->bool)->A#B)
             ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJUNCT1 prod_tybij]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "ABS_prod:(A->B->bool)->A#B")))),6;
  (?(a:A) (b:B).
       (REP_prod:A#B->A->B->bool) (p:A#B) =
       (mk_pair:A->B->A->B->bool) (a:A) (b:B))
  ==> (?(x:A) (y:B).
           (p:A#B) =
           (ABS_prod:(A->B->bool)->A#B)
           ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "a:A") (X_CHOOSE_THEN (parse_term "b:B") MP_TAC))),2;
  (?(a:A) (b:B).
       (REP_prod:A#B->A->B->bool) (p:A#B) =
       (mk_pair:A->B->A->B->bool) (a:A) (b:B)) =
  (REP_prod:A#B->A->B->bool)
  ((ABS_prod:(A->B->bool)->A#B) ((REP_prod:A#B->A->B->bool) (p:A#B))) =
  (REP_prod:A#B->A->B->bool) (p:A#B)
  ==> (?(x:A) (y:B).
           (p:A#B) =
           (ABS_prod:(A->B->bool)->A#B)
           ((mk_pair:A->B->A->B->bool) (x:A) (y:B))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJUNCT1 prod_tybij]),7;
  ?(x:A) (y:B).
      (p:A#B) =
      (ABS_prod:(A->B->bool)->A#B)
      ((mk_pair:A->B->A->B->bool) (x:A) (y:B)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPEC (parse_term "REP_prod p :A->B->bool") (CONJUNCT2 prod_tybij))),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COMMA_DEF]),9;
|miz}));;

let FST = Miz3_inline.prove
 (`!(x:A) (y:B). FST(x,y) = x`,
  ("@binding:pair.ml:92:4:FST:0", {miz|!(x:A) (y:B). (FST:A#B->A) ((x:A),(y:B)) = (x:A) [1]
proof
  !(y:B) (x:A). (FST:A#B->A) ((x:A),(y:B)) = (x:A) [2]
  proof
    let y be B;
    let x be A;
  qed by REWRITE_TAC [FST_DEF];
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SND = Miz3_inline.prove
 (`!(x:A) (y:B). SND(x,y) = y`,
  ("@binding:pair.ml:100:4:SND:0", {miz|!(x:A) (y:B). (SND:A#B->B) ((x:A),(y:B)) = (y:B) [1]
proof
  let x be A;
  let y be B;
qed by REWRITE_TAC [SND_DEF];
|miz}));;

let PAIR = Miz3_inline.prove
 (`!x:A#B. FST x,SND x = x`,
  ("@binding:pair.ml:108:4:PAIR:0", {miz|!(x:A#B). (FST:A#B->A) (x:A#B),(SND:A#B->B) (x:A#B) = (x:A#B) [1]
proof
  let x be A#B;
  !(a:A) (b:B).
      (FST:A#B->A) ((a:A),(b:B)),(SND:A#B->B) ((a:A),(b:B)) =
      (a:A),(b:B) [2]
  proof
    let a be A;
    let b be B;
  qed by REWRITE_TAC [FST; SND];
qed by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_THEN (parse_term "a:A")
  (X_CHOOSE_THEN (parse_term "b:B") SUBST1_TAC)
  (SPEC (parse_term "x:A#B") PAIR_SURJECTIVE)),2;
|miz}));;

let pair_INDUCT = Miz3_inline.prove
 (`!P:A#B->bool. (!x y. P (x,y)) ==> !p. P p`,
  ("@binding:pair.ml:115:4:pair_INDUCT:0", {miz|!(P:A#B->bool).
    (!(x:A) (y:B). (P:A#B->bool) ((x:A),(y:B)))
    ==> (!(p:A#B). (P:A#B->bool) (p:A#B)) [1]
proof
  !(P:A#B->bool) (p:A#B).
      (!(x:A) (y:B). (P:A#B->bool) ((x:A),(y:B)))
      ==> (P:A#B->bool) (p:A#B) [2]
  proof
    let P be A#B->bool;
    let p be A#B;
    assume !(x:A) (y:B). (P:A#B->bool) ((x:A),(y:B)) [3];
    (P:A#B->bool) ((FST:A#B->A) (p:A#B),(SND:A#B->B) (p:A#B)) [4]
      by MIZ3_HOL_CONTEXT [""] (FIRST_ASSUM MATCH_ACCEPT_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM PAIR]),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let pair_RECURSION = Miz3_inline.prove
 (`!PAIR'. ?fn:A#B->C. !a0 a1. fn (a0,a1) = PAIR' a0 a1`,
  ("@binding:pair.ml:121:4:pair_RECURSION:0", {miz|!(PAIR':A->B->C).
    ?(fn:A#B->C).
        !(a0:A) (a1:B).
            (fn:A#B->C) ((a0:A),(a1:B)) = (PAIR':A->B->C) (a0:A) (a1:B) [1]
proof
  let PAIR' be A->B->C;
  !(a0:A) (a1:B).
      (\(p:A#B).
           (PAIR':A->B->C) ((FST:A#B->A) (p:A#B))
           ((SND:A#B->B) (p:A#B)))
      ((a0:A),(a1:B)) =
      (PAIR':A->B->C) (a0:A) (a1:B) [2] by REWRITE_TAC [FST; SND];
qed
  by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\p. (PAIR':A->B->C) (FST p) (SND p)")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Syntax operations.                                                        *)
(* ------------------------------------------------------------------------- *)

let is_pair = is_binary ",";;

let dest_pair = dest_binary ",";;

let mk_pair =
  let ptm = mk_const(",",[]) in
  fun (l,r) -> mk_comb(mk_comb(inst [type_of l,aty; type_of r,bty] ptm,l),r);;

(* ------------------------------------------------------------------------- *)
(* Extend basic rewrites; extend new_definition to allow paired varstructs.  *)
(* ------------------------------------------------------------------------- *)

extend_basic_rewrites [FST; SND; PAIR];;

(* ------------------------------------------------------------------------- *)
(* Extend definitions to paired varstructs with benignity checking.          *)
(* ------------------------------------------------------------------------- *)

let the_definitions = ref
 [SND_DEF; FST_DEF; COMMA_DEF; mk_pair_def; GEQ_DEF; GABS_DEF;
  LET_END_DEF; LET_DEF; one_DEF; I_DEF; o_DEF; COND_DEF; _FALSITY_;
  EXISTS_UNIQUE_DEF; NOT_DEF; F_DEF; OR_DEF; EXISTS_DEF; FORALL_DEF; IMP_DEF;
  AND_DEF; T_DEF];;

let new_definition =
  let depair =
    let rec depair gv arg =
      try let l,r = dest_pair arg in
          (depair (list_mk_icomb "FST" [gv]) l) @
          (depair (list_mk_icomb "SND" [gv]) r)
      with Failure _ -> [gv,arg] in
    fun arg -> let gv = genvar(type_of arg) in
               gv,depair gv arg in
  fun tm ->
    let avs,def = strip_forall tm in
    try let th,th' = tryfind (fun th -> th,PART_MATCH I th def)
                             (!the_definitions) in
        ignore(PART_MATCH I th' (snd(strip_forall(concl th))));
        warn true "Benign redefinition"; GEN_ALL (GENL avs th')
    with Failure _ ->
        let l,r = dest_eq def in
        let fn,args = strip_comb l in
        let gargs,reps = (I F_F unions) (unzip(map depair args)) in
        let l' = list_mk_comb(fn,gargs) and r' = subst reps r in
        let th1 = new_definition (mk_eq(l',r')) in
        let slist = zip args gargs in
        let th2 = INST slist (SPEC_ALL th1) in
        let xreps = map (subst slist o fst) reps in
        let threps = map (SYM o PURE_REWRITE_CONV[FST; SND]) xreps in
        let th3 = TRANS th2 (SYM(SUBS_CONV threps r)) in
        let th4 = GEN_ALL (GENL avs th3) in
        the_definitions := th4::(!the_definitions); th4;;

(* ------------------------------------------------------------------------- *)
(* A few more useful definitions.                                            *)
(* ------------------------------------------------------------------------- *)

let CURRY_DEF = new_definition
 `CURRY(f:A#B->C) x y = f(x,y)`;;

let UNCURRY_DEF = new_definition
 `!f x y. UNCURRY(f:A->B->C)(x,y) = f x y`;;

let PASSOC_DEF = new_definition
 `!f x y z. PASSOC (f:(A#B)#C->D) (x,y,z) = f ((x,y),z)`;;

(* ------------------------------------------------------------------------- *)
(* Analog of ABS_CONV for generalized abstraction.                           *)
(* ------------------------------------------------------------------------- *)

let GABS_CONV conv tm =
  if is_abs tm then ABS_CONV conv tm else
  let gabs,bod = dest_comb tm in
  let f,qtm = dest_abs bod in
  let xs,bod = strip_forall qtm in
  AP_TERM gabs (ABS f (itlist MK_FORALL xs (RAND_CONV conv bod)));;

(* ------------------------------------------------------------------------- *)
(* General beta-conversion over linear pattern of nested constructors.       *)
(* ------------------------------------------------------------------------- *)

let GEN_BETA_CONV =
  let projection_cache = ref [] in
  let create_projections conname =
    try assoc conname (!projection_cache) with Failure _ ->
    let genty = get_const_type conname in
    let conty = fst(dest_type(repeat (snd o dest_fun_ty) genty)) in
    let _,_,rth = assoc conty (!inductive_type_store) in
    let sth = SPEC_ALL rth in
    let evs,bod = strip_exists(concl sth) in
    let cjs = conjuncts bod in
    let ourcj = find ((=)conname o fst o dest_const o fst o strip_comb o
                      rand o lhand o snd o strip_forall) cjs in
    let n = index ourcj cjs in
    let avs,eqn = strip_forall ourcj in
    let con',args = strip_comb(rand eqn) in
    let aargs,zargs = chop_list (length avs) args in
    let gargs = map (genvar o type_of) zargs in
    let gcon = genvar(itlist (mk_fun_ty o type_of) avs (type_of(rand eqn))) in
    let bth =
      INST [list_mk_abs(aargs @ gargs,list_mk_comb(gcon,avs)),con'] sth in
    let cth = el n (CONJUNCTS(ASSUME(snd(strip_exists(concl bth))))) in
    let dth = CONV_RULE (funpow (length avs) BINDER_CONV
      (RAND_CONV(BETAS_CONV))) cth in
    let eth = SIMPLE_EXISTS (rator(lhand(snd(strip_forall(concl dth))))) dth in
    let fth = PROVE_HYP bth (itlist SIMPLE_CHOOSE evs eth) in
    let zty = type_of (rand(snd(strip_forall(concl dth)))) in
    let mk_projector a =
      let ity = type_of a in
      let th = BETA_RULE(PINST [ity,zty] [list_mk_abs(avs,a),gcon] fth) in
      SYM(SPEC_ALL(SELECT_RULE th)) in
    let ths = map mk_projector avs in
    (projection_cache := (conname,ths)::(!projection_cache); ths) in
  let GEQ_CONV = REWR_CONV(GSYM GEQ_DEF)
  and DEGEQ_RULE = CONV_RULE(REWR_CONV GEQ_DEF) in
  let GABS_RULE =
    let pth = Miz3_inline.prove
     (`(?) P ==> P (GABS P)`,
      ("@binding:pair.ml:246:14:__miz3_local_9820:0", {miz|parameter P be ?5199->bool;
((?):(?5199->bool)->bool) (P:?5199->bool)
==> (P:?5199->bool) ((GABS:(?5199->bool)->?5199) (P:?5199->bool)) [1] by SIMP_TAC [GABS_DEF; SELECT_AX; ETA_AX];
|miz})) in
    MATCH_MP pth in
  let rec create_iterated_projections tm =
    if frees tm = [] then []
    else if is_var tm then [REFL tm] else
    let con,args = strip_comb tm in
    let prjths = create_projections (fst(dest_const con)) in
    let atm = rand(rand(concl(hd prjths))) in
    let instn = term_match [] atm tm in
    let arths = map (INSTANTIATE instn) prjths in
    let ths = map (fun arth ->
      let sths = create_iterated_projections (lhand(concl arth)) in
      map (CONV_RULE(RAND_CONV(SUBS_CONV[arth]))) sths) arths in
    unions' equals_thm ths in
  let GEN_BETA_CONV tm =
    try BETA_CONV tm with Failure _ ->
    let l,r = dest_comb tm in
    let vstr,bod = dest_gabs l in
    let instn = term_match [] vstr r in
    let prjs = create_iterated_projections vstr in
    let th1 = SUBS_CONV prjs bod in
    let bod' = rand(concl th1) in
    let gv = genvar(type_of vstr) in
    let pat = mk_abs(gv,subst[gv,vstr] bod') in
    let th2 = TRANS (BETA_CONV (mk_comb(pat,vstr))) (SYM th1) in
    let avs = fst(strip_forall(body(rand l))) in
    let th3 = GENL (fst(strip_forall(body(rand l)))) th2 in
    let efn = genvar(type_of pat) in
    let th4 = EXISTS(mk_exists(efn,subst[efn,pat] (concl th3)),pat) th3 in
    let th5 = CONV_RULE(funpow (length avs + 1) BINDER_CONV GEQ_CONV) th4 in
    let th6 = CONV_RULE BETA_CONV (GABS_RULE th5) in
    INSTANTIATE instn (DEGEQ_RULE (SPEC_ALL th6)) in
  GEN_BETA_CONV;;

(* ------------------------------------------------------------------------- *)
(* Add this to the basic "rewrites" and pairs to the inductive type store.   *)
(* ------------------------------------------------------------------------- *)

extend_basic_convs("GEN_BETA_CONV",(`GABS (\a. b) c`,GEN_BETA_CONV));;

inductive_type_store :=
 ("prod",(1,pair_INDUCT,pair_RECURSION))::(!inductive_type_store);;

(* ------------------------------------------------------------------------- *)
(* Convenient rules to eliminate binders over pairs.                         *)
(* ------------------------------------------------------------------------- *)

let FORALL_PAIR_THM = Miz3_inline.prove
 (`!P:A#B->bool. (!p. P p) <=> (!p1 p2. P(p1,p2))`,
  ("@binding:pair.ml:295:4:FORALL_PAIR_THM:0", {miz|!(P:A#B->bool).
    (!(p:A#B). (P:A#B->bool) (p:A#B)) =
    (!(p1:A) (p2:B). (P:A#B->bool) ((p1:A),(p2:B))) [1] by MESON_TAC [PAIR];
|miz}));;

let EXISTS_PAIR_THM = Miz3_inline.prove
 (`!P:A#B->bool. (?p. P p) <=> ?p1 p2. P(p1,p2)`,
  ("@binding:pair.ml:299:4:EXISTS_PAIR_THM:0", {miz|!(P:A#B->bool).
    (?(p:A#B). (P:A#B->bool) (p:A#B)) =
    (?(p1:A) (p2:B). (P:A#B->bool) ((p1:A),(p2:B))) [1] by MESON_TAC [PAIR];
|miz}));;

let LAMBDA_PAIR_THM = Miz3_inline.prove
 (`!t:A#B->C. (\p. t p) = (\(x,y). t(x,y))`,
  ("@binding:pair.ml:303:4:LAMBDA_PAIR_THM:0", {miz|!(t:A#B->C).
    (\(p:A#B). (t:A#B->C) (p:A#B)) =
    (\((x:A),(y:B)). (t:A#B->C) ((x:A),(y:B))) [1] by REWRITE_TAC [FORALL_PAIR_THM; FUN_EQ_THM];
|miz}));;

let LAMBDA_PAIR = Miz3_inline.prove
 (`!f:A->B->C. (\(x,y). f x y) = (\p. f (FST p) (SND p))`,
  ("@binding:pair.ml:307:4:LAMBDA_PAIR:0", {miz|!(f:A->B->C).
    (\((x:A),(y:B)). (f:A->B->C) (x:A) (y:B)) =
    (\(p:A#B).
         (f:A->B->C) ((FST:A#B->A) (p:A#B)) ((SND:A#B->B) (p:A#B))) [1] by REWRITE_TAC [LAMBDA_PAIR_THM];
|miz}));;

let LAMBDA_TRIPLE_THM = Miz3_inline.prove
 (`!f:A#B#C->D. (\t. f t) = (\(x,y,z). f(x,y,z))`,
  ("@binding:pair.ml:311:4:LAMBDA_TRIPLE_THM:0", {miz|!(f:A#B#C->D).
    (\(t:A#B#C). (f:A#B#C->D) (t:A#B#C)) =
    (\((x:A),(y:B),(z:C)). (f:A#B#C->D) ((x:A),(y:B),(z:C))) [1] by REWRITE_TAC [FORALL_PAIR_THM; FUN_EQ_THM];
|miz}));;

let LAMBDA_TRIPLE = Miz3_inline.prove
 (`!f:A->B->C->D.
   (\(x,y,z). f x y z) = (\t. f (FST t) (FST(SND t)) (SND(SND t)))`,
  ("@binding:pair.ml:315:4:LAMBDA_TRIPLE:0", {miz|!(f:A->B->C->D).
    (\((x:A),(y:B),(z:C)). (f:A->B->C->D) (x:A) (y:B) (z:C)) =
    (\(t:A#B#C).
         (f:A->B->C->D) ((FST:A#B#C->A) (t:A#B#C))
         ((FST:B#C->B) ((SND:A#B#C->B#C) (t:A#B#C)))
         ((SND:B#C->C) ((SND:A#B#C->B#C) (t:A#B#C)))) [1] by REWRITE_TAC [LAMBDA_TRIPLE_THM];
|miz}));;

let PAIRED_ETA_THM = Miz3_inline.prove
 (`(!f:A#B->C. (\(x,y). f (x,y)) = f) /\
   (!f:A#B#C->D. (\(x,y,z). f (x,y,z)) = f) /\
   (!f:A#B#C#D->E. (\(w,x,y,z). f (w,x,y,z)) = f)`,
  ("@binding:pair.ml:320:4:PAIRED_ETA_THM:0", {miz|(!(f:A#B->C). (\((x:A),(y:B)). (f:A#B->C) ((x:A),(y:B))) = (f:A#B->C)) /\
(!(f:A#B#C->D).
     (\((x:A),(y:B),(z:C)). (f:A#B#C->D) ((x:A),(y:B),(z:C))) =
     (f:A#B#C->D)) /\
(!(f:A#B#C#D->E).
     (\((w:A),(x:B),(y:C),(z:D)).
          (f:A#B#C#D->E) ((w:A),(x:B),(y:C),(z:D))) =
     (f:A#B#C#D->E)) [1]
proof
  !(f:A#B->C). (\((x:A),(y:B)). (f:A#B->C) ((x:A),(y:B))) = (f:A#B->C) [2]
  proof
    let f be A#B->C;
  qed by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
  !(f:A#B#C->D).
      (\((x:A),(y:B),(z:C)). (f:A#B#C->D) ((x:A),(y:B),(z:C))) =
      (f:A#B#C->D) [3]
  proof
    let f be A#B#C->D;
  qed by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
  !(f:A#B#C#D->E).
      (\((w:A),(x:B),(y:C),(z:D)).
           (f:A#B#C#D->E) ((w:A),(x:B),(y:C),(z:D))) =
      (f:A#B#C#D->E) [4]
  proof
    let f be A#B#C#D->E;
  qed by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,3,4;
|miz}));;

let FORALL_UNCURRY = Miz3_inline.prove
 (`!P. (!f:A->B->C. P f) <=> (!f. P (\a b. f(a,b)))`,
  ("@binding:pair.ml:326:4:FORALL_UNCURRY:0", {miz|!(P:(A->B->C)->bool).
    (!(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C)) =
    (!(f:A#B->C).
         (P:(A->B->C)->bool) (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B)))) [1]
proof
  let P be (A->B->C)->bool;
  (!(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C))
  ==> (!(f:A#B->C).
           (P:(A->B->C)->bool) (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B)))) [2]
    by SIMP_TAC [];
  (!(f:A#B->C).
       (P:(A->B->C)->bool) (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B))))
  ==> (!(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C)) [3]
  proof
    assume !(f:A#B->C).
               (P:(A->B->C)->bool)
               (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B))) [4];
    let f be A->B->C;
    (P:(A->B->C)->bool)
    (\(a:A) (b:B).
         (\((a':A),(b':B)). (f:A->B->C) (a':A) (b':B)) ((a:A),(b:B)))
    ==> (P:(A->B->C)->bool) (f:A->B->C) [5]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [ETA_AX]),4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "\\(a,b). (f:A->B->C) a b")))),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let EXISTS_UNCURRY = Miz3_inline.prove
 (`!P. (?f:A->B->C. P f) <=> (?f. P (\a b. f(a,b)))`,
  ("@binding:pair.ml:332:4:EXISTS_UNCURRY:0", {miz|!(P:(A->B->C)->bool).
    (?(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C)) =
    (?(f:A#B->C).
         (P:(A->B->C)->bool) (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B)))) [1]
proof
  !(P:(A->B->C)->bool).
      ~(!(f:A->B->C). ~(P:(A->B->C)->bool) (f:A->B->C)) =
      ~(!(f:A#B->C).
            ~(P:(A->B->C)->bool)
             (\(a:A) (b:B). (f:A#B->C) ((a:A),(b:B)))) [2]
    by REWRITE_TAC [FORALL_UNCURRY];
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MESON [] (parse_term "(?x. P x) <=> ~(!x. ~P x)")]),2;
|miz}));;

let EXISTS_CURRY = Miz3_inline.prove
 (`!P:(A#B->C)->bool. (?f. P f) <=> (?f. P (\(a,b). f a b))`,
  ("@binding:pair.ml:337:4:EXISTS_CURRY:0", {miz|!(P:(A#B->C)->bool).
    (?(f:A#B->C). (P:(A#B->C)->bool) (f:A#B->C)) =
    (?(f:A->B->C).
         (P:(A#B->C)->bool) (\((a:A),(b:B)). (f:A->B->C) (a:A) (b:B))) [1] by REWRITE_TAC [EXISTS_UNCURRY; PAIRED_ETA_THM];
|miz}));;

let FORALL_CURRY = Miz3_inline.prove
 (`!P:(A#B->C)->bool. (!f. P f) <=> (!f. P (\(a,b). f a b))`,
  ("@binding:pair.ml:341:4:FORALL_CURRY:0", {miz|!(P:(A#B->C)->bool).
    (!(f:A#B->C). (P:(A#B->C)->bool) (f:A#B->C)) =
    (!(f:A->B->C).
         (P:(A#B->C)->bool) (\((a:A),(b:B)). (f:A->B->C) (a:A) (b:B))) [1] by REWRITE_TAC [FORALL_UNCURRY; PAIRED_ETA_THM];
|miz}));;

let FORALL_UNPAIR_THM = Miz3_inline.prove
 (`!P:A->B->bool. (!x y. P x y) <=> !z. P (FST z) (SND z)`,
  ("@binding:pair.ml:345:4:FORALL_UNPAIR_THM:0", {miz|!(P:A->B->bool).
    (!(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) =
    (!(z:A#B).
         (P:A->B->bool) ((FST:A#B->A) (z:A#B)) ((SND:A#B->B) (z:A#B))) [1] by REWRITE_TAC [FORALL_PAIR_THM; FST; SND];
|miz}));;

let EXISTS_UNPAIR_THM = Miz3_inline.prove
 (`!P:A->B->bool. (?x y. P x y) <=> ?z. P (FST z) (SND z)`,
  ("@binding:pair.ml:349:4:EXISTS_UNPAIR_THM:0", {miz|!(P:A->B->bool).
    (?(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) =
    (?(z:A#B).
         (P:A->B->bool) ((FST:A#B->A) (z:A#B)) ((SND:A#B->B) (z:A#B))) [1] by REWRITE_TAC [EXISTS_PAIR_THM; FST; SND];
|miz}));;

let FORALL_PAIR_FUN_THM = Miz3_inline.prove
 (`!P. (!f:A->B#C. P f) <=> (!g h. P(\a. g a,h a))`,
  ("@binding:pair.ml:353:4:FORALL_PAIR_FUN_THM:0", {miz|!(P:(A->B#C)->bool).
    (!(f:A->B#C). (P:(A->B#C)->bool) (f:A->B#C)) =
    (!(g:A->B) (h:A->C).
         (P:(A->B#C)->bool) (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A))) [1]
proof
  let P be (A->B#C)->bool;
  (!(f:A->B#C). (P:(A->B#C)->bool) (f:A->B#C))
  ==> (!(g:A->B) (h:A->C).
           (P:(A->B#C)->bool) (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A))) [2]
  proof
    assume !(f:A->B#C). (P:(A->B#C)->bool) (f:A->B#C) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  (!(g:A->B) (h:A->C).
       (P:(A->B#C)->bool) (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A)))
  ==> (!(f:A->B#C). (P:(A->B#C)->bool) (f:A->B#C)) [4]
  proof
    assume !(g:A->B) (h:A->C).
               (P:(A->B#C)->bool)
               (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A)) [5];
    let f be A->B#C;
    (P:(A->B#C)->bool)
    (\(x:A).
         (FST:B#C->B) ((f:A->B#C) (x:A)),
         (SND:B#C->C) ((f:A->B#C) (x:A))) [6]
      by MIZ3_HOL_CONTEXT [""] (PURE_ASM_REWRITE_TAC []),5;
    (P:(A->B#C)->bool) (\(x:A). (f:A->B#C) (x:A)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC BINDER_CONV [GSYM PAIR]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX]),5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,4;
|miz}));;

let EXISTS_PAIR_FUN_THM = Miz3_inline.prove
 (`!P. (?f:A->B#C. P f) <=> (?g h. P(\a. g a,h a))`,
  ("@binding:pair.ml:359:4:EXISTS_PAIR_FUN_THM:0", {miz|!(P:(A->B#C)->bool).
    (?(f:A->B#C). (P:(A->B#C)->bool) (f:A->B#C)) =
    (?(g:A->B) (h:A->C).
         (P:(A->B#C)->bool) (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A))) [1]
proof
  !(P:(A->B#C)->bool).
      ~(!(f:A->B#C). ~(P:(A->B#C)->bool) (f:A->B#C)) =
      ~(!(g:A->B) (h:A->C).
            ~(P:(A->B#C)->bool) (\(a:A). (g:A->B) (a:A),(h:A->C) (a:A))) [2]
    by REWRITE_TAC [FORALL_PAIR_FUN_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MESON [] (parse_term "(?x. P x) <=> ~(!x. ~P x)")]),2;
|miz}));;

let FORALL_UNPAIR_FUN_THM = Miz3_inline.prove
 (`!P:(A->B)->(A->C)->bool. (!f g. P f g) <=> (!h. P (FST o h) (SND o h))`,
  ("@binding:pair.ml:364:4:FORALL_UNPAIR_FUN_THM:0", {miz|!(P:(A->B)->(A->C)->bool).
    (!(f:A->B) (g:A->C). (P:(A->B)->(A->C)->bool) (f:A->B) (g:A->C)) =
    (!(h:A->B#C).
         (P:(A->B)->(A->C)->bool) ((FST:B#C->B) o (h:A->B#C))
         ((SND:B#C->C) o (h:A->B#C))) [1] by REWRITE_TAC [FORALL_PAIR_FUN_THM; o_DEF; ETA_AX];
|miz}));;

let EXISTS_UNPAIR_FUN_THM = Miz3_inline.prove
 (`!P:(A->B)->(A->C)->bool. (?f g. P f g) <=> (?h. P (FST o h) (SND o h))`,
  ("@binding:pair.ml:368:4:EXISTS_UNPAIR_FUN_THM:0", {miz|!(P:(A->B)->(A->C)->bool).
    (?(f:A->B) (g:A->C). (P:(A->B)->(A->C)->bool) (f:A->B) (g:A->C)) =
    (?(h:A->B#C).
         (P:(A->B)->(A->C)->bool) ((FST:B#C->B) o (h:A->B#C))
         ((SND:B#C->C) o (h:A->B#C))) [1] by REWRITE_TAC [EXISTS_PAIR_FUN_THM; o_DEF; ETA_AX];
|miz}));;

let EXISTS_SWAP_FUN_THM = Miz3_inline.prove
 (`!P:(A->B->C)->bool. (?f. P f) <=> (?f. P (\a b. f b a))`,
  ("@binding:pair.ml:372:4:EXISTS_SWAP_FUN_THM:0", {miz|!(P:(A->B->C)->bool).
    (?(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C)) =
    (?(f:B->A->C).
         (P:(A->B->C)->bool) (\(a:A) (b:B). (f:B->A->C) (b:B) (a:A))) [1]
proof
  let P be (A->B->C)->bool;
  !(f:A->B->C).
      (P:(A->B->C)->bool) (f:A->B->C)
      ==> (?(f':B->A->C).
               (P:(A->B->C)->bool)
               (\(a:A) (b:B). (f':B->A->C) (b:B) (a:A))) [2]
  proof
    let f be A->B->C;
    assume (P:(A->B->C)->bool) (f:A->B->C) [3];
    (P:(A->B->C)->bool)
    (\(a:A) (b:B).
         (\(b':B) (a':A). (f:A->B->C) (a':A) (b':B)) (b:B) (a:A)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ETA_AX]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\b a. (f:A->B->C) a b")),3,4;
  (?(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C))
  ==> (?(f:B->A->C).
           (P:(A->B->C)->bool) (\(a:A) (b:B). (f:B->A->C) (b:B) (a:A))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f:A->B->C"))),2;
  !(f:B->A->C).
      (P:(A->B->C)->bool) (\(a:A) (b:B). (f:B->A->C) (b:B) (a:A))
      ==> (?(f':A->B->C). (P:(A->B->C)->bool) (f':A->B->C)) [6]
  proof
    let f be B->A->C;
    assume (P:(A->B->C)->bool) (\(a:A) (b:B). (f:B->A->C) (b:B) (a:A)) [7];
    (P:(A->B->C)->bool) (\(b:A) (a:B). (f:B->A->C) (a:B) (b:A)) [8]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ETA_AX]),7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\b a. (f:B->A->C) a b")),7,8;
  (?(f:B->A->C).
       (P:(A->B->C)->bool) (\(a:A) (b:B). (f:B->A->C) (b:B) (a:A)))
  ==> (?(f:A->B->C). (P:(A->B->C)->bool) (f:A->B->C)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f:B->A->C"))),6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),5,9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Related theorems for explicitly paired quantifiers.                       *)
(* ------------------------------------------------------------------------- *)

let FORALL_PAIRED_THM = Miz3_inline.prove
 (`!P:A->B->bool. (!(x,y). P x y) <=> (!x y. P x y)`,
  ("@binding:pair.ml:385:4:FORALL_PAIRED_THM:0", {miz|!(P:A->B->bool).
    (!((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
    (!(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) [1]
proof
  let P be A->B->bool;
  (\(P':A#B->bool). (P':A#B->bool) = (\(x:A#B). (T:bool)))
  (\((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
  (!(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) [2]
    by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RATOR_CONV) [FORALL_DEF]),2;
|miz}));;

let EXISTS_PAIRED_THM = Miz3_inline.prove
 (`!P:A->B->bool. (?(x,y). P x y) <=> (?x y. P x y)`,
  ("@binding:pair.ml:390:4:EXISTS_PAIRED_THM:0", {miz|!(P:A->B->bool).
    (?((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
    (?(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) [1]
proof
  let P be A->B->bool;
  ~(?((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
  ~(?(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) [2]
    by REWRITE_TAC [REWRITE_RULE [ETA_AX] NOT_EXISTS_THM; FORALL_PAIR_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p <=> ~q) ==> (p <=> q)"))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Likewise for tripled quantifiers (could continue with the same proof).    *)
(* ------------------------------------------------------------------------- *)

let FORALL_TRIPLED_THM = Miz3_inline.prove
 (`!P:A->B->C->bool. (!(x,y,z). P x y z) <=> (!x y z. P x y z)`,
  ("@binding:pair.ml:399:4:FORALL_TRIPLED_THM:0", {miz|!(P:A->B->C->bool).
    (!((x:A),(y:B),(z:C)). (P:A->B->C->bool) (x:A) (y:B) (z:C)) =
    (!(x:A) (y:B) (z:C). (P:A->B->C->bool) (x:A) (y:B) (z:C)) [1]
proof
  let P be A->B->C->bool;
  (\(P':A#B#C->bool). (P':A#B#C->bool) = (\(x:A#B#C). (T:bool)))
  (\((x:A),(y:B),(z:C)). (P:A->B->C->bool) (x:A) (y:B) (z:C)) =
  (!(x:A) (y:B) (z:C). (P:A->B->C->bool) (x:A) (y:B) (z:C)) [2]
    by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RATOR_CONV) [FORALL_DEF]),2;
|miz}));;

let EXISTS_TRIPLED_THM = Miz3_inline.prove
 (`!P:A->B->C->bool. (?(x,y,z). P x y z) <=> (?x y z. P x y z)`,
  ("@binding:pair.ml:404:4:EXISTS_TRIPLED_THM:0", {miz|!(P:A->B->C->bool).
    (?((x:A),(y:B),(z:C)). (P:A->B->C->bool) (x:A) (y:B) (z:C)) =
    (?(x:A) (y:B) (z:C). (P:A->B->C->bool) (x:A) (y:B) (z:C)) [1]
proof
  let P be A->B->C->bool;
  ~(?((x:A),(y:B),(z:C)). (P:A->B->C->bool) (x:A) (y:B) (z:C)) =
  ~(?(x:A) (y:B) (z:C). (P:A->B->C->bool) (x:A) (y:B) (z:C)) [2]
    by REWRITE_TAC [REWRITE_RULE [ETA_AX] NOT_EXISTS_THM; FORALL_PAIR_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(~p <=> ~q) ==> (p <=> q)"))),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Similar theorems for the choice operator.                                 *)
(* ------------------------------------------------------------------------- *)

let CHOICE_UNPAIR_THM = Miz3_inline.prove
 (`!P. (@(x:A,y:B). P x y) = (@p. P (FST p) (SND p))`,
  ("@binding:pair.ml:413:4:CHOICE_UNPAIR_THM:0", {miz|!(P:A->B->bool).
    (@((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
    (@(p:A#B).
         (P:A->B->bool) ((FST:A#B->A) (p:A#B)) ((SND:A#B->B) (p:A#B))) [1] by REWRITE_TAC [LAMBDA_PAIR];
|miz}));;

let CHOICE_PAIRED_THM = Miz3_inline.prove
 (`!P Q. (?x:A y:B. P x y) /\ (!x y. P x y ==> Q(x,y)) ==> Q (@(x,y). P x y)`,
  ("@binding:pair.ml:417:4:CHOICE_PAIRED_THM:0", {miz|!(P:A->B->bool) (Q:A#B->bool).
    (?(x:A) (y:B). (P:A->B->bool) (x:A) (y:B)) /\
    (!(x:A) (y:B).
         (P:A->B->bool) (x:A) (y:B) ==> (Q:A#B->bool) ((x:A),(y:B)))
    ==> (Q:A#B->bool) (@((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) [1]
proof
  !(x0:A) (y0:B) (Q:A#B->bool) (P:A->B->bool).
      (!(x:A) (y:B).
           (P:A->B->bool) (x:A) (y:B) ==> (Q:A#B->bool) ((x:A),(y:B)))
      ==> (P:A->B->bool) (x0:A) (y0:B)
      ==> (Q:A#B->bool) (@((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) [2]
  proof
    let x0 be A;
    let y0 be B;
    let Q be A#B->bool;
    let P be A->B->bool;
    assume !(x:A) (y:B).
               (P:A->B->bool) (x:A) (y:B)
               ==> (Q:A#B->bool) ((x:A),(y:B)) [3];
    assume (P:A->B->bool) (x0:A) (y0:B) [4];
    (\((x:A),(y:B)). (P:A->B->bool) (x:A) (y:B)) =
    (\(p:A#B).
         (P:A->B->bool) ((FST:A#B->A) (p:A#B)) ((SND:A#B->B) (p:A#B))) [5]
      by MIZ3_HOL_CONTEXT ["P0"; "PQ"] (REWRITE_TAC [LAMBDA_PAIR_THM]),4,3;
    !(c:(A->B->bool)->A#B).
        (!(P':A->B->bool) (x:A#B).
             (P':A->B->bool) ((FST:A#B->A) (x:A#B))
             ((SND:A#B->B) (x:A#B))
             ==> (P':A->B->bool)
                 ((FST:A#B->A) ((c:(A->B->bool)->A#B) (P':A->B->bool)))
                 ((SND:A#B->B) ((c:(A->B->bool)->A#B) (P':A->B->bool))))
        ==> (Q:A#B->bool) ((c:(A->B->bool)->A#B) (P:A->B->bool)) [6]
    proof
      let c be (A->B->bool)->A#B;
      assume !(P:A->B->bool) (x:A#B).
                 (P:A->B->bool) ((FST:A#B->A) (x:A#B))
                 ((SND:A#B->B) (x:A#B))
                 ==> (P:A->B->bool)
                     ((FST:A#B->A)
                     ((c:(A->B->bool)->A#B) (P:A->B->bool)))
                     ((SND:A#B->B)
                     ((c:(A->B->bool)->A#B) (P:A->B->bool))) [7];
      ?(p1:A) (p2:B). (P:A->B->bool) (p1:A) (p2:B) [8]
        by MIZ3_HOL_CONTEXT ["P0"] (ASM_MESON_TAC []),4;
      ?(x:A#B).
          (P:A->B->bool) ((FST:A#B->A) (x:A#B)) ((SND:A#B->B) (x:A#B)) [9]
        by MIZ3_HOL_BRANCHES ["P0"] 1 (REWRITE_TAC [EXISTS_PAIR_THM]),4,8;
      (P:A->B->bool)
      ((FST:A#B->A) ((c:(A->B->bool)->A#B) (P:A->B->bool)))
      ((SND:A#B->B) ((c:(A->B->bool)->A#B) (P:A->B->bool))) [10]
        by MIZ3_HOL_BRANCHES ["P0"; "c"] 1 (REMOVE_THEN "c" MATCH_MP_TAC),4,7,9;
      (Q:A#B->bool)
      ((FST:A#B->A) ((c:(A->B->bool)->A#B) (P:A->B->bool)),
       (SND:A#B->B) ((c:(A->B->bool)->A#B) (P:A->B->bool))) [11]
        by MIZ3_HOL_BRANCHES ["P0"; "PQ"; "c"] 1 (REMOVE_THEN "PQ" MATCH_MP_TAC),4,3,7,10;
    qed
      by MIZ3_HOL_BRANCHES ["P0"; "PQ"; "c"] 1 (ONCE_REWRITE_TAC [GSYM PAIR]),4,3,7,11;
    !(_114205:(A->B->bool)->A#B).
        (!(P':A->B->bool) (x:A#B).
             (P':A->B->bool) ((FST:A#B->A) (x:A#B))
             ((SND:A#B->B) (x:A#B))
             ==> (P':A->B->bool)
                 ((FST:A#B->A)
                 ((_114205:(A->B->bool)->A#B) (P':A->B->bool)))
                 ((SND:A#B->B)
                 ((_114205:(A->B->bool)->A#B) (P':A->B->bool))))
        ==> (Q:A#B->bool) ((_114205:(A->B->bool)->A#B) (P:A->B->bool)) [12]
      by MIZ3_HOL_BRANCHES ["P0"; "PQ"] 1 (INTRO_TAC "![c]; c"),4,3,6;
    (Q:A#B->bool)
    (@(p:A#B).
         (P:A->B->bool) ((FST:A#B->A) (p:A#B)) ((SND:A#B->B) (p:A#B))) [13]
      by MIZ3_HOL_BRANCHES ["P0"; "PQ"] 1 (SELECT_ELIM_TAC),4,3,12;
  qed by MIZ3_HOL_BRANCHES ["P0"; "PQ"] 2 (SUBGOAL_THEN
  (parse_term "(\\ (x:A,y:B). P x y:bool) = (\\p. P (FST p) (SND p))")
  SUBST1_TAC),4,3,5,13;
qed by MIZ3_HOL_BRANCHES [] 1 (INTRO_TAC "!P Q; (@x0 y0. P0) PQ"),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expansion of a let-term.                                                  *)
(* ------------------------------------------------------------------------- *)

let let_CONV =
  let let1_CONV = REWR_CONV LET_DEF THENC GEN_BETA_CONV
  and lete_CONV = REWR_CONV LET_END_DEF in
  let rec EXPAND_BETAS_CONV tm =
    let tm' = rator tm in
    try let1_CONV tm with Failure _ ->
    let th1 = AP_THM (EXPAND_BETAS_CONV tm') (rand tm) in
    let th2 = GEN_BETA_CONV (rand(concl th1)) in
    TRANS th1 th2 in
  fun tm ->
    let ltm,pargs = strip_comb tm in
    if fst(dest_const ltm) <> "LET" || pargs = [] then failwith "let_CONV" else
    let abstm = hd pargs in
    let vs,bod = strip_gabs abstm in
    let es = tl pargs in
    let n = length es in
    if length vs <> n then failwith "let_CONV" else
    (EXPAND_BETAS_CONV THENC lete_CONV) tm;;

let (LET_TAC:tactic) =
  let is_trivlet tm =
    try let assigs,bod = dest_let tm in
        forall (uncurry (=)) assigs
    with Failure _ -> false
  and PROVE_DEPAIRING_EXISTS =
    let pth = prove
     (`((x,y) = a) <=> (x = FST a) /\ (y = SND a)`,
      MESON_TAC[PAIR; PAIR_EQ]) in
    let rewr1_CONV = GEN_REWRITE_CONV TOP_DEPTH_CONV [pth]
    and rewr2_RULE = GEN_REWRITE_RULE (LAND_CONV o DEPTH_CONV)
                      [TAUT `(x = x) <=> T`; TAUT `a /\ T <=> a`] in
    fun tm ->
      let th1 = rewr1_CONV tm in
      let tm1 = rand(concl th1) in
      let cjs = conjuncts tm1 in
      let vars = map lhand cjs in
      let th2 = EQ_MP (SYM th1) (ASSUME tm1) in
      let th3 = DISCH_ALL (itlist SIMPLE_EXISTS vars th2) in
      let th4 = INST (map (fun t -> rand t,lhand t) cjs) th3 in
      MP (rewr2_RULE th4) TRUTH in
  fun (asl,w as gl) ->
    let path = try find_path is_trivlet w
               with Failure _ -> find_path is_let w in
    let tm = follow_path path w in
    let assigs,bod = dest_let tm in
    let abbrevs =
      mapfilter (fun (x,y) -> if x = y then fail() else mk_eq(x,y)) assigs in
    let lvars = itlist (union o frees o lhs) abbrevs []
    and avoids = itlist (union o thm_frees o snd) asl (frees w) in
    let rename = vsubst (zip (variants avoids lvars) lvars) in
    let abbrevs' = map (fun eq -> let l,r = dest_eq eq in mk_eq(rename l,r))
                       abbrevs in
    let deprths = map PROVE_DEPAIRING_EXISTS abbrevs' in
    (MAP_EVERY (REPEAT_TCL CHOOSE_THEN
       (fun th -> let th' = SYM th in
                  SUBST_ALL_TAC th' THEN ASSUME_TAC th')) deprths THEN
     W(fun (asl',w') ->
        let tm' = follow_path path w' in
        CONV_TAC(PATH_CONV path (K(let_CONV tm'))))) gl;;

(* ------------------------------------------------------------------------- *)
(* Apply conversion "conv" to RHS of toplevel let-term                       *)
(* ------------------------------------------------------------------------- *)

let SUBLET_CONV conv =
  let rec largconv tm =
    match tm with
      Comb(Const("LET",_),_) -> REFL tm
    | Comb(l,r) -> (COMB2_CONV largconv conv) tm
    | _ -> failwith "SUBLET_CONV" in
  fun tm -> if is_let tm then largconv tm
            else failwith "SUBLET_CONV";;

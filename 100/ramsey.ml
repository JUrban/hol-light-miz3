(* ======================================================================== *)
(* Infinite Ramsey's theorem.                                               *)
(*                                                                          *)
(* Port to HOL Light of a HOL88 proof done on 9th May 1994                  *)
(* ======================================================================== *)

(* ------------------------------------------------------------------------- *)
(* HOL88 compatibility.                                                      *)
(* ------------------------------------------------------------------------- *)

let is_neg_imp tm =
  is_neg tm || is_imp tm;;

let dest_neg_imp tm =
  try dest_imp tm with Failure _ ->
  try (dest_neg tm,mk_const("F",[]))
  with Failure _ -> failwith "dest_neg_imp";;

(* ------------------------------------------------------------------------- *)
(* These get overwritten by the subgoal stuff.                               *)
(* ------------------------------------------------------------------------- *)

let PROVE = prove;;

let prove_thm((s:string),g,t) = prove(g,t);;

(* ------------------------------------------------------------------------- *)
(* The quantifier movement conversions.                                      *)
(* ------------------------------------------------------------------------- *)

let (CONV_OF_RCONV: conv -> conv) =
  let rec get_bv tm =
    if is_abs tm then bndvar tm
    else if is_comb tm then try get_bv (rand tm) with Failure _ -> get_bv (rator tm)
    else failwith "" in
  fun conv tm ->
  let v = get_bv tm in
  let th1 = conv tm in
  let th2 = ONCE_DEPTH_CONV (GEN_ALPHA_CONV v) (rhs(concl th1)) in
  TRANS th1 th2;;

let (CONV_OF_THM: thm -> conv) =
  CONV_OF_RCONV o REWR_CONV;;

let (X_FUN_EQ_CONV:term->conv) =
  fun v -> (REWR_CONV FUN_EQ_THM) THENC GEN_ALPHA_CONV v;;

let (FUN_EQ_CONV:conv) =
  fun tm ->
    let vars = frees tm in
    let op,[ty1;ty2] = dest_type(type_of (lhs tm)) in
    if op = "fun"
       then let varnm =
                if (is_vartype ty1) then "x" else
                   hd(explode(fst(dest_type ty1))) in
            let x = variant vars (mk_var(varnm,ty1)) in
            X_FUN_EQ_CONV x tm
       else failwith "FUN_EQ_CONV";;

let (SINGLE_DEPTH_CONV:conv->conv) =
  let rec SINGLE_DEPTH_CONV conv tm =
    try conv tm with Failure _ ->
    (SUB_CONV (SINGLE_DEPTH_CONV conv) THENC (TRY_CONV conv)) tm in
  SINGLE_DEPTH_CONV;;

let (SKOLEM_CONV:conv) =
  SINGLE_DEPTH_CONV (REWR_CONV SKOLEM_THM);;

let (X_SKOLEM_CONV:term->conv) =
  fun v -> SKOLEM_CONV THENC GEN_ALPHA_CONV v;;

let EXISTS_UNIQUE_CONV tm =
  let v = bndvar(rand tm) in
  let th1 = REWR_CONV EXISTS_UNIQUE_THM tm in
  let tm1 = rhs(concl th1) in
  let vars = frees tm1 in
  let v = variant vars v in
  let v' = variant (v::vars) v in
  let th2 =
   (LAND_CONV(GEN_ALPHA_CONV v) THENC
    RAND_CONV(BINDER_CONV(GEN_ALPHA_CONV v') THENC
              GEN_ALPHA_CONV v)) tm1 in
  TRANS th1 th2;;

let NOT_FORALL_CONV = CONV_OF_THM NOT_FORALL_THM;;

let NOT_EXISTS_CONV = CONV_OF_THM NOT_EXISTS_THM;;

let RIGHT_IMP_EXISTS_CONV = CONV_OF_THM RIGHT_IMP_EXISTS_THM;;

let FORALL_IMP_CONV = CONV_OF_RCONV
  (REWR_CONV TRIV_FORALL_IMP_THM ORELSEC
   REWR_CONV RIGHT_FORALL_IMP_THM ORELSEC
   REWR_CONV LEFT_FORALL_IMP_THM);;

let EXISTS_AND_CONV = CONV_OF_RCONV
  (REWR_CONV TRIV_EXISTS_AND_THM ORELSEC
   REWR_CONV LEFT_EXISTS_AND_THM ORELSEC
   REWR_CONV RIGHT_EXISTS_AND_THM);;

let LEFT_IMP_EXISTS_CONV = CONV_OF_THM LEFT_IMP_EXISTS_THM;;

let LEFT_AND_EXISTS_CONV tm =
  let v = bndvar(rand(rand(rator tm))) in
  (REWR_CONV LEFT_AND_EXISTS_THM THENC TRY_CONV (GEN_ALPHA_CONV v)) tm;;

let RIGHT_AND_EXISTS_CONV =
  CONV_OF_THM RIGHT_AND_EXISTS_THM;;

let AND_FORALL_CONV = CONV_OF_THM AND_FORALL_THM;;

(* ------------------------------------------------------------------------- *)
(* The slew of named tautologies.                                            *)
(* ------------------------------------------------------------------------- *)

let AND1_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:116:4:AND1_THM:0" {miz|forall t1 t2. t1 /\ t2 ==> t1 by TAUT;
|miz});;

let AND2_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:118:4:AND2_THM:0" {miz|forall t1 t2. t1 /\ t2 ==> t2 by TAUT;
|miz});;

let AND_IMP_INTRO = (Miz3_inline.theorem "@binding:100/ramsey.ml:120:4:AND_IMP_INTRO:0" {miz|forall t1 t2 t3. t1 ==> t2 ==> (t3 <=> t1) /\ t2 ==> t3 by TAUT;
|miz});;

let AND_INTRO_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:122:4:AND_INTRO_THM:0" {miz|forall t1 t2. t1 ==> t2 ==> t1 /\ t2 by TAUT;
|miz});;

let BOOL_EQ_DISTINCT = (Miz3_inline.theorem "@binding:100/ramsey.ml:124:4:BOOL_EQ_DISTINCT:0" {miz|~(true <=> false) /\ ~(false <=> true) by TAUT;
|miz});;

let EQ_EXPAND = (Miz3_inline.theorem "@binding:100/ramsey.ml:126:4:EQ_EXPAND:0" {miz|forall t1 t2. (t1 <=> t2) <=> t1 /\ t2 \/ ~t1 /\ ~t2 by TAUT;
|miz});;

let EQ_IMP_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:128:4:EQ_IMP_THM:0" {miz|forall t1 t2. (t1 <=> t2) <=> (t1 ==> t2) /\ (t2 ==> t1) by TAUT;
|miz});;

let FALSITY = (Miz3_inline.theorem "@binding:100/ramsey.ml:130:4:FALSITY:0" {miz|forall t. false ==> t by TAUT;
|miz});;

let F_IMP = (Miz3_inline.theorem "@binding:100/ramsey.ml:132:4:F_IMP:0" {miz|forall t. ~t ==> t ==> false by TAUT;
|miz});;

let IMP_DISJ_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:134:4:IMP_DISJ_THM:0" {miz|forall t1 t2. t1 ==> t2 <=> ~t1 \/ t2 by TAUT;
|miz});;

let IMP_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:136:4:IMP_F:0" {miz|forall t. (t ==> false) ==> ~t by TAUT;
|miz});;

let IMP_F_EQ_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:138:4:IMP_F_EQ_F:0" {miz|forall t. t ==> false <=> t <=> false by TAUT;
|miz});;

let LEFT_AND_OVER_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:140:4:LEFT_AND_OVER_OR:0" {miz|forall t1 t2 t3. t1 /\ (t2 \/ t3) <=> t1 /\ t2 \/ t1 /\ t3 by TAUT;
|miz});;

let LEFT_OR_OVER_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:143:4:LEFT_OR_OVER_AND:0" {miz|forall t1 t2 t3. t1 \/ t2 /\ t3 <=> (t1 \/ t2) /\ (t1 \/ t3) by TAUT;
|miz});;

let NOT_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:146:4:NOT_AND:0" {miz|parameter t be bool;
~(t /\ ~t) by TAUT;
|miz});;

let NOT_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:148:4:NOT_F:0" {miz|forall t. ~t ==> (t <=> false) by TAUT;
|miz});;

let OR_ELIM_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:150:4:OR_ELIM_THM:0" {miz|forall t t1 t2. t1 \/ t2 ==> (t1 ==> t) ==> (t2 ==> t) ==> t by TAUT;
|miz});;

let OR_IMP_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:153:4:OR_IMP_THM:0" {miz|forall t1 t2. (t1 <=> t2 \/ t1) <=> t2 ==> t1 by TAUT;
|miz});;

let OR_INTRO_THM1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:155:4:OR_INTRO_THM1:0" {miz|forall t1 t2. t1 ==> t1 \/ t2 by TAUT;
|miz});;

let OR_INTRO_THM2 = (Miz3_inline.theorem "@binding:100/ramsey.ml:157:4:OR_INTRO_THM2:0" {miz|forall t1 t2. t2 ==> t1 \/ t2 by TAUT;
|miz});;

let RIGHT_AND_OVER_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:159:4:RIGHT_AND_OVER_OR:0" {miz|forall t1 t2 t3. (t2 \/ t3) /\ t1 <=> t2 /\ t1 \/ t3 /\ t1 by TAUT;
|miz});;

let RIGHT_OR_OVER_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:162:4:RIGHT_OR_OVER_AND:0" {miz|forall t1 t2 t3. t2 /\ t3 \/ t1 <=> (t2 \/ t1) /\ (t3 \/ t1) by TAUT;
|miz});;

(* ------------------------------------------------------------------------- *)
(* This is an overwrite -- is there any point in what I have?                *)
(* ------------------------------------------------------------------------- *)

let is_type = can get_type_arity;;

(* ------------------------------------------------------------------------- *)
(* I suppose this is also useful.                                            *)
(* ------------------------------------------------------------------------- *)

let is_constant = can get_const_type;;

(* ------------------------------------------------------------------------- *)
(* Misc.                                                                     *)
(* ------------------------------------------------------------------------- *)

let null l = l = [];;

(* ------------------------------------------------------------------------- *)
(* Syntax.                                                                   *)
(* ------------------------------------------------------------------------- *)

let type_tyvars = type_vars_in_term o curry mk_var "x";;

let find_match u =
  let rec find_mt t =
    try term_match [] u t with Failure _ ->
    try find_mt(rator t) with Failure _ ->
    try find_mt(rand  t) with Failure _ ->
    try find_mt(snd(dest_abs t))
    with Failure _ -> failwith "find_match" in
  fun t -> let _,tmin,tyin = find_mt t in
           tmin,tyin;;

let rec mk_primed_var(name,ty) =
  if can get_const_type name then mk_primed_var(name^"'",ty)
  else mk_var(name,ty);;

let subst_occs =
  let rec subst_occs slist tm =
    let applic,noway = partition (fun (i,(t,x)) -> aconv tm x) slist in
    let sposs = map (fun (l,z) -> let l1,l2 = partition ((=) 1) l in
                                  (l1,z),(l2,z)) applic in
    let racts,rrest = unzip sposs in
    let acts = filter (fun t -> not (fst t = [])) racts in
    let trest = map (fun (n,t) -> (map (C (-) 1) n,t)) rrest in
    let urest = filter (fun t -> not (fst t = [])) trest in
    let tlist = urest @ noway in
      if acts = [] then
      if is_comb tm then
        let l,r = dest_comb tm in
        let l',s' = subst_occs tlist l in
        let r',s'' = subst_occs s' r in
        mk_comb(l',r'),s''
      else if is_abs tm then
        let bv,bod = dest_abs tm in
        let gv = genvar(type_of bv) in
        let nbod = vsubst[gv,bv] bod in
        let tm',s' = subst_occs tlist nbod in
        alpha bv (mk_abs(gv,tm')),s'
      else
        tm,tlist
    else
      let tm' = (fun (n,(t,x)) -> subst[t,x] tm) (hd acts) in
      tm',tlist in
  fun ilist slist tm -> fst(subst_occs (zip ilist slist) tm);;

(* ------------------------------------------------------------------------- *)
(* Note that the all-instantiating INST and INST_TYPE are not overwritten.   *)
(* ------------------------------------------------------------------------- *)

let INST_TY_TERM(substl,insttyl) th =
  let th' = INST substl (INST_TYPE insttyl th) in
  if hyp th' = hyp th then th'
  else failwith "INST_TY_TERM: Free term and/or type variables in hypotheses";;

(* ------------------------------------------------------------------------- *)
(* Conversions stuff.                                                        *)
(* ------------------------------------------------------------------------- *)

let RIGHT_CONV_RULE (conv:conv) th =
  TRANS th (conv(rhs(concl th)));;

(* ------------------------------------------------------------------------- *)
(* Derived rules.                                                            *)
(* ------------------------------------------------------------------------- *)

let NOT_EQ_SYM =
  let pth = GENL [`a:A`; `b:A`]
    (GEN_REWRITE_RULE I [GSYM CONTRAPOS_THM] (DISCH_ALL(SYM(ASSUME`a:A = b`))))
  and aty = `:A` in
  fun th -> try let l,r = dest_eq(dest_neg(concl th)) in
                MP (SPECL [r; l] (INST_TYPE [type_of l,aty] pth)) th
            with Failure _ -> failwith "NOT_EQ_SYM";;

let NOT_MP thi th =
  try MP thi th with Failure _ ->
  try let t = dest_neg (concl thi) in
      MP(MP (SPEC t F_IMP) thi) th
  with Failure _ -> failwith "NOT_MP";;

let FORALL_EQ x =
  let mkall = AP_TERM (mk_const("!",[type_of x,mk_vartype "A"])) in
  fun th -> try mkall (ABS x th)
            with Failure _ -> failwith "FORALL_EQ";;

let EXISTS_EQ x =
  let mkex = AP_TERM (mk_const("?",[type_of x,mk_vartype "A"])) in
  fun th -> try mkex (ABS x th)
            with Failure _ -> failwith "EXISTS_EQ";;

let SELECT_EQ x =
  let mksel = AP_TERM (mk_const("@",[type_of x,mk_vartype "A"])) in
  fun th -> try mksel (ABS x th)
            with Failure _ -> failwith "SELECT_EQ";;

let RIGHT_BETA th =
  try TRANS th (BETA_CONV(rhs(concl th)))
  with Failure _ -> failwith "RIGHT_BETA";;

let rec LIST_BETA_CONV tm =
  try let rat,rnd = dest_comb tm in
      RIGHT_BETA(AP_THM(LIST_BETA_CONV rat)rnd)
  with Failure _ -> REFL tm;;

let RIGHT_LIST_BETA th = TRANS th (LIST_BETA_CONV(snd(dest_eq(concl th))));;

let LIST_CONJ = end_itlist CONJ ;;

let rec CONJ_LIST n th =
  try if n=1 then [th] else (CONJUNCT1 th)::(CONJ_LIST (n-1) (CONJUNCT2 th))
  with Failure _ -> failwith "CONJ_LIST";;

let rec BODY_CONJUNCTS th =
  if is_forall(concl th) then
    BODY_CONJUNCTS (SPEC_ALL th) else
  if is_conj (concl th) then
      BODY_CONJUNCTS (CONJUNCT1 th) @ BODY_CONJUNCTS (CONJUNCT2 th)
  else [th];;

let rec IMP_CANON th =
    let w = concl th in
    if is_conj w then IMP_CANON (CONJUNCT1 th) @ IMP_CANON (CONJUNCT2 th)
    else if is_imp w then
        let ante,conc = dest_neg_imp w in
        if is_conj ante then
            let a,b = dest_conj ante in
            IMP_CANON
            (DISCH a (DISCH b (NOT_MP th (CONJ (ASSUME a) (ASSUME b)))))
        else if is_disj ante then
            let a,b = dest_disj ante in
            IMP_CANON (DISCH a (NOT_MP th (DISJ1 (ASSUME a) b))) @
            IMP_CANON (DISCH b (NOT_MP th (DISJ2 a (ASSUME b))))
        else if is_exists ante then
            let x,body = dest_exists ante in
            let x' = variant (thm_frees th) x in
            let body' = subst [x',x] body in
            IMP_CANON
            (DISCH body' (NOT_MP th (EXISTS (ante, x') (ASSUME body'))))
        else
        map (DISCH ante) (IMP_CANON (UNDISCH th))
    else if is_forall w then
        IMP_CANON (SPEC_ALL th)
    else [th];;

let LIST_MP  = rev_itlist (fun x y -> MP y x);;

let DISJ_IMP =
  let pth = TAUT`!t1 t2. t1 \/ t2 ==> ~t1 ==> t2` in
  fun th ->
    try let a,b = dest_disj(concl th) in MP (SPECL [a;b] pth) th
    with Failure _ -> failwith "DISJ_IMP";;

let IMP_ELIM =
  let pth = TAUT`!t1 t2. (t1 ==> t2) ==> ~t1 \/ t2` in
  fun th ->
    try let a,b = dest_imp(concl th) in MP (SPECL [a;b] pth) th
    with Failure _ -> failwith "IMP_ELIM";;

let DISJ_CASES_UNION dth ath bth =
    DISJ_CASES dth (DISJ1 ath (concl bth)) (DISJ2 (concl ath) bth);;

let MK_ABS qth =
  try let ov = bndvar(rand(concl qth)) in
      let bv,rth = SPEC_VAR qth in
      let sth = ABS bv rth in
      let cnv = ALPHA_CONV ov in
      CONV_RULE(BINOP_CONV cnv) sth
  with Failure _ -> failwith "MK_ABS";;

let HALF_MK_ABS th =
  try let th1 = MK_ABS th in
      CONV_RULE(LAND_CONV ETA_CONV) th1
  with Failure _ -> failwith "HALF_MK_ABS";;

let MK_EXISTS qth =
  try let ov = bndvar(rand(concl qth)) in
      let bv,rth = SPEC_VAR qth in
      let sth = EXISTS_EQ bv rth in
      let cnv = GEN_ALPHA_CONV ov in
      CONV_RULE(BINOP_CONV cnv) sth
  with Failure _ -> failwith "MK_EXISTS";;

let LIST_MK_EXISTS l th = itlist (fun x th -> MK_EXISTS(GEN x th)) l th;;

let IMP_CONJ th1 th2 =
  let A1,C1 = dest_imp (concl th1) and A2,C2 = dest_imp (concl th2) in
  let a1,a2 = CONJ_PAIR (ASSUME (mk_conj(A1,A2))) in
      DISCH (mk_conj(A1,A2)) (CONJ (MP th1 a1) (MP th2 a2));;

let EXISTS_IMP x =
  if not (is_var x) then failwith "EXISTS_IMP: first argument not a variable"
  else fun th ->
         try let ante,cncl = dest_imp(concl th) in
             let th1 = EXISTS (mk_exists(x,cncl),x) (UNDISCH th) in
             let asm = mk_exists(x,ante) in
             DISCH asm (CHOOSE (x,ASSUME asm) th1)
         with Failure _ -> failwith "EXISTS_IMP: variable free in assumptions";;


let CONJUNCTS_CONV (t1,t2) =
  let rec build_conj thl t =
    try let l,r = dest_conj t in
        CONJ (build_conj thl l) (build_conj thl r)
    with Failure _ -> find (fun th -> concl th = t) thl in
  try IMP_ANTISYM_RULE
     (DISCH t1 (build_conj (CONJUNCTS (ASSUME t1)) t2))
     (DISCH t2 (build_conj (CONJUNCTS (ASSUME t2)) t1))
  with Failure _ -> failwith "CONJUNCTS_CONV";;

let CONJ_SET_CONV l1 l2 =
  try CONJUNCTS_CONV (list_mk_conj l1, list_mk_conj l2)
  with Failure _ -> failwith "CONJ_SET_CONV";;

let FRONT_CONJ_CONV tml t =
 let rec remove x l =
    if hd l = x then tl l else (hd l)::(remove x (tl l)) in
 try CONJ_SET_CONV tml (t::(remove t tml))
 with Failure _ -> failwith "FRONT_CONJ_CONV";;

let CONJ_DISCH =
  let pth = TAUT`!t t1 t2. (t ==> (t1 <=> t2)) ==> (t /\ t1 <=> t /\ t2)` in
  fun t th ->
    try let t1,t2 = dest_eq(concl th) in
        MP (SPECL [t; t1; t2] pth) (DISCH t th)
    with Failure _ -> failwith "CONJ_DISCH";;

let rec CONJ_DISCHL l th =
  if l = [] then th else CONJ_DISCH (hd l) (CONJ_DISCHL (tl l) th);;

let rec GSPEC th =
  let wl,w = dest_thm th in
  if is_forall w then
      GSPEC (SPEC (genvar (type_of (fst (dest_forall w)))) th)
  else th;;

let ANTE_CONJ_CONV tm =
  try let (a1,a2),c = (dest_conj F_F I) (dest_imp tm) in
      let imp1 = MP (ASSUME tm) (CONJ (ASSUME a1) (ASSUME a2)) and
          imp2 = LIST_MP [CONJUNCT1 (ASSUME (mk_conj(a1,a2)));
                          CONJUNCT2 (ASSUME (mk_conj(a1,a2)))]
                         (ASSUME (mk_imp(a1,mk_imp(a2,c)))) in
      IMP_ANTISYM_RULE (DISCH_ALL (DISCH a1 (DISCH a2 imp1)))
                       (DISCH_ALL (DISCH (mk_conj(a1,a2)) imp2))
  with Failure _ -> failwith "ANTE_CONJ_CONV";;

let bool_EQ_CONV =
  let check = let boolty = `:bool` in check (fun tm -> type_of tm = boolty) in
  let clist = map (GEN `b:bool`)
                  (CONJUNCTS(SPEC `b:bool` EQ_CLAUSES)) in
  let tb = hd clist and bt = hd(tl clist) in
  let T = `T` and F = `F` in
  fun tm ->
    try let l,r = (I F_F check) (dest_eq tm) in
        if l = r then EQT_INTRO (REFL l) else
        if l = T then SPEC r tb else
        if r = T then SPEC l bt else fail()
    with Failure _ -> failwith "bool_EQ_CONV";;

let COND_CONV =
  let T = `T` and F = `F` and vt = genvar`:A` and vf = genvar `:A` in
  let gen = GENL [vt;vf] in
  let CT,CF = (gen F_F gen) (CONJ_PAIR (SPECL [vt;vf] COND_CLAUSES)) in
  fun tm ->
    let P,(u,v) = try dest_cond tm
                  with Failure _ -> failwith "COND_CONV: not a conditional" in
    let ty = type_of u in
    if (P=T) then SPEC v (SPEC u (INST_TYPE [ty,`:A`] CT)) else
    if (P=F) then SPEC v (SPEC u (INST_TYPE [ty,`:A`] CF)) else
    if (u=v) then SPEC u (SPEC P (INST_TYPE [ty,`:A`] COND_ID)) else
    if (aconv u v) then
       let cnd = AP_TERM (rator tm) (ALPHA v u) in
       let thm = SPEC u (SPEC P (INST_TYPE [ty,`:A`] COND_ID)) in
           TRANS cnd thm else
  failwith "COND_CONV: can't simplify conditional";;

let SUBST_MATCH eqth th =
 let tm_inst,ty_inst = find_match (lhs(concl eqth)) (concl th) in
 SUBS [INST tm_inst (INST_TYPE ty_inst eqth)] th;;

let SUBST thl pat th =
  let eqs,vs = unzip thl in
  let gvs = map (genvar o type_of) vs in
  let gpat = subst (zip gvs vs) pat in
  let ls,rs = unzip (map (dest_eq o concl) eqs) in
  let ths = map (ASSUME o mk_eq) (zip gvs rs) in
  let th1 = ASSUME gpat in
  let th2 = SUBS ths th1 in
  let th3 = itlist DISCH (map concl ths) (DISCH gpat th2) in
  let th4 = INST (zip ls gvs) th3 in
  MP (rev_itlist (C MP) eqs th4) th;;

(* let GSUBS = ...                                                           *)
(* let SUBS_OCCS = ...                                                       *)

(* A poor thing but mine own. The old ones use mk_thm and the commented
   out functions are bogus. *)

let SUBST_CONV thvars template tm =
  let thms,vars = unzip thvars in
  let gvs = map (genvar o type_of) vars in
  let gtemplate = subst (zip gvs vars) template in
  SUBST (zip thms gvs) (mk_eq(template,gtemplate)) (REFL tm);;

(* ------------------------------------------------------------------------- *)
(* Filtering rewrites.                                                       *)
(* ------------------------------------------------------------------------- *)

let FILTER_PURE_ASM_REWRITE_RULE f thl th =
    PURE_REWRITE_RULE ((map ASSUME (filter f (hyp th))) @ thl) th

and FILTER_ASM_REWRITE_RULE f thl th =
    REWRITE_RULE ((map ASSUME (filter f (hyp th))) @ thl) th

and FILTER_PURE_ONCE_ASM_REWRITE_RULE f thl th =
    PURE_ONCE_REWRITE_RULE ((map ASSUME (filter f (hyp th))) @ thl) th

and FILTER_ONCE_ASM_REWRITE_RULE f thl th =
    ONCE_REWRITE_RULE ((map ASSUME (filter f (hyp th))) @ thl) th;;

let (FILTER_PURE_ASM_REWRITE_TAC: (term->bool) -> thm list -> tactic) =
  fun f thl (asl,w) ->
    PURE_REWRITE_TAC (filter (f o concl) (map snd asl) @ thl) (asl,w)

and (FILTER_ASM_REWRITE_TAC: (term->bool) -> thm list -> tactic) =
  fun f thl (asl,w) ->
    REWRITE_TAC (filter (f o concl) (map snd asl) @ thl) (asl,w)

and (FILTER_PURE_ONCE_ASM_REWRITE_TAC: (term->bool) -> thm list -> tactic) =
  fun f thl (asl,w) ->
    PURE_ONCE_REWRITE_TAC (filter (f o concl) (map snd asl) @ thl) (asl,w)

and (FILTER_ONCE_ASM_REWRITE_TAC: (term->bool) -> thm list -> tactic) =
  fun f thl (asl,w) ->
    ONCE_REWRITE_TAC (filter (f o concl) (map snd asl) @ thl) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Tacticals.                                                                *)
(* ------------------------------------------------------------------------- *)

let (X_CASES_THENL: term list list -> thm_tactic list -> thm_tactic) =
  fun varsl ttacl ->
    end_itlist DISJ_CASES_THEN2
       (map (fun (vars,ttac) -> EVERY_TCL (map X_CHOOSE_THEN vars) ttac)
        (zip varsl ttacl));;

let (X_CASES_THEN: term list list -> thm_tactical) =
  fun varsl ttac ->
    end_itlist DISJ_CASES_THEN2
       (map (fun vars -> EVERY_TCL (map X_CHOOSE_THEN vars) ttac) varsl);;

let (CASES_THENL: thm_tactic list -> thm_tactic) =
  fun ttacl -> end_itlist DISJ_CASES_THEN2 (map (REPEAT_TCL CHOOSE_THEN) ttacl);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let (DISCARD_TAC: thm_tactic) =
  let truth = `T` in
  fun th (asl,w) ->
    if exists (aconv (concl th)) (truth::(map (concl o snd) asl))
    then ALL_TAC (asl,w)
    else failwith "DISCARD_TAC";;

let (CHECK_ASSUME_TAC: thm_tactic) =
  fun gth ->
    FIRST [CONTR_TAC gth;  ACCEPT_TAC gth;
           DISCARD_TAC gth; ASSUME_TAC gth];;

let (FILTER_GEN_TAC: term -> tactic) =
  fun tm (asl,w) ->
    if is_forall w && not (tm = fst(dest_forall w)) then
        GEN_TAC (asl,w)
    else failwith "FILTER_GEN_TAC";;

let (FILTER_DISCH_THEN: thm_tactic -> term -> tactic) =
  fun ttac tm (asl,w) ->
    if is_neg_imp w && not (free_in tm (fst(dest_neg_imp w))) then
      DISCH_THEN ttac (asl,w)
    else failwith "FILTER_DISCH_THEN";;

let FILTER_STRIP_THEN ttac tm =
  FIRST [FILTER_GEN_TAC tm; FILTER_DISCH_THEN ttac tm; CONJ_TAC];;

let FILTER_DISCH_TAC = FILTER_DISCH_THEN STRIP_ASSUME_TAC;;

let FILTER_STRIP_TAC = FILTER_STRIP_THEN STRIP_ASSUME_TAC;;

(* ------------------------------------------------------------------------- *)
(* Conversions for quantifier movement using proforma theorems.              *)
(* ------------------------------------------------------------------------- *)

(* let ....... *)

(* ------------------------------------------------------------------------- *)
(* Resolution stuff.                                                         *)
(* ------------------------------------------------------------------------- *)

let RES_CANON =
    let not_elim th =
      if is_neg (concl th) then true,(NOT_ELIM th) else (false,th) in
    let rec canon fl th =
       let w = concl th in
       if (is_conj w) then
          let (th1,th2) = CONJ_PAIR th in (canon fl th1) @ (canon fl th2) else
       if ((is_imp w) && not(is_neg w)) then
          let ante,conc = dest_neg_imp w in
          if (is_conj ante) then
             let a,b = dest_conj ante in
             let cth = NOT_MP th (CONJ (ASSUME a) (ASSUME b)) in
             let th1 = DISCH b cth and th2 = DISCH a cth in
                 (canon true (DISCH a th1)) @ (canon true (DISCH b th2)) else
          if (is_disj ante) then
             let a,b = dest_disj ante in
             let ath = DISJ1 (ASSUME a) b and bth = DISJ2 a (ASSUME b) in
             let th1 = DISCH a (NOT_MP th ath) and
                 th2 = DISCH b (NOT_MP th bth) in
                 (canon true th1) @ (canon true th2) else
          if (is_exists ante) then
             let v,body = dest_exists ante in
             let newv = variant (thm_frees th) v in
             let newa = subst [newv,v] body in
             let th1 = NOT_MP th (EXISTS (ante, newv) (ASSUME newa)) in
                 canon true (DISCH newa th1) else
             map (GEN_ALL o (DISCH ante)) (canon true (UNDISCH th)) else
       if (is_eq w && (type_of (rand w) = `:bool`)) then
          let (th1,th2) = EQ_IMP_RULE th in
          (if fl then [GEN_ALL th] else []) @ (canon true th1) @ (canon true th2) else
       if (is_forall w) then
           let vs,body = strip_forall w in
           let fvs = thm_frees th in
           let vfn = fun l -> variant (l @ fvs) in
           let nvs = itlist (fun v nv -> let v' = vfn nv v in (v'::nv)) vs [] in
               canon fl (SPECL nvs th) else
       if fl then [GEN_ALL th] else [] in
    fun th -> try let args = map (not_elim o SPEC_ALL) (CONJUNCTS (SPEC_ALL th)) in
                  let imps = flat (map (map GEN_ALL o (uncurry canon)) args) in
                  check (fun l -> l <> []) imps
              with Failure _ ->
                failwith "RES_CANON: no implication is derivable from input thm.";;

let IMP_RES_THEN,RES_THEN =
  let MATCH_MP impth =
      let sth = SPEC_ALL impth in
      let matchfn = (fun (a,b,c) -> b,c) o
                    term_match [] (fst(dest_neg_imp(concl sth))) in
         fun th -> NOT_MP (INST_TY_TERM (matchfn (concl th)) sth) th in
  let check st l = (if l = [] then failwith st else l) in
  let IMP_RES_THEN ttac impth =
      let ths = try RES_CANON impth with Failure _ -> failwith "IMP_RES_THEN: no implication" in
      ASSUM_LIST
       (fun asl ->
        let l = itlist (fun th -> (@) (mapfilter (MATCH_MP th) asl)) ths [] in
        let res = check "IMP_RES_THEN: no resolvents " l in
        let tacs = check "IMP_RES_THEN: no tactics" (mapfilter ttac res) in
        EVERY tacs) in
  let RES_THEN ttac (asl,g) =
      let asm = map snd asl in
      let ths = itlist (@) (mapfilter RES_CANON asm) [] in
      let imps = check "RES_THEN: no implication" ths in
      let l = itlist (fun th -> (@) (mapfilter (MATCH_MP th) asm)) imps [] in
      let res = check "RES_THEN: no resolvents " l in
      let tacs = check "RES_THEN: no tactics" (mapfilter ttac res) in
          EVERY tacs (asl,g) in
  IMP_RES_THEN,RES_THEN;;

let IMP_RES_TAC th g =
  try IMP_RES_THEN (REPEAT_GTCL IMP_RES_THEN STRIP_ASSUME_TAC) th g
  with Failure _ -> ALL_TAC g;;

let RES_TAC g =
  try RES_THEN (REPEAT_GTCL IMP_RES_THEN STRIP_ASSUME_TAC) g
  with Failure _ -> ALL_TAC g;;

(* ------------------------------------------------------------------------- *)
(* Stuff for handling type definitions.                                      *)
(* ------------------------------------------------------------------------- *)

let prove_rep_fn_one_one th =
  try let thm = CONJUNCT1 th in
      let A,R = (I F_F rator) (dest_comb(lhs(snd(dest_forall(concl thm))))) in
      let _,[aty;rty] = dest_type (type_of R) in
      let a = mk_primed_var("a",aty) in let a' = variant [a] a in
      let a_eq_a' = mk_eq(a,a') and
          Ra_eq_Ra' = mk_eq(mk_comb(R,a),mk_comb (R,a')) in
      let th1 = AP_TERM A (ASSUME Ra_eq_Ra') in
      let ga1 = genvar aty and ga2 = genvar aty in
      let th2 = SUBST [SPEC a thm,ga1;SPEC a' thm,ga2] (mk_eq(ga1,ga2)) th1 in
      let th3 = DISCH a_eq_a' (AP_TERM R (ASSUME a_eq_a')) in
          GEN a (GEN a' (IMP_ANTISYM_RULE (DISCH Ra_eq_Ra' th2) th3))
  with Failure _ -> failwith "prove_rep_fn_one_one";;

let prove_rep_fn_onto th =
  try let [th1;th2] = CONJUNCTS th in
      let r,eq = (I F_F rhs)(dest_forall(concl th2)) in
      let RE,ar = dest_comb(lhs eq) and
          sr = (mk_eq o (fun (x,y) -> y,x) o dest_eq) eq in
      let a = mk_primed_var ("a",type_of ar) in
      let sra = mk_eq(r,mk_comb(RE,a)) in
      let ex = mk_exists(a,sra) in
      let imp1 = EXISTS (ex,ar) (SYM(ASSUME eq)) in
      let v = genvar (type_of r) and
          A = rator ar and
          s' = AP_TERM RE (SPEC a th1) in
      let th = SUBST[SYM(ASSUME sra),v](mk_eq(mk_comb(RE,mk_comb(A,v)),v))s' in
      let imp2 = CHOOSE (a,ASSUME ex) th in
      let swap = IMP_ANTISYM_RULE (DISCH eq imp1) (DISCH ex imp2) in
          GEN r (TRANS (SPEC r th2) swap)
  with Failure _ -> failwith "prove_rep_fn_onto";;

let prove_abs_fn_onto th =
  try let [th1;th2] = CONJUNCTS th in
      let a,(A,R) = (I F_F ((I F_F rator)o dest_comb o lhs))
        (dest_forall(concl th1)) in
      let thm1 = EQT_ELIM(TRANS (SPEC (mk_comb (R,a)) th2)
                                (EQT_INTRO (AP_TERM R (SPEC a th1)))) in
      let thm2 = SYM(SPEC a th1) in
      let r,P = (I F_F (rator o lhs)) (dest_forall(concl th2)) in
      let ex = mk_exists(r,mk_conj(mk_eq(a,mk_comb(A,r)),mk_comb(P,r))) in
          GEN a (EXISTS(ex,mk_comb(R,a)) (CONJ thm2 thm1))
  with Failure _ -> failwith "prove_abs_fn_onto";;

let prove_abs_fn_one_one th =
  try let [th1;th2] = CONJUNCTS th in
      let r,P = (I F_F (rator o lhs)) (dest_forall(concl th2)) and
          A,R = (I F_F rator) (dest_comb(lhs(snd(dest_forall(concl th1))))) in
      let r' = variant [r] r in
      let as1 = ASSUME(mk_comb(P,r)) and as2 = ASSUME(mk_comb(P,r')) in
      let t1 = EQ_MP (SPEC r th2) as1 and t2 = EQ_MP (SPEC r' th2) as2 in
      let eq = (mk_eq(mk_comb(A,r),mk_comb(A,r'))) in
      let v1 = genvar(type_of r) and v2 = genvar(type_of r) in
      let i1 = DISCH eq
               (SUBST [t1,v1;t2,v2] (mk_eq(v1,v2)) (AP_TERM R (ASSUME eq))) and
          i2 = DISCH (mk_eq(r,r')) (AP_TERM A (ASSUME (mk_eq(r,r')))) in
      let thm = IMP_ANTISYM_RULE i1 i2 in
      let disch =  DISCH (mk_comb(P,r)) (DISCH (mk_comb(P,r')) thm) in
          GEN r (GEN r' disch)
  with Failure _ -> failwith "prove_abs_fn_one_one";;

(* ------------------------------------------------------------------------- *)
(* AC rewriting needs to be wrapped up as a special conversion.              *)
(* ------------------------------------------------------------------------- *)

let AC_CONV(assoc,sym) =
  let th1 = SPEC_ALL assoc
  and th2 = SPEC_ALL sym in
  let th3 = GEN_REWRITE_RULE (RAND_CONV o LAND_CONV) [th2] th1 in
  let th4 = SYM th1 in
  let th5 = GEN_REWRITE_RULE RAND_CONV [th4] th3 in
  EQT_INTRO o AC(end_itlist CONJ [th2; th4; th5]);;

let AC_RULE ths = EQT_ELIM o AC_CONV ths;;

(* ------------------------------------------------------------------------- *)
(* The order of picking conditionals is different!                           *)
(* ------------------------------------------------------------------------- *)

let (COND_CASES_TAC :tactic) =
    let is_good_cond tm =
      try not(is_const(fst(dest_cond tm)))
      with Failure _ -> false in
    fun (asl,w) ->
      let cond = find_term (fun tm -> is_good_cond tm && free_in tm w) w in
      let p,(t,u) = dest_cond cond in
      let inst = INST_TYPE [type_of t, `:A`] COND_CLAUSES in
      let (ct,cf) = CONJ_PAIR (SPEC u (SPEC t inst)) in
      DISJ_CASES_THEN2
         (fun th -> SUBST1_TAC (EQT_INTRO th) THEN
               SUBST1_TAC ct THEN ASSUME_TAC th)
         (fun th -> SUBST1_TAC (EQF_INTRO th) THEN
               SUBST1_TAC cf THEN ASSUME_TAC th)
         (SPEC p EXCLUDED_MIDDLE)
         (asl,w) ;;

(* ------------------------------------------------------------------------- *)
(* MATCH_MP_TAC allows universals on the right of implication.               *)
(* Here's a crude hack to allow it.                                          *)
(* ------------------------------------------------------------------------- *)

let MATCH_MP_TAC th =
  MATCH_MP_TAC th ORELSE
  MATCH_MP_TAC(PURE_REWRITE_RULE[RIGHT_IMP_FORALL_THM] th);;

(* ------------------------------------------------------------------------- *)
(* Various theorems have different names.                                    *)
(* ------------------------------------------------------------------------- *)

let ZERO_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:773:4:ZERO_LESS_EQ:0" {miz|forall n. 0 <= n by LE_0;
|miz});;

let LESS_EQ_MONO = (Miz3_inline.theorem "@binding:100/ramsey.ml:775:4:LESS_EQ_MONO:0" {miz|forall m n. SUC m <= SUC n <=> m <= n by LE_SUC;
|miz});;

let NOT_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:777:4:NOT_LESS:0" {miz|forall m n. ~(m < n) <=> n <= m by NOT_LT;
|miz});;

let LESS_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:779:4:LESS_0:0" {miz|forall n. 0 < SUC n by LT_0;
|miz});;

let LESS_EQ_REFL = (Miz3_inline.theorem "@binding:100/ramsey.ml:781:4:LESS_EQ_REFL:0" {miz|forall n. n <= n by LE_REFL;
|miz});;

let LESS_EQUAL_ANTISYM = (Miz3_inline.theorem "@binding:100/ramsey.ml:783:4:LESS_EQUAL_ANTISYM:0" {miz|forall m n. m <= n /\ n <= m ==> m = n by GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_ANTISYM)));
|miz});;

let NOT_LESS_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:785:4:NOT_LESS_0:0" {miz|forall m. ~(m < 0) by GEN_ALL (EQF_ELIM (SPEC_ALL (CONJUNCT1 LT)));
|miz});;

let LESS_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:787:4:LESS_TRANS:0" {miz|forall m n p. m < n /\ n < p ==> m < p by LT_TRANS;
|miz});;

let LESS_LEMMA1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:789:4:LESS_LEMMA1:0" {miz|forall m n. m < SUC n ==> m = n \/ m < n by GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL (CONJUNCT2 LT))));
|miz});;

let LESS_SUC_REFL = Miz3_inline.prove(`!n. n < SUC n`,("@binding:100/ramsey.ml:791:4:LESS_SUC_REFL:0", {miz|!(n:num). (n < SUC n) by REWRITE_TAC [LT];
|miz}));;

let FACT_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:793:4:FACT_LESS:0" {miz|forall n. 0 < FACT n by FACT_LT;
|miz});;

let LESS_EQ_SUC_REFL = Miz3_inline.prove(`!n. n <= SUC n`,("@binding:100/ramsey.ml:795:4:LESS_EQ_SUC_REFL:0", {miz|!(n:num). (n <= SUC n) by REWRITE_TAC [LE; LE_REFL];
|miz}));;

let LESS_EQ_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:797:4:LESS_EQ_ADD:0" {miz|forall m n. m <= m + n by LE_ADD;
|miz});;

let GREATER_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:799:4:GREATER_EQ:0" {miz|forall n m. m >= n <=> n <= m by GE;
|miz});;

let LESS_EQUAL_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:801:4:LESS_EQUAL_ADD:0" {miz|forall n m. m <= n ==> (exists d. n = m + d) by GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_EXISTS)));
|miz});;

let LESS_EQ_IMP_LESS_SUC = (Miz3_inline.theorem "@binding:100/ramsey.ml:803:4:LESS_EQ_IMP_LESS_SUC:0" {miz|forall m n. m <= n ==> m < SUC n by GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL LT_SUC_LE)));
|miz});;

let LESS_IMP_LESS_OR_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:805:4:LESS_IMP_LESS_OR_EQ:0" {miz|forall m n. m < n ==> m <= n by LT_IMP_LE;
|miz});;

let LESS_MONO_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:807:4:LESS_MONO_ADD:0" {miz|forall m n p. m < n ==> m + p < n + p by GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL LT_ADD_RCANCEL)));
|miz});;

let LESS_SUC = Miz3_inline.prove(`!m n. m < n ==> m < (SUC n)`,("@binding:100/ramsey.ml:809:4:LESS_SUC:0", {miz|!(m:num) (n:num). (m < n ==> m < SUC n) by MESON_TAC [LT];
|miz}));;

let LESS_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:811:4:LESS_CASES:0" {miz|forall m n. m < n \/ n <= m by LTE_CASES;
|miz});;

let LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:813:4:LESS_EQ:0" {miz|forall m n. m < n <=> SUC m <= n by GSYM LE_SUC_LT;
|miz});;

let LESS_OR_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:815:4:LESS_OR_EQ:0" {miz|forall m n. m <= n <=> m < n \/ m = n by LE_LT;
|miz});;

let LESS_ADD_1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:817:4:LESS_ADD_1:0" {miz|!n m. m < n ==> (?d. n = m + d + 1) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL (REWRITE_RULE [ADD1] LT_EXISTS)))));
|miz});;

let SUC_SUB1 = Miz3_inline.prove(`!m. SUC m - 1 = m`,
                     ("@binding:100/ramsey.ml:820:4:SUC_SUB1:0", {miz|!(m:num). (SUC m - 1 = m) by REWRITE_TAC [num_CONV (parse_term "1"); SUB_SUC; SUB_0];
|miz}));;

let LESS_MONO_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:823:4:LESS_MONO_EQ:0" {miz|forall m n. SUC m < SUC n <=> m < n by LT_SUC;
|miz});;

let LESS_ADD_SUC = Miz3_inline.prove (`!m n. m < m + SUC n`,
                          ("@binding:100/ramsey.ml:825:4:LESS_ADD_SUC:0", {miz|!(m:num) (n:num). (m < m + SUC n) by REWRITE_TAC [ADD_CLAUSES; LT_SUC_LE; LE_ADD];
|miz}));;

let LESS_REFL = (Miz3_inline.theorem "@binding:100/ramsey.ml:828:4:LESS_REFL:0" {miz|forall n. ~(n < n) by LT_REFL;
|miz});;

let INV_SUC_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:830:4:INV_SUC_EQ:0" {miz|forall m n. SUC m = SUC n <=> m = n by SUC_INJ;
|miz});;

let LESS_EQ_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:832:4:LESS_EQ_CASES:0" {miz|forall m n. m <= n \/ n <= m by LE_CASES;
|miz});;

let LESS_EQ_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:834:4:LESS_EQ_TRANS:0" {miz|forall m n p. m <= n /\ n <= p ==> m <= p by LE_TRANS;
|miz});;

let LESS_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:836:4:LESS_THM:0" {miz|forall m n. m < SUC n <=> m = n \/ m < n by CONJUNCT2 LT;
|miz});;

let GREATER = (Miz3_inline.theorem "@binding:100/ramsey.ml:838:4:GREATER:0" {miz|forall n m. m > n <=> n < m by GT;
|miz});;

let LESS_EQ_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:840:4:LESS_EQ_0:0" {miz|forall m. m <= 0 <=> m = 0 by CONJUNCT1 LE;
|miz});;

let OR_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:842:4:OR_LESS:0" {miz|forall m n. SUC m <= n ==> m < n by GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_SUC_LT)));
|miz});;

let SUB_EQUAL_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:844:4:SUB_EQUAL_0:0" {miz|forall n. n - n = 0 by SUB_REFL;
|miz});;

let SUB_MONO_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:846:4:SUB_MONO_EQ:0" {miz|forall m n. SUC m - SUC n = m - n by SUB_SUC;
|miz});;

let NOT_SUC_LESS_EQ = Miz3_inline.prove (`!n m. ~(SUC n <= m) <=> m <= n`,
                             ("@binding:100/ramsey.ml:848:4:NOT_SUC_LESS_EQ:0", {miz|!(n:num) (m:num). (~(SUC n <= m) <=> m <= n) by (REWRITE_TAC [NOT_LE; LT] THEN MESON_TAC [LE_LT]);
|miz}));;

let SUC_NOT = (Miz3_inline.theorem "@binding:100/ramsey.ml:852:4:SUC_NOT:0" {miz|forall n. ~(0 = SUC n) by GSYM NOT_SUC;
|miz});;

let LESS_LESS_CASES = Miz3_inline.prove(`!m n:num. (m = n) \/ m < n \/ n < m`,
                            ("@binding:100/ramsey.ml:854:4:LESS_LESS_CASES:0", {miz|!(m:num) (n:num). (m = n \/ m < n \/ n < m) by MESON_TAC [LT_CASES];
|miz}));;

let NOT_LESS_EQUAL = (Miz3_inline.theorem "@binding:100/ramsey.ml:857:4:NOT_LESS_EQUAL:0" {miz|forall m n. ~(m <= n) <=> n < m by NOT_LE;
|miz});;

let LESS_EQ_EXISTS = (Miz3_inline.theorem "@binding:100/ramsey.ml:859:4:LESS_EQ_EXISTS:0" {miz|forall m n. m <= n <=> (exists d. n = m + d) by LE_EXISTS;
|miz});;

let LESS_MONO_ADD_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:861:4:LESS_MONO_ADD_EQ:0" {miz|forall m n p. m + p < n + p <=> m < n by LT_ADD_RCANCEL;
|miz});;

let LESS_LESS_EQ_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:863:4:LESS_LESS_EQ_TRANS:0" {miz|forall m n p. m < n /\ n <= p ==> m < p by LTE_TRANS;
|miz});;

let SUB_SUB = (Miz3_inline.theorem "@binding:100/ramsey.ml:865:4:SUB_SUB:0" {miz|forall b c. c <= b ==> (forall a. a - (b - c) = (a + c) - b) by ARITH_RULE;
|miz});;

let LESS_CASES_IMP = (Miz3_inline.theorem "@binding:100/ramsey.ml:868:4:LESS_CASES_IMP:0" {miz|forall m n. ~(m < n) /\ ~(m = n) ==> n < m by ARITH_RULE;
|miz});;

let SUB_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:871:4:SUB_LESS_EQ:0" {miz|forall n m. n - m <= n by ARITH_RULE;
|miz});;

let SUB_EQ_EQ_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:874:4:SUB_EQ_EQ_0:0" {miz|forall m n. m - n = m <=> m = 0 \/ n = 0 by ARITH_RULE;
|miz});;

let SUB_LEFT_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:877:4:SUB_LEFT_LESS_EQ:0" {miz|forall m n p. m <= n - p <=> m + p <= n \/ m <= 0 by ARITH_RULE;
|miz});;

let SUB_LEFT_GREATER_EQ =
  (Miz3_inline.theorem "@binding:100/ramsey.ml:880:4:SUB_LEFT_GREATER_EQ:0" {miz|forall m n p. m >= n - p <=> m + p >= n by ARITH_RULE;
|miz});;

let LESS_EQ_LESS_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:883:4:LESS_EQ_LESS_TRANS:0" {miz|forall m n p. m <= n /\ n < p ==> m < p by LET_TRANS;
|miz});;

let LESS_0_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:885:4:LESS_0_CASES:0" {miz|forall m. 0 = m \/ 0 < m by ARITH_RULE;
|miz});;

let LESS_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:887:4:LESS_OR:0" {miz|forall m n. m < n ==> SUC m <= n by ARITH_RULE;
|miz});;

let SUB = (Miz3_inline.theorem "@binding:100/ramsey.ml:889:4:SUB:0" {miz|(forall m. 0 - m = 0) /\
(forall m n. SUC m - n = (if m < n then 0 else SUC (m - n))) by ARITH_RULE;
|miz});;

let LESS_MULT_MONO = Miz3_inline.prove
 (`!m i n. ((SUC n) * m) < ((SUC n) * i) <=> m < i`,
  ("@binding:100/ramsey.ml:893:4:LESS_MULT_MONO:0", {miz|!(m:num) (i:num) (n:num). (SUC n * m < SUC n * i <=> m < i) by REWRITE_TAC [LT_MULT_LCANCEL; NOT_SUC];
|miz}));;

let LESS_MONO_MULT = Miz3_inline.prove
 (`!m n p. m <= n ==> (m * p) <= (n * p)`,
  ("@binding:100/ramsey.ml:897:4:LESS_MONO_MULT:0", {miz|!(m:num) (n:num) (p:num). (m <= n ==> m * p <= n * p) by SIMP_TAC [LE_MULT_RCANCEL];
|miz}));;

let LESS_MULT2 = Miz3_inline.prove
 (`!m n. 0 < m /\ 0 < n ==> 0 < (m * n)`,
  ("@binding:100/ramsey.ml:901:4:LESS_MULT2:0", {miz|!(m:num) (n:num). (0 < m /\ 0 < n ==> 0 < m * n) by REWRITE_TAC [LT_MULT];
|miz}));;

let SUBSET_FINITE = Miz3_inline.prove
 (`!s. FINITE s ==> (!t. t SUBSET s ==> FINITE t)`,
  ("@binding:100/ramsey.ml:905:4:SUBSET_FINITE:0", {miz|!(s:?143774->bool). ((FINITE:(?143774->bool)->bool) (s:?143774->bool)
==> (forall (t:?143774->bool).
         (t:?143774->bool) SUBSET (s:?143774->bool)
         ==> (FINITE:(?143774->bool)->bool) (t:?143774->bool))) by MESON_TAC [FINITE_SUBSET];
|miz}));;

let LESS_EQ_SUC = Miz3_inline.prove
 (`!n. m <= SUC n <=> (m = SUC n) \/ m <= n`,
  ("@binding:100/ramsey.ml:909:4:LESS_EQ_SUC:0", {miz|parameter m be num;
!(n:num). (m <= SUC n <=> m = SUC n \/ m <= n) by REWRITE_TAC [LE];
|miz}));;

let ANTE_RES_THEN ttac th = FIRST_ASSUM(fun t -> ttac (MATCH_MP t th));;

let IMP_RES_THEN ttac th = FIRST_ASSUM(fun t -> ttac (MATCH_MP th t));;

(* ------------------------------------------------------------------------ *)
(* Set theory lemmas.                                                       *)
(* ------------------------------------------------------------------------ *)

let INFINITE_MEMBER = Miz3_inline.prove(
  `!s. INFINITE(s:A->bool) ==> ?x. x IN s`,
  ("@binding:100/ramsey.ml:921:4:INFINITE_MEMBER:0", {miz|!(s:A->bool). (INFINITE s ==> (exists x. x IN s))
proof
  let s be A->bool;
  assume INFINITE s [hyp];
  ~(s = {}) [first]
  proof
    INFINITE s ==> ~(s = {}) [sufficient]
    proof
      ~ ~(s = {}) ==> ~INFINITE s [sufficient2]
      proof
        s = {} ==> ~INFINITE s [sufficient3]
        proof
          (((~) :bool->bool) ((INFINITE :(A->bool)->bool) (EMPTY :A->bool))) [sufficient4] by REWRITE_TAC [INFINITE; FINITE_EMPTY];
        qed by DISCH_THEN SUBST1_TAC, sufficient4;
      qed by REWRITE_TAC [], sufficient3;
    qed by CONV_TAC CONTRAPOS_CONV, sufficient2;
  qed by UNDISCH_TAC (parse_term "INFINITE (s:A->bool)"), hyp, sufficient;
  ~(s = {}) ==> (exists x. x IN s) [second]
  proof
    ~(forall x. ~(x IN s)) ==> (exists x. x IN s) [sufficient5] by (PURE_ONCE_REWRITE_TAC [NOT_FORALL_THM] THEN REWRITE_TAC []), hyp;
  qed by REWRITE_TAC [EXTENSION; NOT_IN_EMPTY], sufficient5;
qed by SUBGOAL_THEN (parse_term "~(s:A->bool = {})") MP_TAC, hyp, first, second;
|miz}));;

let INFINITE_CHOOSE = Miz3_inline.prove(
  `!s:A->bool. INFINITE(s) ==> ((@) s) IN s`,
  ("@binding:100/ramsey.ml:932:4:INFINITE_CHOOSE:0", {miz|!(s:A->bool). (INFINITE s ==> (@) s IN s)
proof
  let s be A->bool;
  (exists x. x IN s) ==> (@) s IN s [sufficient]
  proof
    (@x. x IN s) IN s ==> (@) s IN s [sufficient2]
    proof
      s (@x. s x) ==> s ((@) s) [sufficient3] by (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV) THEN REWRITE_TAC []);
    qed by REWRITE_TAC [IN], sufficient3;
  qed by DISCH_THEN ((o) MP_TAC SELECT_RULE), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_MEMBER)), sufficient;
|miz}));;

let INFINITE_DELETE = Miz3_inline.prove(
  `!(t:A->bool) x. INFINITE (t DELETE x) = INFINITE(t)`,
  ("@binding:100/ramsey.ml:938:4:INFINITE_DELETE:0", {miz|!(t:A->bool) (x:A). (INFINITE (t DELETE x) <=> INFINITE t) by REWRITE_TAC [INFINITE; FINITE_DELETE];
|miz}));;

let INFINITE_INSERT = Miz3_inline.prove(
  `!(x:A) t. INFINITE(x INSERT t) = INFINITE(t)`,
  ("@binding:100/ramsey.ml:942:4:INFINITE_INSERT:0", {miz|!(x:A) (t:A->bool). (INFINITE (x INSERT t) <=> INFINITE t) by REWRITE_TAC [INFINITE; FINITE_INSERT];
|miz}));;

let SIZE_INSERT = Miz3_inline.prove(
  `!(x:A) t. ~(x IN t) /\ t HAS_SIZE n ==> (x INSERT t) HAS_SIZE (SUC n)`,
  ("@binding:100/ramsey.ml:946:4:SIZE_INSERT:0", {miz|parameter n be num;
!(x:A) (t:A->bool). (~(x IN t) /\ t HAS_SIZE n ==> x INSERT t HAS_SIZE SUC n) by SIMP_TAC [HAS_SIZE; CARD_CLAUSES; FINITE_RULES];
|miz}));;

let SIZE_DELETE = Miz3_inline.prove(
  `!(x:A) t. x IN t /\ t HAS_SIZE (SUC n) ==> (t DELETE x) HAS_SIZE n`,
  ("@binding:100/ramsey.ml:950:4:SIZE_DELETE:0", {miz|parameter n be num;
!(x:A) (t:A->bool). (x IN t /\ t HAS_SIZE SUC n ==> t DELETE x HAS_SIZE n) by SIMP_TAC [HAS_SIZE_SUC];
|miz}));;

let SIZE_EXISTS = Miz3_inline.prove(
  `!s N. s HAS_SIZE (SUC N) ==> ?x:A. x IN s`,
  ("@binding:100/ramsey.ml:954:4:SIZE_EXISTS:0", {miz|!(s:A->bool) (N:num). (s HAS_SIZE SUC N ==> (exists x. x IN s)) by SIMP_TAC [HAS_SIZE_SUC; GSYM MEMBER_NOT_EMPTY];
|miz}));;

let SUBSET_DELETE = Miz3_inline.prove(
  `!s t (x:A). s SUBSET t ==> (s DELETE x) SUBSET t`,
  ("@binding:100/ramsey.ml:958:4:SUBSET_DELETE:0", {miz|!(s:A->bool) (t:A->bool) (x:A). (s SUBSET t ==> s DELETE x SUBSET t)
proof
  let s t be A->bool;
  let x be A;
  assume s SUBSET t [hyp];
  exists t'. s DELETE x SUBSET t' /\ t' SUBSET t [sufficient]
  proof
    take s;
  qed by ASM_REWRITE_TAC [DELETE_SUBSET], hyp;
qed by MATCH_MP_TAC SUBSET_TRANS, sufficient;
|miz}));;

let INFINITE_FINITE_CHOICE = Miz3_inline.prove(
  `!n (s:A->bool). INFINITE(s) ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  ("@binding:100/ramsey.ml:963:4:INFINITE_FINITE_CHOICE:0", {miz|!(n:num) (s:A->bool). (INFINITE s ==> (exists t. t SUBSET s /\ t HAS_SIZE n))
proof
  (((!) :((A->bool)->bool)->bool)
   (\(s :A->bool).
    ((((==>) :bool->bool->bool)
      ((INFINITE :(A->bool)->bool) (s :A->bool)))
     (((?) :((A->bool)->bool)->bool)
      (\(t :A->bool).
       ((((/\) :bool->bool->bool)
         ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
          (s :A->bool)))
        ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
         ((NUMERAL :num->num) (_0 :num))))))))) [base]
  proof
    let s be A->bool;
    assume INFINITE s [hyp];
    take ({} :A->bool);
  qed by REWRITE_TAC [HAS_SIZE; EMPTY_SUBSET; HAS_SIZE_0];
  now [step]
    let n be num;
    assume (((!) :((A->bool)->bool)->bool)
     (\(s :A->bool).
      ((((==>) :bool->bool->bool)
        ((INFINITE :(A->bool)->bool) (s :A->bool)))
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool)))
          ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool)) (n :num)))))))) [hyp2];
    thus (((!) :((A->bool)->bool)->bool)
     (\(s :A->bool).
      ((((==>) :bool->bool->bool)
        ((INFINITE :(A->bool)->bool) (s :A->bool)))
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool)))
          ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
           ((SUC :num->num) (n :num)))))))))
    proof
      let s be A->bool;
      assume INFINITE s [hyp3];
      ((((==>) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          ((((==>) :bool->bool->bool)
            ((INFINITE :(A->bool)->bool) (s :A->bool)))
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool)))
              ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool)) (n :num)))))))))
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((/\) :bool->bool->bool)
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool)))
          ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
           ((SUC :num->num) (n :num))))))) [sufficient]
      proof
        (INFINITE (s DELETE (@) s)
         ==> (exists t. t SUBSET s DELETE (@) s /\ t HAS_SIZE n))
        ==> (exists t. t SUBSET s /\ t HAS_SIZE SUC n) [sufficient2]
        proof
          (exists t. t SUBSET s DELETE (@) s /\ t HAS_SIZE n)
          ==> (exists t. t SUBSET s /\ t HAS_SIZE SUC n) [sufficient3]
          proof
            now [sufficient4]
              let t be A->bool;
              assume t SUBSET s DELETE (@) s [hyp4];
              assume t HAS_SIZE n [hyp5];
              thus exists t. t SUBSET s /\ t HAS_SIZE SUC n
              proof
                take (@) s INSERT t;
                thus (@) s INSERT t SUBSET s
                proof
                  (@) s IN s /\ t SUBSET s [sufficient10]
                  proof
                    thus (@) s IN s by MATCH_MP_TAC INFINITE_CHOOSE, hyp3;
                    thus t SUBSET s
                    proof
                      forall x. x IN t ==> x IN s [sufficient11]
                      proof
                        now [sufficient12]
                          assume forall x. x IN t ==> x IN s DELETE (@) s [hyp7];
                          thus forall x. x IN t ==> x IN s
                          proof
                            let x be A;
                            x IN s DELETE (@) s ==> x IN s [sufficient13] by (REWRITE_TAC [IN_DELETE] THEN CONV_TAC ((o) EQT_INTRO TAUT)), hyp3, hyp7, hyp5;
                          qed by DISCH_THEN (ANTE_RES_THEN MP_TAC), hyp3, hyp7, hyp5, sufficient13;
                        end;
                      qed by RULE_ASSUM_TAC (REWRITE_RULE [SUBSET]), hyp3, hyp4, hyp5, sufficient12;
                    qed by REWRITE_TAC [SUBSET], sufficient11;
                  end;
                qed by REWRITE_TAC [INSERT_SUBSET], sufficient10;
                thus (@) s INSERT t HAS_SIZE SUC n
                proof
                  ~((@) s IN t) /\ t HAS_SIZE n [sufficient5]
                  proof
                    ~((@) s IN t) [sufficient6]
                    proof
                      now [sufficient7]
                        assume (@) s IN t [hyp6];
                        thus false
                        proof
                          t SUBSET s DELETE (@) s ==> false [sufficient8]
                          proof
                            ~(forall x. x IN t ==> x IN s /\ ~(x = (@) s)) [sufficient9] by (DISCH_THEN (IMP_RES_THEN MP_TAC) THEN REWRITE_TAC []), hyp3, hyp5, hyp6;
                          qed by REWRITE_TAC [SUBSET; IN_DELETE], sufficient9;
                        qed by UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s:A))"), hyp3, hyp4, hyp5, hyp6, sufficient8;
                      end;
                    qed by DISCH_TAC, hyp3, hyp4, hyp5, sufficient7;
                  qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, sufficient6;
                qed by MATCH_MP_TAC SIZE_INSERT, sufficient5;
              end;
            end;
          qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") STRIP_ASSUME_TAC), hyp3, sufficient4;
        qed by ASM_REWRITE_TAC [INFINITE_DELETE], hyp3, sufficient3;
      qed by DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s DELETE ((@) s :A)"))), hyp3, sufficient2;
    qed by FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl), hyp2, hyp3, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let IMAGE_WOP_LEMMA = Miz3_inline.prove(
  `!N (t:num->bool) (u:A->bool).
        u SUBSET (IMAGE f t) /\ u HAS_SIZE (SUC N) ==>
        ?n v. (u = (f n) INSERT v) /\
              !y. y IN v ==> ?m. (y = f m) /\ n < m`,
  ("@binding:100/ramsey.ml:984:4:IMAGE_WOP_LEMMA:0", {miz|parameter f be num->A;
!N t u.
    u SUBSET IMAGE f t /\ u HAS_SIZE SUC N
    ==> (?n v.
             u = f n INSERT v /\
             (!y. y IN v ==> (?m. y = f m /\ n < m))) [1]
proof
  !N t u.
      u HAS_SIZE SUC N
      ==> u SUBSET IMAGE f t
      ==> (?n v.
               u = f n INSERT v /\
               (!y. y IN v ==> (?m. y = f m /\ n < m))) [2]
  proof
    let N be num;
    let t be num->bool;
    let u be A->bool;
    assume u HAS_SIZE SUC N [3];
    assume u SUBSET IMAGE f t [4];
    !y.
    y IN u
    ==> ((?n y. y IN u /\ y = f n)
    ==> (?n.
            (?y. y IN u /\ y = f n) /\
            (!m. m < n ==> ~(?y. y IN u /\ y = f m))))
    ==> (?n v. u = f n INSERT v /\ (!y. y IN v ==> (?m. y = f m /\ n < m))) [5]
    proof
      let y be A;
      assume y IN u [6];
      !n.
          n IN t
          ==> y = f n
          ==> ((?n y. y IN u /\ y = f n)
               ==> (?n.
                        (?y. y IN u /\ y = f n) /\
                        (!m. m < n ==> ~(?y. y IN u /\ y = f m))))
          ==> (?n v.
                   u = f n INSERT v /\
                   (!y. y IN v ==> (?m. y = f m /\ n < m))) [7]
      proof
        let n be num;
        assume n IN t [8];
        assume y = f n [9];
        y IN u /\ y = f n [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,8;
        ?n y. y IN u /\ y = f n [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "n:num"; parse_term "y:A"]),4,3,6,9,8,10;
        !m.
            (!m'. m' < m ==> ~(?y. y IN u /\ y = f m'))
            ==> (?y. y IN u /\ y = f m)
            ==> (?n v.
                     u = f n INSERT v /\
                     (!y. y IN v ==> (?m. y = f m /\ n < m))) [12]
        proof
          let m be num;
          assume !m'. m' < m ==> ~(?y. y IN u /\ y = f m') [13];
          !x.
              x = f m
              ==> x IN u
              ==> (?n v.
                       u = f n INSERT v /\
                       (!y. y IN v ==> (?m. y = f m /\ n < m))) [14]
          proof
            let x be A;
            assume x = f m [15];
            assume x IN u [16];
            f m IN u [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),4,3,6,9,8,13,16,15,16;
            f m INSERT (u DELETE f m) = u [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INSERT_DELETE),4,3,6,9,8,13,16,15,17;
            u = f m INSERT (u DELETE f m) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,6,9,8,13,16,15,18;
            u = f m INSERT (u DELETE x) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,9,8,13,16,15,19;
            !z. z IN u DELETE x ==> (?m'. z = f m' /\ m < m') [21]
            proof
              let z be A;
              ~(z = x) ==> z IN u ==> (?m'. z = f m' /\ m < m') [22]
              proof
                assume ~(z = x) [23];
                assume z IN u [24];
                !k. k IN t ==> z = f k ==> (?m'. z = f m' /\ m < m') [25]
                proof
                  let k be num;
                  assume k IN t [26];
                  assume z = f k [27];
                  z IN u /\ z = f k [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,24,23,27,26,24,27;
                  ~(z IN u /\ z = f k) ==> F [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,6,9,8,13,16,15,24,23,27,26,28;
                  (!y. ~(y IN u /\ y = f k)) ==> F [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:A")))),4,3,6,9,8,13,16,15,24,23,27,26,29;
                  ~(k < m) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ((o) MP_TAC (CONV_RULE NOT_EXISTS_CONV)))),4,3,6,9,8,13,16,15,24,23,27,26,30;
                  m IN t ==> z = f m ==> F [32]
                  proof
                    assume m IN t [33];
                    assume z = f m [34];
                    ~(z = x) ==> F [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,8,13,16,15,24,34,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(z:A = x)")),4,3,6,9,8,13,16,15,24,23,34,33,35;
                  ~(k = m) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,3,6,9,8,13,16,15,24,23,27,26,32;
                  ~(k < m) /\ ~(k = m) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,24,23,27,26,31,36;
                  ~(k <= m) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_OR_EQ; DE_MORGAN_THM]),4,3,6,9,8,13,16,15,24,23,27,26,37;
                  z = f k /\ m < k [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LESS_EQUAL]),4,3,6,9,8,13,16,15,24,23,27,26,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),4,3,6,9,8,13,16,15,24,23,27,26,39;
                (?x. z = f x /\ x IN t) ==> (?m'. z = f m' /\ m < m') [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),4,3,6,9,8,13,16,15,24,23,25;
                (z IN u ==> z IN IMAGE f t)
                ==> (?m'. z = f m' /\ m < m') [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE]),4,3,6,9,8,13,16,15,24,23,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "z:A"))) (REWRITE_RULE [SUBSET]))),4,3,6,9,8,13,16,15,24,23,41;
              z IN u /\ ~(z = x) ==> (?m'. z = f m' /\ m < m') [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,6,9,8,13,16,15,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),4,3,6,9,8,13,16,15,42;
            !y. y IN u DELETE x ==> (?m'. y = f m' /\ m < m') [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A")),4,3,6,9,8,13,16,15,21;
            u = f m INSERT (u DELETE x) /\
            (!y. y IN u DELETE x ==> (?m'. y = f m' /\ m < m')) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,20,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "m:num"; parse_term "u DELETE (x:A)"]),4,3,6,9,8,13,16,15,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC)),4,3,6,9,8,13,14;
        (?n.
             (?y. y IN u /\ y = f n) /\
             (!m. m < n ==> ~(?y. y IN u /\ y = f m)))
        ==> (?n v.
                 u = f n INSERT v /\
                 (!y. y IN v ==> (?m. y = f m /\ n < m))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "m:num") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),4,3,6,9,8,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (W
  ((o)
     ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t]))
        (funpow 2 ((o) fst dest_imp))) snd)),4,3,6,9,8,11,45;
      (?x. y = f x /\ x IN t)
      ==> ((?n y. y IN u /\ y = f n)
           ==> (?n.
                    (?y. y IN u /\ y = f n) /\
                    (!m. m < n ==> ~(?y. y IN u /\ y = f m))))
      ==> (?n v.
               u = f n INSERT v /\
               (!y. y IN v ==> (?m. y = f m /\ n < m))) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),4,3,6,7;
      (y IN u ==> y IN IMAGE f t)
      ==> ((?n y. y IN u /\ y = f n)
           ==> (?n.
                    (?y. y IN u /\ y = f n) /\
                    (!m. m < n ==> ~(?y. y IN u /\ y = f m))))
      ==> (?n v.
               u = f n INSERT v /\
               (!y. y IN v ==> (?m. y = f m /\ n < m))) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE]),4,3,6,46;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "y:A"))) (REWRITE_RULE [SUBSET]))),4,3,6,47;
    ((?n y. y IN u /\ y = f n)
    ==> (?n.
    (?y. y IN u /\ y = f n) /\ (!m. m < n ==> ~(?y. y IN u /\ y = f m))))
    ==> (?n v. u = f n INSERT v /\ (!y. y IN v ==> (?m. y = f m /\ n < m))) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) (X_CHOOSE_TAC (parse_term "y:A")) (MATCH_MP SIZE_EXISTS))),4,3,5;
    (?n y. y IN u /\ y = f n) =
    (?n. (?y. y IN u /\ y = f n) /\ (!m. m < n ==> ~(?y. y IN u /\ y = f m)))
    ==> (?n v. u = f n INSERT v /\ (!y. y IN v ==> (?m. y = f m /\ n < m))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE)),4,3,48;
    (?n. (\n. ?y. y IN u /\ y = f n) n) =
    (?n.
    (\n. ?y. y IN u /\ y = f n) n /\
    (!m. m < n ==> ~(\n. ?y. y IN u /\ y = f n) m))
    ==> (?n v. u = f n INSERT v /\ (!y. y IN v ==> (?m. y = f m /\ n < m))) [50]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,3,49;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "\\n:num. ?y:A. y IN u /\\ (y = f n)") num_WOP)),4,3,50;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Lemma about finite colouring of natural numbers.                         *)
(* ------------------------------------------------------------------------ *)

let COLOURING_LEMMA = Miz3_inline.prove(
  `!M col s. (INFINITE(s) /\ !n:A. n IN s ==> col(n) <= M) ==>
          ?c t. t SUBSET s /\ INFINITE(t) /\ !n:A. n IN t ==> (col(n) = c)`,
  ("@binding:100/ramsey.ml:1021:4:COLOURING_LEMMA:0", {miz|!M (col:A->num) s. (INFINITE s /\ (forall n. n IN s ==> col n <= M)
==> (exists c t.
         t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)))
proof
  forall col (s :A->bool).
      INFINITE (s :A->bool) /\
      (forall n. n IN (s :A->bool) ==> col n <= 0)
      ==> (exists c t.
               t SUBSET (s :A->bool) /\
               INFINITE t /\
               (forall n. n IN t ==> col n = c)) [base]
  proof
    forall col (s :A->bool).
        INFINITE (s :A->bool) /\
        (forall n. n IN (s :A->bool) ==> col n = 0)
        ==> (exists c t.
                 t SUBSET (s :A->bool) /\
                 INFINITE t /\
                 (forall n. n IN t ==> col n = c)) [sufficient]
    proof
      let col be A->num;
      let s be A->bool;
      assume INFINITE s /\ (forall n. n IN s ==> col n = 0) [hyp];
      INFINITE s [part] by MESON_TAC, hyp;
      forall n. n IN s ==> col n = 0 [part2] by MESON_TAC, hyp;
    qed by (MAP_EVERY EXISTS_TAC [`0`; `s:A->bool`] THEN ASM_REWRITE_TAC [SUBSET_REFL]), part, part2;
  qed by REWRITE_TAC [LESS_EQ_0], sufficient;
  now [step]
    let M be num;
    assume forall col (s :A->bool).
        INFINITE (s :A->bool) /\
        (forall n. n IN (s :A->bool) ==> col n <= M)
        ==> (exists c t.
                 t SUBSET (s :A->bool) /\
                 INFINITE t /\
                 (forall n. n IN t ==> col n = c)) [hyp2];
    thus forall col (s :A->bool).
        INFINITE (s :A->bool) /\
        (forall n. n IN (s :A->bool) ==> col n <= SUC M)
        ==> (exists c t.
                 t SUBSET (s :A->bool) /\
                 INFINITE t /\
                 (forall n. n IN t ==> col n = c))
    proof
      let col be A->num;
      let s be A->bool;
      assume INFINITE s /\ (forall n. n IN s ==> col n <= SUC M) [hyp3];
      INFINITE s [part3] by MESON_TAC, hyp3;
      forall n. n IN s ==> col n <= SUC M [part4] by MESON_TAC, hyp3;
      INFINITE {x | x IN s /\ col x = SUC M} \/
      INFINITE {x | x IN s /\ col x <= M} [branch]
      proof
        forall x. x IN s ==> x IN s /\ col x = SUC M \/ x IN s /\ col x <= M [sufficient8]
        proof
          let x be A;
          assume x IN s [hyp4];
          col x <= SUC M [sufficient9] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp2, part4, hyp4;
        qed by ASM_REWRITE_TAC [GSYM LESS_EQ_SUC], hyp2, part4, hyp4, sufficient9;
        forall x.
            x IN s
            ==> x IN {x | x IN s /\ col x = SUC M} \/
                x IN {x | x IN s /\ col x <= M} [sufficient7] by REWRITE_TAC [IN_ELIM_THM], sufficient8;
        s SUBSET {x | x IN s /\ col x = SUC M} UNION {x | x IN s /\ col x <= M} [sufficient6] by REWRITE_TAC [SUBSET; IN_UNION], sufficient7;
        FINITE ({x | x IN s /\ col x = SUC M} UNION {x | x IN s /\ col x <= M})
        ==> FINITE s [sufficient5] by DISCH_THEN ((o) MATCH_MP_TAC (MATCH_MP SUBSET_FINITE)), hyp2, part4, sufficient6;
        ~ ~FINITE
           ({x | x IN s /\ col x = SUC M} UNION {x | x IN s /\ col x <= M})
        ==> ~ ~FINITE s [sufficient4] by REWRITE_TAC [], sufficient5;
        ~FINITE s
        ==> ~FINITE
             ({x | x IN s /\ col x = SUC M} UNION {x | x IN s /\ col x <= M}) [sufficient3] by CONV_TAC CONTRAPOS_CONV, hyp2, part4, sufficient4;
        INFINITE s
        ==> INFINITE {x | x IN s /\ col x = SUC M} \/
            INFINITE {x | x IN s /\ col x <= M} [sufficient2] by REWRITE_TAC [INFINITE; GSYM DE_MORGAN_THM; GSYM FINITE_UNION], sufficient3;
      qed by MATCH_MP_TAC, sufficient2, part3;
      now [branch2]
        assume INFINITE {x | x IN s /\ col x = SUC M} [hyp5];
        thus exists c t.
            t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)
        proof
          (forall x. x IN {x | x IN s /\ col x = SUC M} ==> x IN s) /\
          (forall n. n IN {x | x IN s /\ col x = SUC M} ==> col n = SUC M) [sufficient11] by (REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC), hyp2, part3, part4, hyp5;
          {x | x IN s /\ col x = SUC M} SUBSET s /\
          INFINITE {x | x IN s /\ col x = SUC M} /\
          (forall n. n IN {x | x IN s /\ col x = SUC M} ==> col n = SUC M) [sufficient10] by ASM_REWRITE_TAC [SUBSET], hyp2, part3, part4, hyp5, sufficient11;
        qed by MAP_EVERY EXISTS_TAC
          [`SUC M`; `{ x:A | x IN s /\ (col x = SUC M)}`], hyp2, part3, part4, hyp5, sufficient10;
      end;
      now [branch3]
        assume INFINITE {x | x IN s /\ col x <= M} [hyp6];
        thus exists c t.
            t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)
        proof
          forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M [first]
          proof
            let n be A;
          qed by (REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN ((o) MATCH_ACCEPT_TAC CONJUNCT2)), hyp2, part3, part4, hyp6;
          (forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
          ==> (exists c t.
                   t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)) [second]
          proof
            INFINITE {x | x IN s /\ col x <= M} /\
            (forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
            ==> (exists c t.
                     t SUBSET {x | x IN s /\ col x <= M} /\
                     INFINITE t /\
                     (forall n. n IN t ==> col n = c)) [fact] by SPECL [`col:A->num`; `{ x:A | x IN s /\ col x <= M}`], hyp2;
            (exists c t.
                 t SUBSET {x | x IN s /\ col x <= M} /\
                 INFINITE t /\
                 (forall n. n IN t ==> col n = c))
            ==> (exists c t.
                     t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)) [sufficient14]
            proof
              assume exists c t.
                  t SUBSET {x | x IN s /\ col x <= M} /\
                  INFINITE t /\
                  (forall n. n IN t ==> col n = c) [given];
              consider c t such that t SUBSET {x | x IN s /\ col x <= M} /\
              INFINITE t /\
              (forall n. n IN t ==> col n = c) [given_fact] by MESON_TAC, given;
              exists t'. t SUBSET t' /\ t' SUBSET s [sufficient17]
              proof
                take {x | x IN s /\ col x <= M};
                forall x. x IN {x | x IN s /\ col x <= M} ==> x IN s [sufficient19] by (REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC), part3, part4, hyp6, given_fact;
                {x | x IN s /\ col x <= M} SUBSET s [sufficient18] by REWRITE_TAC [SUBSET], sufficient19;
              qed by ASM_REWRITE_TAC [], part3, part4, hyp6, given_fact, sufficient18;
              t SUBSET s [sufficient16] by MATCH_MP_TAC SUBSET_TRANS, sufficient17;
              t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c) [sufficient15] by ASM_REWRITE_TAC [], part3, part4, hyp6, given_fact, sufficient16;
            qed by MAP_EVERY EXISTS_TAC [`c:num`; `t:A->bool`], part3, part4, hyp6, given_fact, sufficient15;
            ((forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
             ==> (exists c t.
                      t SUBSET {x | x IN s /\ col x <= M} /\
                      INFINITE t /\
                      (forall n. n IN t ==> col n = c)))
            ==> (forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
            ==> (exists c t.
                     t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)) [sufficient13] by MATCH_MP_TAC (TAUT `(c ==> d) ==> (b ==> c) ==> b ==> d`), sufficient14;
            (INFINITE {x | x IN s /\ col x <= M} /\
             (forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
             ==> (exists c t.
                      t SUBSET {x | x IN s /\ col x <= M} /\
                      INFINITE t /\
                      (forall n. n IN t ==> col n = c)))
            ==> (forall n. n IN {x | x IN s /\ col x <= M} ==> col n <= M)
            ==> (exists c t.
                     t SUBSET s /\ INFINITE t /\ (forall n. n IN t ==> col n = c)) [sufficient12] by ASM_SIMP_TAC [], part3, part4, hyp6, sufficient13;
          qed by MATCH_MP_TAC, sufficient12, fact;
        qed by SUBGOAL_THEN
          `!n:A. n IN { x | x IN s /\ col x <= M } ==> col(n) <= M`
          MP_TAC, hyp2, part3, part4, hyp6, first, second;
      end;
    qed by SUBGOAL_THEN
      `INFINITE { x:A | x IN s /\ (col x = SUC M) } \/
          INFINITE { x:A | x IN s /\ col x <= M}`
      DISJ_CASES_TAC, hyp2, part3, part4, branch, branch2, branch3;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let COLOURING_THM = Miz3_inline.prove(
  `!M col. (!n. col n <= M) ==>
           ?c s. INFINITE(s) /\ !n:num. n IN s ==> (col(n) = c)`,
  ("@binding:100/ramsey.ml:1058:4:COLOURING_THM:0", {miz|!(M:num) (col:num->num). ((forall n. col n <= M)
==> (exists c s. INFINITE s /\ (forall n. n IN s ==> col n = c)))
proof
  let M be num;
  let col be num->num;
  assume forall n. col n <= M [hyp];
  (INFINITE (:num) /\ (forall n. n IN (:num) ==> col n <= M)
   ==> (exists c t.
            t SUBSET (:num) /\
            INFINITE t /\
            (forall n. n IN t ==> col n = c)))
  ==> (exists c s. INFINITE s /\ (forall n. n IN s ==> col n = c)) [sufficient]
  proof
    (exists c t.
         t SUBSET (:num) /\ INFINITE t /\ (forall n. n IN t ==> col n = c))
    ==> (exists c s. INFINITE s /\ (forall n. n IN s ==> col n = c)) [sufficient2]
    proof
      assume exists c t.
          t SUBSET (:num) /\ INFINITE t /\ (forall n. n IN t ==> col n = c) [given];
      consider c t such that t SUBSET (:num) /\ INFINITE t /\ (forall n. n IN t ==> col n = c) [given_fact] by MESON_TAC, given;
    qed by (MAP_EVERY EXISTS_TAC [parse_term "c:num"; parse_term "t:num->bool"] THEN ASM_REWRITE_TAC []), hyp, given_fact;
  qed by ASM_REWRITE_TAC [num_INFINITE], hyp, sufficient2;
qed by MP_TAC
  (ISPECL
     [parse_term "M:num";
     parse_term "col:num->num";
     parse_term "UNIV:num->bool"] COLOURING_LEMMA), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------ *)
(* Simple approach via lemmas then induction over size of coloured sets.    *)
(* ------------------------------------------------------------------------ *)

let RAMSEY_LEMMA1 = Miz3_inline.prove(
 `(!C s. INFINITE(s:A->bool) /\
         (!t. t SUBSET s /\ t HAS_SIZE N ==> C(t) <= M)
         ==> ?t c. INFINITE(t) /\ t SUBSET s /\
                   (!u. u SUBSET t /\ u HAS_SIZE N ==> (C(u) = c)))
  ==> !C s. INFINITE(s:A->bool) /\
            (!t. t SUBSET s /\ t HAS_SIZE (SUC N) ==> C(t) <= M)
            ==> ?t c. INFINITE(t) /\ t SUBSET s /\ ~(((@) s) IN t) /\
                      (!u. u SUBSET t /\ u HAS_SIZE N
                           ==> (C(((@) s) INSERT u) = c))`,
  ("@binding:100/ramsey.ml:1071:4:RAMSEY_LEMMA1:0", {miz|parameter M N be num;
(!C (s :A->bool).
     INFINITE (s :A->bool) /\
     (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE N ==> C t <= M)
     ==> (?t c.
              INFINITE t /\
              t SUBSET (s :A->bool) /\
              (!u. u SUBSET t /\ u HAS_SIZE N ==> C u = c)))
==> (!C (s :A->bool).
         INFINITE (s :A->bool) /\
         (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N ==> C t <= M)
         ==> (?t c.
                  INFINITE t /\
                  t SUBSET (s :A->bool) /\
                  ~((@) (s :A->bool) IN t) /\
                  (!u.
                       u SUBSET t /\ u HAS_SIZE N
                       ==> C ((@) (s :A->bool) INSERT u) = c))) [1]
proof
  !C s.
      (!(t :A->bool). t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
      ==> INFINITE s
      ==> (!C s.
               INFINITE s /\
               (!(t :A->bool). t SUBSET s /\ t HAS_SIZE N ==> C t <= M)
               ==> (?(t :A->bool).
                    ?c.
                        INFINITE t /\
                        t SUBSET s /\
                        (!u. u SUBSET t /\ u HAS_SIZE N ==> C u = c)))
      ==> (?(t :A->bool).
           ?c.
               INFINITE t /\
               t SUBSET s /\
               ~((@) s IN t) /\
               (!u.
                    u SUBSET t /\ u HAS_SIZE N
                    ==> C ((@) s INSERT u) = c)) [2]
  proof
    let C be (A->bool)->num;
    let s be A->bool;
    assume !t. t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M [3];
    assume INFINITE s [4];
    !t. t HAS_SIZE N ==> t SUBSET s DELETE (@) s ==> C ((@) s INSERT t) <= M [5]
    proof
      let t be A->bool;
      assume t HAS_SIZE N [6];
      assume t SUBSET s DELETE (@) s [7];
      (!x. x IN t ==> x IN s /\ ~(x = (@) s))
      ==> (!x. x = (@) s \/ x IN t ==> x IN s) [8]
      proof
        assume !x. x IN t ==> x IN s /\ ~(x = (@) s) [9];
        !x. x = (@) s \/ x IN t ==> x IN s [10]
        proof
          let x be A;
          x = (@) s ==> x IN s [11]
          proof
            assume x = (@) s [12];
            (@) s IN s [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),4,3,6,9,12,4;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,9,12,13;
          x IN t ==> x IN s [14]
          proof
            assume x IN t [15];
            x IN s /\ ~(x = (@) s) ==> x IN s [16]
            proof
              assume x IN s /\ ~(x = (@) s) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,15,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN ASSUME_TAC)),4,3,6,9,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),4,3,6,9,11,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),4,3,6,9,10;
      t SUBSET s DELETE (@) s ==> (@) s INSERT t SUBSET s [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; IN_DELETE; NOT_IN_EMPTY]),4,3,6,8;
      (@) s INSERT t SUBSET s [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s :A))")),4,3,7,6,18;
      (@) s IN t ==> F [20]
      proof
        assume (@) s IN t [21];
        ((@) s IN t ==> (@) s IN s /\ ~((@) s = (@) s)) ==> F [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,21;
        ~(!x. x IN t ==> x IN s /\ ~(x = (@) s)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(@)s:A")))),4,3,6,21,22;
        t SUBSET s DELETE (@) s ==> F [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_DELETE]),4,3,6,21,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s :A))")),4,3,7,6,21,24;
      ~((@) s IN t) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,6,20;
      ~((@) s IN t) /\ t HAS_SIZE N [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,6,25;
      (@) s INSERT t HAS_SIZE SUC N [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_INSERT),4,3,7,6,26;
      (@) s INSERT t SUBSET s /\ (@) s INSERT t HAS_SIZE SUC N [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,19,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,7,6,28;
    !t. t SUBSET s DELETE (@) s /\ t HAS_SIZE N ==> C ((@) s INSERT t) <= M [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    !t.
    (?c.
    INFINITE t /\
    t SUBSET s DELETE (@) s /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c))
    ==> (?t c.
       INFINITE t /\
       t SUBSET s /\
       ~((@) s IN t) /\
       (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [30]
    proof
      let t be A->bool;
      !c.
          (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)
          ==> t SUBSET s DELETE (@) s
          ==> INFINITE t
          ==> (?t c.
                   INFINITE t /\
                   t SUBSET s /\
                   ~((@) s IN t) /\
                   (!u.
                        u SUBSET t /\ u HAS_SIZE N
                        ==> C ((@) s INSERT u) = c)) [31]
      proof
        let c be num;
        assume !u.
                   u SUBSET t /\ u HAS_SIZE N
                   ==> C ((@) s INSERT u) = c [32];
        assume t SUBSET s DELETE (@) s [33];
        assume INFINITE t [34];
        (!u.
             (!x. x IN u ==> x IN t) /\ u HAS_SIZE N
             ==> C ((@) s INSERT u) = c)
        ==> (!x. x IN t ==> x IN s /\ ~(x = (@) s))
        ==> INFINITE t
        ==> (!t.
                 (!x. x IN t ==> x IN s) /\ t HAS_SIZE SUC N
                 ==> C t <= M)
        ==> t SUBSET s /\ ~((@) s IN t) [35]
        proof
          assume !u.
                     (!x. x IN u ==> x IN t) /\ u HAS_SIZE N
                     ==> C ((@) s INSERT u) = c [36];
          assume !x. x IN t ==> x IN s /\ ~(x = (@) s) [37];
          assume INFINITE t [38];
          assume !t.
                     (!x. x IN t ==> x IN s) /\ t HAS_SIZE SUC N
                     ==> C t <= M [39];
          !x. x IN t ==> x IN s [40]
          proof
            let x be A;
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (DISCH_THEN (ANTE_RES_THEN (fun th -> REWRITE_TAC [th]))),4,39,38,37,36;
          t SUBSET s [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,39,38,37,36,40;
          (@) s IN s /\ ~((@) s = (@) s) ==> F [42]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),4,39,38,37,36;
          ~((@) s IN t) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,39,38,37,36,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,39,38,37,36,41,43;
        t SUBSET s /\ ~((@) s IN t) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_DELETE])),4,3,34,33,32,35;
        INFINITE t /\
        t SUBSET s /\
        ~((@) s IN t) /\
        (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,34,33,32,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "t:A->bool"; parse_term "c:num"]),4,3,34,33,32,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num") STRIP_ASSUME_TAC)),4,3,31;
    (?t c.
    INFINITE t /\
    t SUBSET s DELETE (@) s /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    ~((@) s IN t) /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [46]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") MP_TAC)),4,3,30;
    ((!t. t SUBSET s DELETE (@) s /\ t HAS_SIZE N ==> C ((@) s INSERT t) <= M)
    ==> (?t c.
    INFINITE t /\
    t SUBSET s DELETE (@) s /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    ~((@) s IN t) /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [47] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o)
     ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t]))
        (funpow 2 ((o) fst dest_imp))) snd)),4,3,29,46;
    (INFINITE (s DELETE (@) s) /\
    (!t. t SUBSET s DELETE (@) s /\ t HAS_SIZE N ==> C ((@) s INSERT t) <= M)
    ==> (?t c.
    INFINITE t /\
    t SUBSET s DELETE (@) s /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    ~((@) s IN t) /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INFINITE_DELETE]),4,3,47;
    (INFINITE (s DELETE (@) s) /\
    (!t.
    t SUBSET s DELETE (@) s /\ t HAS_SIZE N
    ==> (\u. C ((@) s INSERT u)) t <= M)
    ==> (?t c.
    INFINITE t /\
    t SUBSET s DELETE (@) s /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> (\u. C ((@) s INSERT u)) u = c)))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    ~((@) s IN t) /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [49]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,3,48;
    (!s'.
    INFINITE s' /\
    (!t. t SUBSET s' /\ t HAS_SIZE N ==> (\u. C ((@) s INSERT u)) t <= M)
    ==> (?t c.
        INFINITE t /\
        t SUBSET s' /\
        (!u.
             u SUBSET t /\ u HAS_SIZE N
             ==> (\u. C ((@) s INSERT u)) u = c)))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    ~((@) s IN t) /\
    (!u. u SUBSET t /\ u HAS_SIZE N ==> C ((@) s INSERT u) = c)) [50]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s DELETE ((@)s:A)"))))),4,3,49;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "\\u. C (((@) s :A) INSERT u):num")))),4,3,50;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (then_ (REPEAT STRIP_TAC)) MP_TAC)),2;
|miz}));;

let RAMSEY_LEMMA2 = Miz3_inline.prove(
 `(!C s. INFINITE(s:A->bool) /\
         (!t. t SUBSET s /\ t HAS_SIZE (SUC N) ==> C(t) <= M)
        ==> ?t c. INFINITE(t) /\ t SUBSET s /\ ~(((@) s) IN t) /\
                  (!u. u SUBSET t /\ u HAS_SIZE N
                       ==> (C(((@) s) INSERT u) = c)))
  ==> !C s. INFINITE(s:A->bool) /\
            (!t. t SUBSET s /\ t HAS_SIZE (SUC N) ==> C(t) <= M)
            ==> ?t x col. (!n. col n <= M) /\
                          (!n. (t n) SUBSET s) /\
                          (!n. t(SUC n) SUBSET (t n)) /\
                          (!n. ~((x n) IN (t n))) /\
                          (!n. x(SUC n) IN (t n)) /\
                          (!n. (x n) IN s) /\
                          (!n u. u SUBSET (t n) /\ u HAS_SIZE N
                                 ==> (C((x n) INSERT u) = col n))`,
  ("@binding:100/ramsey.ml:1107:4:RAMSEY_LEMMA2:0", {miz|parameter M N be num;
(!C (s :A->bool).
     INFINITE (s :A->bool) /\
     (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N ==> C t <= M)
     ==> (?t c.
              INFINITE t /\
              t SUBSET (s :A->bool) /\
              ~((@) (s :A->bool) IN t) /\
              (!u.
                   u SUBSET t /\ u HAS_SIZE N
                   ==> C ((@) (s :A->bool) INSERT u) = c)))
==> (!C (s :A->bool).
         INFINITE (s :A->bool) /\
         (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N ==> C t <= M)
         ==> (?t x col.
                  (!n. col n <= M) /\
                  (!n. t n SUBSET (s :A->bool)) /\
                  (!n. t (SUC n) SUBSET t n) /\
                  (!n. ~(x n IN t n)) /\
                  (!n. x (SUC n) IN t n) /\
                  (!n. x n IN (s :A->bool)) /\
                  (!n u.
                       u SUBSET t n /\ u HAS_SIZE N
                       ==> C (x n INSERT u) = col n))) [1]
proof
  !s C.
      (!(t :A->bool). t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
      ==> INFINITE s
      ==> (!C s.
               INFINITE s /\
               (!(t :A->bool).
                t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
               ==> (?(t :A->bool).
                    ?c.
                        INFINITE t /\
                        t SUBSET s /\
                        ~((@) s IN t) /\
                        (!u.
                             u SUBSET t /\ u HAS_SIZE N
                             ==> C ((@) s INSERT u) = c)))
      ==> (?t x col.
               (!n. col n <= M) /\
               (!n. t n SUBSET s) /\
               (!n. t (SUC n) SUBSET t n) /\
               (!n. ~(x n IN t n)) /\
               (!n. x (SUC n) IN t n) /\
               (!n. x n IN s) /\
               (!n u.
                    u SUBSET t n /\ u HAS_SIZE N
                    ==> C (x n INSERT u) = col n)) [2]
  proof
    let s be A->bool;
    let C be (A->bool)->num;
    assume !t. t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M [3];
    assume INFINITE s [4];
    assume !C (s :A->bool).
               INFINITE (s :A->bool) /\
               (!t.
                    t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N
                    ==> C t <= M)
               ==> (?t c.
                        INFINITE t /\
                        t SUBSET (s :A->bool) /\
                        ~((@) (s :A->bool) IN t) /\
                        (!u.
                             u SUBSET t /\ u HAS_SIZE N
                             ==> C ((@) (s :A->bool) INSERT u) = c)) [5];
    !f.
    (!n.
    f (SUC n) =
    (@t.
        ?c.
            INFINITE t /\
            t SUBSET f n /\
            ~((@) (f n) IN t) /\
            (!u.
                 u SUBSET t /\ u HAS_SIZE N
                 ==> C ((@) (f n) INSERT u) = c)))
    ==> f 0 = s
    ==> (?t x col.
       (!n. col n <= M) /\
       (!n. t n SUBSET s) /\
       (!n. t (SUC n) SUBSET t n) /\
       (!n. ~(x n IN t n)) /\
       (!n. x (SUC n) IN t n) /\
       (!n. x n IN s) /\
       (!n u.
            u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n)) [6]
    proof
      let f be num->A->bool;
      assume !n.
                 f (SUC n) =
                 (@t.
                      ?c.
                          INFINITE t /\
                          t SUBSET f n /\
                          ~((@) (f n) IN t) /\
                          (!u.
                               u SUBSET t /\ u HAS_SIZE N
                               ==> C ((@) (f n) INSERT u) = c)) [7];
      assume f 0 = s [8];
      f 0 SUBSET s [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),5,4,3,8,7;
      INFINITE (f 0) /\
      (!t. t SUBSET f 0 /\ t HAS_SIZE SUC N ==> C t <= M) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7;
      ?t c.
          INFINITE t /\
          t SUBSET f 0 /\
          ~((@) (f 0) IN t) /\
          (!u.
               u SUBSET t /\ u HAS_SIZE N
               ==> C ((@) (f 0) INSERT u) = c) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,10;
      ?c.
          INFINITE
          (@t.
               ?c.
                   INFINITE t /\
                   t SUBSET f 0 /\
                   ~((@) (f 0) IN t) /\
                   (!u.
                        u SUBSET t /\ u HAS_SIZE N
                        ==> C ((@) (f 0) INSERT u) = c)) /\
          (@t.
               ?c.
                   INFINITE t /\
                   t SUBSET f 0 /\
                   ~((@) (f 0) IN t) /\
                   (!u.
                        u SUBSET t /\ u HAS_SIZE N
                        ==> C ((@) (f 0) INSERT u) = c)) SUBSET
          f 0 /\
          ~((@) (f 0) IN
            (@t.
                 ?c.
                     INFINITE t /\
                     t SUBSET f 0 /\
                     ~((@) (f 0) IN t) /\
                     (!u.
                          u SUBSET t /\ u HAS_SIZE N
                          ==> C ((@) (f 0) INSERT u) = c))) /\
          (!u.
               u SUBSET
               (@t.
                    ?c.
                        INFINITE t /\
                        t SUBSET f 0 /\
                        ~((@) (f 0) IN t) /\
                        (!u.
                             u SUBSET t /\ u HAS_SIZE N
                             ==> C ((@) (f 0) INSERT u) = c)) /\
               u HAS_SIZE N
               ==> C ((@) (f 0) INSERT u) = c) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,11;
      ?c.
          INFINITE (f (SUC 0)) /\
          f (SUC 0) SUBSET f 0 /\
          ~((@) (f 0) IN f (SUC 0)) /\
          (!u.
               u SUBSET f (SUC 0) /\ u HAS_SIZE N
               ==> C ((@) (f 0) INSERT u) = c) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "0")))),5,4,3,8,7,12;
      !c n.
          (!u.
               u SUBSET f (SUC n) /\ u HAS_SIZE N
               ==> C ((@) (f n) INSERT u) = c)
          ==> ~((@) (f n) IN f (SUC n))
          ==> f (SUC n) SUBSET f n
          ==> INFINITE (f (SUC n))
          ==> f n SUBSET s
          ==> f (SUC n) SUBSET s [14]
      proof
        let c n be num;
        assume !u.
                   u SUBSET f (SUC n) /\ u HAS_SIZE N
                   ==> C ((@) (f n) INSERT u) = c [15];
        assume ~((@) (f n) IN f (SUC n)) [16];
        assume f (SUC n) SUBSET f n [17];
        assume INFINITE (f (SUC n)) [18];
        assume f n SUBSET s [19];
        f (SUC n) SUBSET f n /\ f n SUBSET s [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,19,18,17,16,15,17,19;
        ?t. f (SUC n) SUBSET t /\ t SUBSET s [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f(n:num):A->bool")),5,4,3,8,7,19,18,17,16,15,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),5,4,3,8,7,19,18,17,16,15,21;
      !c n.
          (!u.
               u SUBSET f (SUC n) /\ u HAS_SIZE N
               ==> C ((@) (f n) INSERT u) = c)
          ==> ~((@) (f n) IN f (SUC n))
          ==> f (SUC n) SUBSET f n
          ==> INFINITE (f (SUC n))
          ==> f n SUBSET s
          ==> (?c.
                   INFINITE (f (SUC (SUC n))) /\
                   f (SUC (SUC n)) SUBSET f (SUC n) /\
                   ~((@) (f (SUC n)) IN f (SUC (SUC n))) /\
                   (!u.
                        u SUBSET f (SUC (SUC n)) /\ u HAS_SIZE N
                        ==> C ((@) (f (SUC n)) INSERT u) = c)) [22]
      proof
        let c n be num;
        assume !u.
                   u SUBSET f (SUC n) /\ u HAS_SIZE N
                   ==> C ((@) (f n) INSERT u) = c [23];
        assume ~((@) (f n) IN f (SUC n)) [24];
        assume f (SUC n) SUBSET f n [25];
        assume INFINITE (f (SUC n)) [26];
        assume f n SUBSET s [27];
        !t. t HAS_SIZE SUC N ==> t SUBSET f (SUC n) ==> C t <= M [28]
        proof
          let t be A->bool;
          assume t HAS_SIZE SUC N [29];
          assume t SUBSET f (SUC n) [30];
          s SUBSET s [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC SUBSET_REFL),5,4,3,8,7,27,26,25,24,23,30,29;
          t SUBSET s [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (then_ (MATCH_MP_TAC SUBSET_TRANS)
     (FIRST_ASSUM
        (fun th ->
           thenl_ (then_ (EXISTS_TAC (rand (concl th))) CONJ_TAC)
             [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])))),5,4,3,8,7,27,26,25,24,23,30,29,31;
          t SUBSET s /\ t HAS_SIZE SUC N [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,27,26,25,24,23,30,29,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,27,26,25,24,23,30,29,33;
        !t. t SUBSET f (SUC n) /\ t HAS_SIZE SUC N ==> C t <= M [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,8,7,27,26,25,24,23,28;
        INFINITE (f (SUC n)) /\
        (!t. t SUBSET f (SUC n) /\ t HAS_SIZE SUC N ==> C t <= M) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,27,26,25,24,23,26,34;
        ?t c.
            INFINITE t /\
            t SUBSET f (SUC n) /\
            ~((@) (f (SUC n)) IN t) /\
            (!u.
                 u SUBSET t /\ u HAS_SIZE N
                 ==> C ((@) (f (SUC n)) INSERT u) = c) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,27,26,25,24,23,35;
        ?c.
            INFINITE
            (@t.
                 ?c.
                     INFINITE t /\
                     t SUBSET f (SUC n) /\
                     ~((@) (f (SUC n)) IN t) /\
                     (!u.
                          u SUBSET t /\ u HAS_SIZE N
                          ==> C ((@) (f (SUC n)) INSERT u) = c)) /\
            (@t.
                 ?c.
                     INFINITE t /\
                     t SUBSET f (SUC n) /\
                     ~((@) (f (SUC n)) IN t) /\
                     (!u.
                          u SUBSET t /\ u HAS_SIZE N
                          ==> C ((@) (f (SUC n)) INSERT u) = c)) SUBSET
            f (SUC n) /\
            ~((@) (f (SUC n)) IN
              (@t.
                   ?c.
                       INFINITE t /\
                       t SUBSET f (SUC n) /\
                       ~((@) (f (SUC n)) IN t) /\
                       (!u.
                            u SUBSET t /\ u HAS_SIZE N
                            ==> C ((@) (f (SUC n)) INSERT u) = c))) /\
            (!u.
                 u SUBSET
                 (@t.
                      ?c.
                          INFINITE t /\
                          t SUBSET f (SUC n) /\
                          ~((@) (f (SUC n)) IN t) /\
                          (!u.
                               u SUBSET t /\ u HAS_SIZE N
                               ==> C ((@) (f (SUC n)) INSERT u) = c)) /\
                 u HAS_SIZE N
                 ==> C ((@) (f (SUC n)) INSERT u) = c) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,27,26,25,24,23,36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "SUC n")))),5,4,3,8,7,27,26,25,24,23,37;
      (f 0 SUBSET s /\
       (?c.
            INFINITE (f (SUC 0)) /\
            f (SUC 0) SUBSET f 0 /\
            ~((@) (f 0) IN f (SUC 0)) /\
            (!u.
                 u SUBSET f (SUC 0) /\ u HAS_SIZE N
                 ==> C ((@) (f 0) INSERT u) = c))) /\
      (!n.
           f n SUBSET s /\
           (?c.
                INFINITE (f (SUC n)) /\
                f (SUC n) SUBSET f n /\
                ~((@) (f n) IN f (SUC n)) /\
                (!u.
                     u SUBSET f (SUC n) /\ u HAS_SIZE N
                     ==> C ((@) (f n) INSERT u) = c))
           ==> f (SUC n) SUBSET s /\
               (?c.
                    INFINITE (f (SUC (SUC n))) /\
                    f (SUC (SUC n)) SUBSET f (SUC n) /\
                    ~((@) (f (SUC n)) IN f (SUC (SUC n))) /\
                    (!u.
                         u SUBSET f (SUC (SUC n)) /\ u HAS_SIZE N
                         ==> C ((@) (f (SUC n)) INSERT u) = c))) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),5,4,3,8,7,9,13,14,22;
      !n.
          f n SUBSET s /\
          (?c.
               INFINITE (f (SUC n)) /\
               f (SUC n) SUBSET f n /\
               ~((@) (f n) IN f (SUC n)) /\
               (!u.
                    u SUBSET f (SUC n) /\ u HAS_SIZE N
                    ==> C ((@) (f n) INSERT u) = c)) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),5,4,3,8,7,38;
      (!n. ~((@) (f n) IN f (SUC n)))
      ==> (!n. f (SUC n) SUBSET f n)
      ==> (!n. INFINITE (f (SUC n)))
      ==> (!n. f n SUBSET s)
      ==> (!n.
               ?c.
                   !u.
                       u SUBSET f (SUC n) /\ u HAS_SIZE N
                       ==> C ((@) (f n) INSERT u) = c)
      ==> (?t x col.
               (!n. col n <= M) /\
               (!n. t n SUBSET s) /\
               (!n. t (SUC n) SUBSET t n) /\
               (!n. ~(x n IN t n)) /\
               (!n. x (SUC n) IN t n) /\
               (!n. x n IN s) /\
               (!n u.
                    u SUBSET t n /\ u HAS_SIZE N
                    ==> C (x n INSERT u) = col n)) [40]
      proof
        assume !n. ~((@) (f n) IN f (SUC n)) [41];
        assume !n. f (SUC n) SUBSET f n [42];
        assume !n. INFINITE (f (SUC n)) [43];
        assume !n. f n SUBSET s [44];
        !col.
            (!n u.
                 u SUBSET f (SUC n) /\ u HAS_SIZE N
                 ==> C ((@) (f n) INSERT u) = col n)
            ==> (?t x col.
                     (!n. col n <= M) /\
                     (!n. t n SUBSET s) /\
                     (!n. t (SUC n) SUBSET t n) /\
                     (!n. ~(x n IN t n)) /\
                     (!n. x (SUC n) IN t n) /\
                     (!n. x n IN s) /\
                     (!n u.
                          u SUBSET t n /\ u HAS_SIZE N
                          ==> C (x n INSERT u) = col n)) [45]
        proof
          let col be num->num;
          assume !n u.
                     u SUBSET f (SUC n) /\ u HAS_SIZE N
                     ==> C ((@) (f n) INSERT u) = col n [46];
          !n. col n <= M [47]
          proof
            let n be num;
            !t. t SUBSET f (SUC n) /\ t HAS_SIZE N ==> col n <= M [48]
            proof
              let t be A->bool;
              t HAS_SIZE N
              ==> t SUBSET f (SUC n)
              ==> C ((@) (f n) INSERT t) = col n
              ==> col n <= M [49]
              proof
                assume t HAS_SIZE N [50];
                assume t SUBSET f (SUC n) [51];
                INFINITE (f 0) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50;
                !n'. INFINITE (f n') ==> INFINITE (f (SUC n')) [53]
                proof
                  let n' be num;
                  assume INFINITE (f n') [54];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46,51,50,54;
                !n. INFINITE (f n) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,8,7,44,43,42,41,46,51,50,52,53;
                INFINITE (f n) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,3,8,7,44,43,42,41,46,51,50,55;
                (@) (f n) IN f n [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,51,50,56;
                ?n'. (@) (f n) IN f n' [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,4,3,8,7,44,43,42,41,46,51,50,57;
                (@) (f n) IN s [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,41,46,51,50,58;
                t SUBSET f (SUC n) /\ f (SUC n) SUBSET s [60]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50;
                ?t'. t SUBSET t' /\ t' SUBSET s [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f(SUC n):A->bool")),5,4,3,8,7,44,43,42,41,46,51,50,60;
                t SUBSET s [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),5,4,3,8,7,44,43,42,41,46,51,50,61;
                (@) (f n) IN s /\ t SUBSET s [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,51,50,59,62;
                (@) (f n) INSERT t SUBSET s [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET]),5,4,3,8,7,44,43,42,41,46,51,50,63;
                (@) (f n) IN t ==> (@) (f n) IN f (SUC n) [65]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) MATCH_ACCEPT_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,46,51,50;
                ~ ~((@) (f n) IN t) ==> ~ ~((@) (f n) IN f (SUC n)) [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,8,7,44,43,42,46,51,50,65;
                ~((@) (f n) IN f (SUC n)) ==> ~((@) (f n) IN t) [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,4,3,8,7,44,43,42,46,51,50,66;
                (!n. ~((@) (f n) IN f (SUC n))) ==> ~((@) (f n) IN t) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),5,4,3,8,7,44,43,42,46,51,50,67;
                ~((@) (f n) IN t) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. ~(((@)(f n):A) IN (f(SUC n)))")),5,4,3,8,7,44,43,42,41,46,51,50,68;
                ~((@) (f n) IN t) /\ t HAS_SIZE N [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50,69;
                (@) (f n) INSERT t HAS_SIZE SUC N [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_INSERT),5,4,3,8,7,44,43,42,41,46,51,50,70;
                (@) (f n) INSERT t SUBSET s /\
                (@) (f n) INSERT t HAS_SIZE SUC N [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,51,50,64,71;
                C ((@) (f n) INSERT t) <= M [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,44,43,42,41,46,51,50,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,3,8,7,44,43,42,41,46,51,50,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC th))),5,4,3,8,7,44,43,42,41,46,49;
            (!n'. ?t. t SUBSET f (SUC n) /\ t HAS_SIZE n')
            ==> col n <= M [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) (CHOOSE_THEN MP_TAC) (SPEC (parse_term "N:num")))),5,4,3,8,7,44,43,42,41,46,48;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP INFINITE_FINITE_CHOICE))
     (SPEC (parse_term "n:num")))),5,4,3,8,7,44,43,42,41,46,74;
          !n. f (SUC n) SUBSET s [75]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46;
          !n. f (SUC (SUC n)) SUBSET f (SUC n) [76]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46;
          !n. (@) (f (SUC n)) IN f (SUC n) [77]
          proof
            let n be num;
            INFINITE (f (SUC n)) [78]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,78;
          (@) s IN s [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,4;
          (@) (f 0) IN s [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,79;
          !n. (@) (f n) IN s ==> (@) (f (SUC n)) IN s [81]
          proof
            let n be num;
            assume (@) (f n) IN s [82];
            INFINITE (f (SUC n)) [83]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,82;
            (@) (f (SUC n)) IN f (SUC n) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,82,83;
            ?n'. (@) (f (SUC n)) IN f n' [85]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),5,4,3,8,7,44,43,42,41,46,82,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,41,46,82,85;
          !n. (@) (f n) IN s [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,8,7,44,43,42,41,46,80,81;
          (!n. f (SUC n) SUBSET s) /\
          (!n. f (SUC (SUC n)) SUBSET f (SUC n)) /\
          (!n. ~((@) (f n) IN f (SUC n))) /\
          (!n. (@) (f (SUC n)) IN f (SUC n)) /\
          (!n. (@) (f n) IN s) /\
          (!n u.
               u SUBSET f (SUC n) /\ u HAS_SIZE N
               ==> C ((@) (f n) INSERT u) = col n) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),5,4,3,8,7,44,43,42,41,46,75,76,41,77,86,46;
          (!n. col n <= M) /\
          (!n. f (SUC n) SUBSET s) /\
          (!n. f (SUC (SUC n)) SUBSET f (SUC n)) /\
          (!n. ~((@) (f n) IN f (SUC n))) /\
          (!n. (@) (f (SUC n)) IN f (SUC n)) /\
          (!n. (@) (f n) IN s) /\
          (!n u.
               u SUBSET f (SUC n) /\ u HAS_SIZE N
               ==> C ((@) (f n) INSERT u) = col n) [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,47,87;
          ?col.
              (!n. col n <= M) /\
              (!n. f (SUC n) SUBSET s) /\
              (!n. f (SUC (SUC n)) SUBSET f (SUC n)) /\
              (!n. ~((@) (f n) IN f (SUC n))) /\
              (!n. (@) (f (SUC n)) IN f (SUC n)) /\
              (!n. (@) (f n) IN s) /\
              (!n u.
                   u SUBSET f (SUC n) /\ u HAS_SIZE N
                   ==> C ((@) (f n) INSERT u) = col n) [89]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "col:num->num")),5,4,3,8,7,44,43,42,41,46,88;
          ?col.
              (!n. col n <= M) /\
              (!n. (\n. f (SUC n)) n SUBSET s) /\
              (!n. (\n. f (SUC n)) (SUC n) SUBSET (\n. f (SUC n)) n) /\
              (!n. ~((\n. (@) (f n)) n IN (\n. f (SUC n)) n)) /\
              (!n. (\n. (@) (f n)) (SUC n) IN (\n. f (SUC n)) n) /\
              (!n. (\n. (@) (f n)) n IN s) /\
              (!n u.
                   u SUBSET (\n. f (SUC n)) n /\ u HAS_SIZE N
                   ==> C ((\n. (@) (f n)) n INSERT u) = col n) [90]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,8,7,44,43,42,41,46,89;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\n:num. f(SUC n):A->bool"; parse_term "\\n:num. (@)(f n):A"]),5,4,3,8,7,44,43,42,41,46,90;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "col:num->num")) (CONV_RULE SKOLEM_CONV))),5,4,3,8,7,44,43,42,41,45;
      (!n. f n SUBSET s) /\
      (!n. INFINITE (f (SUC n))) /\
      (!n. f (SUC n) SUBSET f n) /\
      (!n. ~((@) (f n) IN f (SUC n))) /\
      (!n.
           ?c.
               !u.
                   u SUBSET f (SUC n) /\ u HAS_SIZE N
                   ==> C ((@) (f n) INSERT u) = c)
      ==> (?t x col.
               (!n. col n <= M) /\
               (!n. t n SUBSET s) /\
               (!n. t (SUC n) SUBSET t n) /\
               (!n. ~(x n IN t n)) /\
               (!n. x (SUC n) IN t n) /\
               (!n. x n IN s) /\
               (!n u.
                    u SUBSET t n /\ u HAS_SIZE N
                    ==> C (x n INSERT u) = col n)) [91]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL (CONJUNCTS_THEN2 ASSUME_TAC) MP_TAC)),5,4,3,8,7,40;
      (!n.
           f n SUBSET s /\
           (?c.
                INFINITE (f (SUC n)) /\
                f (SUC n) SUBSET f n /\
                ~((@) (f n) IN f (SUC n)) /\
                (!u.
                     u SUBSET f (SUC n) /\ u HAS_SIZE N
                     ==> C ((@) (f n) INSERT u) = c)))
      ==> (?t x col.
               (!n. col n <= M) /\
               (!n. t n SUBSET s) /\
               (!n. t (SUC n) SUBSET t n) /\
               (!n. ~(x n IN t n)) /\
               (!n. x (SUC n) IN t n) /\
               (!n. x n IN s) /\
               (!n u.
                    u SUBSET t n /\ u HAS_SIZE N
                    ==> C (x n INSERT u) = col n)) [92]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; FORALL_AND_THM]),5,4,3,8,7,91;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. (f n) SUBSET (s:A->bool) /\\\n    ?c. INFINITE(f(SUC n)) /\\ f(SUC n) SUBSET (f n) /\\\n        ~(((@)(f n)) IN (f(SUC n))) /\\\n        !u. u SUBSET (f(SUC n)) /\\ u HAS_SIZE N ==>\n          (C(((@)(f n)) INSERT u) = c:num)")
  MP_TAC),5,4,3,8,7,39,92;
    (?fn.
    fn 0 = s /\
    (!n.
    fn (SUC n) =
    (@t.
         ?c.
             INFINITE t /\
             t SUBSET fn n /\
             ~((@) (fn n) IN t) /\
             (!u.
                  u SUBSET t /\ u HAS_SIZE N
                  ==> C ((@) (fn n) INSERT u) = c))))
    ==> (?t x col.
    (!n. col n <= M) /\
    (!n. t n SUBSET s) /\
    (!n. t (SUC n) SUBSET t n) /\
    (!n. ~(x n IN t n)) /\
    (!n. x (SUC n) IN t n) /\
    (!n. x n IN s) /\
    (!n u. u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n)) [93]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:num->(A->bool)") STRIP_ASSUME_TAC)),5,4,3,6;
    (?!fn.
    fn 0 = s /\
    (!n.
    fn (SUC n) =
    (\s n.
         @t.
             ?c.
                 INFINITE t /\
                 t SUBSET s /\
                 ~((@) s IN t) /\
                 (!u.
                      u SUBSET t /\ u HAS_SIZE N
                      ==> C ((@) s INSERT u) = c))
    (fn n)
    n))
    ==> (?t x col.
    (!n. col n <= M) /\
    (!n. t n SUBSET s) /\
    (!n. t (SUC n) SUBSET t n) /\
    (!n. ~(x n IN t n)) /\
    (!n. x (SUC n) IN t n) /\
    (!n. x n IN s) /\
    (!n u. u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n)) [94]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC BETA_RULE) EXISTENCE))),5,4,3,93;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "s:A->bool";
     parse_term
       "\\s (n:num). @t:A->bool. ?c:num.\n      INFINITE(t) /\\\n      t SUBSET s /\\\n      ~(((@) s) IN t) /\\\n      !u. u SUBSET t /\\ u HAS_SIZE N ==> (C(((@) s) INSERT u) = c)"]
     num_Axiom)),5,4,3,94;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RAMSEY_LEMMA3 = Miz3_inline.prove(
 `(!C s. INFINITE(s:A->bool) /\
             (!t. t SUBSET s /\ t HAS_SIZE (SUC N) ==> C(t) <= M)
             ==> ?t x col. (!n. col n <= M) /\
                           (!n. (t n) SUBSET s) /\
                           (!n. t(SUC n) SUBSET (t n)) /\
                           (!n. ~((x n) IN (t n))) /\
                           (!n. x(SUC n) IN (t n)) /\
                           (!n. (x n) IN s) /\
                           (!n u. u SUBSET (t n) /\ u HAS_SIZE N
                                  ==> (C((x n) INSERT u) = col n)))
  ==> !C s. INFINITE(s:A->bool) /\
            (!t. t SUBSET s /\ t HAS_SIZE (SUC N) ==> C(t) <= M)
            ==> ?t c. INFINITE(t) /\ t SUBSET s /\
                      (!u. u SUBSET t /\ u HAS_SIZE (SUC N) ==> (C(u) = c))`,
  ("@binding:100/ramsey.ml:1185:4:RAMSEY_LEMMA3:0", {miz|parameter M N be num;
(!C (s :A->bool).
     INFINITE (s :A->bool) /\
     (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N ==> C t <= M)
     ==> (?t x col.
              (!n. col n <= M) /\
              (!n. t n SUBSET (s :A->bool)) /\
              (!n. t (SUC n) SUBSET t n) /\
              (!n. ~(x n IN t n)) /\
              (!n. x (SUC n) IN t n) /\
              (!n. x n IN (s :A->bool)) /\
              (!n u.
                   u SUBSET t n /\ u HAS_SIZE N
                   ==> C (x n INSERT u) = col n)))
==> (!C (s :A->bool).
         INFINITE (s :A->bool) /\
         (!t. t SUBSET (s :A->bool) /\ t HAS_SIZE SUC N ==> C t <= M)
         ==> (?t c.
                  INFINITE t /\
                  t SUBSET (s :A->bool) /\
                  (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c))) [1]
proof
  !s C.
      (!(t :A->bool). t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
      ==> INFINITE s
      ==> (!C s.
               INFINITE s /\
               (!(t :A->bool).
                t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
               ==> (?t x col.
                        (!n. col n <= M) /\
                        (!n. t n SUBSET s) /\
                        (!n. t (SUC n) SUBSET t n) /\
                        (!n. ~(x n IN t n)) /\
                        (!n. x (SUC n) IN t n) /\
                        (!n. x n IN s) /\
                        (!n u.
                             u SUBSET t n /\ u HAS_SIZE N
                             ==> C (x n INSERT u) = col n)))
      ==> (?(t :A->bool).
           ?c.
               INFINITE t /\
               t SUBSET s /\
               (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [2]
  proof
    let s be A->bool;
    let C be (A->bool)->num;
    assume !t. t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M [3];
    assume INFINITE s [4];
    !t.
    (?x col.
    (!n. col n <= M) /\
    (!n. t n SUBSET s) /\
    (!n. t (SUC n) SUBSET t n) /\
    (!n. ~(x n IN t n)) /\
    (!n. x (SUC n) IN t n) /\
    (!n. x n IN s) /\
    (!n u. u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n))
    ==> (?t c.
       INFINITE t /\
       t SUBSET s /\
       (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [5]
    proof
      let t be num->A->bool;
      !x.
          (?col.
               (!n. col n <= M) /\
               (!n. t n SUBSET s) /\
               (!n. t (SUC n) SUBSET t n) /\
               (!n. ~(x n IN t n)) /\
               (!n. x (SUC n) IN t n) /\
               (!n. x n IN s) /\
               (!n u.
                    u SUBSET t n /\ u HAS_SIZE N
                    ==> C (x n INSERT u) = col n))
          ==> (?t c.
                   INFINITE t /\
                   t SUBSET s /\
                   (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [6]
      proof
        let x be num->A;
        !col.
            (!n u.
                 u SUBSET t n /\ u HAS_SIZE N
                 ==> C (x n INSERT u) = col n)
            ==> (!n. x n IN s)
            ==> (!n. x (SUC n) IN t n)
            ==> (!n. ~(x n IN t n))
            ==> (!n. t (SUC n) SUBSET t n)
            ==> (!n. t n SUBSET s)
            ==> (!n. col n <= M)
            ==> (?t c.
                     INFINITE t /\
                     t SUBSET s /\
                     (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [7]
        proof
          let col be num->num;
          assume !n u.
                     u SUBSET t n /\ u HAS_SIZE N
                     ==> C (x n INSERT u) = col n [8];
          assume !n. x n IN s [9];
          assume !n. x (SUC n) IN t n [10];
          assume !n. ~(x n IN t n) [11];
          assume !n. t (SUC n) SUBSET t n [12];
          assume !n. t n SUBSET s [13];
          assume !n. col n <= M [14];
          !c.
              (?t.
                   t SUBSET (:num) /\
                   INFINITE t /\
                   (!n. n IN t ==> col n = c))
              ==> (?t c.
                       INFINITE t /\
                       t SUBSET s /\
                       (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [15]
          proof
            let c be num;
            !t.
                (!n. n IN t ==> col n = c)
                ==> INFINITE t
                ==> t SUBSET (:num)
                ==> (?t c.
                         INFINITE t /\
                         t SUBSET s /\
                         (!u.
                              u SUBSET t /\ u HAS_SIZE SUC N
                              ==> C u = c)) [16]
            proof
              let t be num->bool;
              assume !n. n IN (t :num->bool) ==> col n = c [17];
              assume INFINITE (t :num->bool) [18];
              assume (t :num->bool) SUBSET (:num) [19];
              !n m.
                  m <= n
                  ==> (t :num->A->bool) n SUBSET (t :num->A->bool) m [20]
              proof
                let n m be num;
                !d.
                    (t :num->A->bool) (m + d) SUBSET
                    (t :num->A->bool) m [21]
                proof
                  let d be num;
                  (t :num->A->bool) (m + 0) SUBSET (t :num->A->bool) m [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL]),4,3,14,13,12,11,10,9,8,19,18,17;
                  !d.
                      (t :num->A->bool) (m + d) SUBSET
                      (t :num->A->bool) m
                      ==> (t :num->A->bool) (m + SUC d) SUBSET
                          (t :num->A->bool) m [23]
                  proof
                    let d be num;
                    assume (t :num->A->bool) (m + d) SUBSET
                           (t :num->A->bool) m [24];
                    (t :num->A->bool) (SUC (m + d)) SUBSET
                    (t :num->A->bool) (m + d) /\
                    (t :num->A->bool) (m + d) SUBSET
                    (t :num->A->bool) m [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,24;
                    ?t'.
                        (t :num->A->bool) (SUC (m + d)) SUBSET t' /\
                        t' SUBSET (t :num->A->bool) m [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t(m + d):A->bool")),4,3,14,13,12,11,10,9,8,19,18,17,24,25;
                    (t :num->A->bool) (SUC (m + d)) SUBSET
                    (t :num->A->bool) m [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,3,14,13,12,11,10,9,8,19,18,17,24,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL]),4,3,14,13,12,11,10,9,8,19,18,17,24,27;
                  !d.
                      (t :num->A->bool) (m + d) SUBSET
                      (t :num->A->bool) m [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,14,13,12,11,10,9,8,19,18,17,22,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),4,3,14,13,12,11,10,9,8,19,18,17,28;
                (?d. n = m + d)
                ==> (t :num->A->bool) n SUBSET (t :num->A->bool) m [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_EQ_EXISTS]),4,3,14,13,12,11,10,9,8,19,18,17,29;
              !m n.
                  m <= n
                  ==> (t :num->A->bool) n SUBSET (t :num->A->bool) m [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,20;
              (!m n.
                   m <= n
                   ==> (t :num->A->bool) n SUBSET (t :num->A->bool) m)
              ==> INFINITE (IMAGE x (t :num->bool)) /\
                  IMAGE x (t :num->bool) SUBSET s /\
                  (!u.
                       u SUBSET IMAGE x (t :num->bool) /\
                       u HAS_SIZE SUC N
                       ==> C u = c) [31]
              proof
                assume !m n.
                           m <= n
                           ==> (t :num->A->bool) n SUBSET
                               (t :num->A->bool) m [32];
                !n m. m < n ==> x n IN (t :num->A->bool) m [33]
                proof
                  let n m be num;
                  !d. x (m + d + 1) IN (t :num->A->bool) m [34]
                  proof
                    let d be num;
                    x (m + d + 1) IN (t :num->A->bool) (m + d) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM ADD1; ADD_CLAUSES]),4,3,14,13,12,11,10,9,8,19,18,17,32;
                    (!x.
                         x IN (t :num->A->bool) (m + d)
                         ==> x IN (t :num->A->bool) m)
                    ==> x (m + d + 1) IN (t :num->A->bool) m [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,35;
                    (m <= m + d
                     ==> (t :num->A->bool) (m + d) SUBSET
                         (t :num->A->bool) m)
                    ==> x (m + d + 1) IN (t :num->A->bool) m [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_EQ_ADD; SUBSET]),4,3,14,13,12,11,10,9,8,19,18,17,32,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "m + d"]))),4,3,14,13,12,11,10,9,8,19,18,17,32,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC) (MATCH_MP LESS_ADD_1))),4,3,14,13,12,11,10,9,8,19,18,17,32,34;
                !m n. m < n ==> x n IN (t :num->A->bool) m [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,33;
                (!m n. m < n ==> x n IN (t :num->A->bool) m)
                ==> INFINITE (IMAGE x (t :num->bool)) /\
                    IMAGE x (t :num->bool) SUBSET s /\
                    (!u.
                         u SUBSET IMAGE x (t :num->bool) /\
                         u HAS_SIZE SUC N
                         ==> C u = c) [39]
                proof
                  assume !m n. m < n ==> x n IN (t :num->A->bool) m [40];
                  !m n. (x m = x n) = m = n [41]
                  proof
                    let m n be num;
                    m = n ==> x m = x n ==> m = n [42]
                    proof
                      assume m = n [43];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,43;
                    m < n ==> x m = x n ==> m = n [44]
                    proof
                      assume m < n [45];
                      x m = x n ==> m = n [46]
                      proof
                        assume x m = x n [47];
                        x m IN (t :num->A->bool) m ==> m = n [48]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45;
                        x m = x n
                        ==> x n IN (t :num->A->bool) m
                        ==> m = n [49]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,48;
                        x n IN (t :num->A->bool) m ==> m = n [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,47,49;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,47,50;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,46;
                    n < m ==> x m = x n ==> m = n [51]
                    proof
                      assume n < m [52];
                      x m = x n ==> m = n [53]
                      proof
                        assume x m = x n [54];
                        x m IN (t :num->A->bool) n ==> m = n [55]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,54;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,54,55;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,53;
                    x m = x n ==> m = n [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LESS_LESS_CASES)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,42,44,51;
                    x n = x n [57]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REFL_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40;
                    m = n ==> x m = x n [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,56,58;
                  (!m n. (x m = x n) = m = n)
                  ==> INFINITE (IMAGE x (t :num->bool)) /\
                      IMAGE x (t :num->bool) SUBSET s /\
                      (!u.
                           u SUBSET IMAGE x (t :num->bool) /\
                           u HAS_SIZE SUC N
                           ==> C u = c) [59]
                  proof
                    assume !m n. (x m = x n) = m = n [60];
                    !x' y. x x' = x y ==> x' = y [61]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,17,32,40,60;
                    INFINITE (t :num->bool)
                    ==> INFINITE (IMAGE x (t :num->bool)) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE_INJ),4,3,14,13,12,11,10,9,8,19,17,32,40,60,61;
                    INFINITE (IMAGE x (t :num->bool)) [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "INFINITE(t:num->bool)")),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,62;
                    !x'.
                        (?x''. x' = x x'' /\ x'' IN (t :num->bool))
                        ==> x' IN s [64]
                    proof
                      let x' be A;
                      !x''. x x'' IN s [65]
                      proof
                        let x'' be num;
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN ((o) SUBST1_TAC CONJUNCT1))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,65;
                    !x'.
                        (?x''. x' = x x'' /\ x'' IN (t :num->bool))
                        ==> x' IN s [66]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,64;
                    IMAGE x (t :num->bool) SUBSET s [67]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,66;
                    !u.
                        u SUBSET IMAGE x (t :num->bool) /\
                        u HAS_SIZE SUC N
                        ==> C u = c [68]
                    proof
                      let u be A->bool;
                      u HAS_SIZE SUC N
                      ==> u SUBSET IMAGE x (t :num->bool)
                      ==> u SUBSET IMAGE x (t :num->bool) /\
                          u HAS_SIZE SUC N
                      ==> C u = c [69]
                      proof
                        assume u HAS_SIZE SUC N [70];
                        assume u SUBSET IMAGE x (t :num->bool) [71];
                        !v n.
                            u = x n INSERT v /\
                            (!y. y IN v ==> (?m. y = x m /\ n < m))
                            ==> C u = c [72]
                        proof
                          let v be A->bool;
                          let n be num;
                          (!y. y IN v ==> (?m. y = x m /\ n < m))
                          ==> u = x n INSERT v
                          ==> C u = c [73]
                          proof
                            assume !y.
                                       y IN v
                                       ==> (?m. y = x m /\ n < m) [74];
                            assume u = x n INSERT v [75];
                            !x'.
                                x' IN (t :num->bool)
                                ==> n = x'
                                ==> n IN (t :num->bool) [76]
                            proof
                              let x' be num;
                              assume x' IN (t :num->bool) [77];
                              assume n = x' [78];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,78,77;
                            (?x. n = x /\ x IN (t :num->bool))
                            ==> n IN (t :num->bool) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,76;
                            (x n IN u
                             ==> (?x'.
                                      x n = x x' /\
                                      x' IN (t :num->bool)))
                            ==> n IN (t :num->bool) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,79;
                            (!x'.
                                 x' IN u
                                 ==> (?x''.
                                          x' = x x'' /\
                                          x'' IN (t :num->bool)))
                            ==> n IN (t :num->bool) [81]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(x:num->A) n")))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,80;
                            u SUBSET IMAGE x (t :num->bool)
                            ==> n IN (t :num->bool) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,81;
                            n IN (t :num->bool) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "u SUBSET (IMAGE (x:num->A) t)")),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,82;
                            col n = c [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,83;
                            c = col n [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,84;
                            !x'. x' IN v ==> x' IN (t :num->A->bool) n [86]
                            proof
                              let x' be A;
                              !m.
                                  n < m
                                  ==> x' = x m
                                  ==> x' IN (t :num->A->bool) n [87]
                              proof
                                let m be num;
                                assume n < m [88];
                                assume x' = x m [89];
                                x m IN (t :num->A->bool) n [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,89,88,88;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,89,88,90;
                              (?m. x' = x m /\ n < m)
                              ==> x' IN (t :num->A->bool) n [91]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,87;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,91;
                            !x. x IN v ==> x IN (t :num->A->bool) n [92]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,86;
                            v SUBSET (t :num->A->bool) n [93]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,92;
                            !x'. x' IN v ==> ~(x' = x n) [94]
                            proof
                              let x' be A;
                              !m. n = m ==> n < m ==> F [95]
                              proof
                                let m be num;
                                assume n = m [96];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LESS_REFL]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,96;
                              ~(?m. n = m /\ n < m) [97]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,95;
                              (?m. x n = x m /\ n < m) ==> F [98]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,97;
                              ~(x n IN v) [99]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,98;
                              x' = x n ==> ~(x' IN v) [100]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,99;
                              ~ ~(x' = x n) ==> ~(x' IN v) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,100;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,101;
                            !x'. x' IN v ==> ~(x' = x n) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,94;
                            v = v DELETE x n [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION; IN_DELETE; TAUT (parse_term "(a <=> a /\\ b) <=> a ==> b")]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,102;
                            v = (x n INSERT v) DELETE x n [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DELETE_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,103;
                            v = u DELETE x n [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,104;
                            x n IN u [106]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74;
                            x n IN u /\ u HAS_SIZE SUC N [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,106,70;
                            u DELETE x n HAS_SIZE N [108]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_DELETE),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,107;
                            v HAS_SIZE N [109]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "v = u DELETE ((x:num->A) n)") SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,105,108;
                            v SUBSET (t :num->A->bool) n /\
                            v HAS_SIZE N [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,93,109;
                            C (x n INSERT v) = col n [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,110;
                            C (x n INSERT v) = c [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "c = (col:num->num) n") SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,85,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,112;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN STRIP_ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,73;
                        (?n v.
                             u = x n INSERT v /\
                             (!y. y IN v ==> (?m. y = x m /\ n < m)))
                        ==> C u = c [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "v:A->bool") MP_TAC))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,72;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP IMAGE_WOP_LEMMA))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,113;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,63,67,68;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. ((x:num->A) m = x n) <=> (m = n)") ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,41,59;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> (x n:A) IN (t m)") ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,38,39;
              INFINITE (IMAGE x (t :num->bool)) /\
              IMAGE x (t :num->bool) SUBSET s /\
              (!u.
                   u SUBSET IMAGE x (t :num->bool) /\ u HAS_SIZE SUC N
                   ==> C u = c) [114] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> (t n:A->bool) SUBSET (t m)")
  ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,30,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "IMAGE (x:num->A) t"; parse_term "c:num"]),4,3,14,13,12,11,10,9,8,19,18,17,114;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->bool") STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,16;
          (?c t.
               t SUBSET (:num) /\
               INFINITE t /\
               (!n. n IN t ==> col n = c))
          ==> (?t c.
                   INFINITE t /\
                   t SUBSET s /\
                   (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [115]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num") MP_TAC)),4,3,14,13,12,11,10,9,8,15;
          (INFINITE (:num) /\ (!n. n IN (:num) ==> col n <= M)
           ==> (?c t.
                    t SUBSET (:num) /\
                    INFINITE t /\
                    (!n. n IN t ==> col n = c)))
          ==> (?t c.
                   INFINITE t /\
                   t SUBSET s /\
                   (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [116]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [num_INFINITE]),4,3,14,13,12,11,10,9,8,115;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "M:num";
     parse_term "col:num->num";
     parse_term "UNIV:num->bool"] COLOURING_LEMMA)),4,3,14,13,12,11,10,9,8,116;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "col:num->num") STRIP_ASSUME_TAC)),4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num->A") MP_TAC)),4,3,6;
    (?t x col.
    (!n. col n <= M) /\
    (!n. t n SUBSET s) /\
    (!n. t (SUC n) SUBSET t n) /\
    (!n. ~(x n IN t n)) /\
    (!n. x (SUC n) IN t n) /\
    (!n. x n IN s) /\
    (!n u. u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [117]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->(A->bool)") MP_TAC)),4,3,5;
    (INFINITE s /\ (!t. t SUBSET s /\ t HAS_SIZE SUC N ==> C t <= M)
    ==> (?t x col.
    (!n. col n <= M) /\
    (!n. t n SUBSET s) /\
    (!n. t (SUC n) SUBSET t n) /\
    (!n. ~(x n IN t n)) /\
    (!n. x (SUC n) IN t n) /\
    (!n. x n IN s) /\
    (!n u. u SUBSET t n /\ u HAS_SIZE N ==> C (x n INSERT u) = col n)))
    ==> (?t c.
    INFINITE t /\
    t SUBSET s /\
    (!u. u SUBSET t /\ u HAS_SIZE SUC N ==> C u = c)) [118]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,117;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "C:(A->bool)->num"; parse_term "s:A->bool"]))),4,3,118;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (then_ (REPEAT STRIP_TAC)) MP_TAC)),2;
|miz}));;

let RAMSEY = Miz3_inline.prove(
  `!M N C s.
        INFINITE(s:A->bool) /\
        (!t. t SUBSET s /\ t HAS_SIZE N ==> C(t) <= M)
        ==> ?t c. INFINITE(t) /\ t SUBSET s /\
                  (!u. u SUBSET t /\ u HAS_SIZE N ==> (C(u) = c))`,
  ("@binding:100/ramsey.ml:1266:4:RAMSEY:0", {miz|!(M:num) (N:num) (C:(A->bool)->num) (s:A->bool). (INFINITE s /\ (forall t. t SUBSET s /\ t HAS_SIZE N ==> C t <= M)
==> (exists t c.
         INFINITE t /\
         t SUBSET s /\
         (forall u. u SUBSET t /\ u HAS_SIZE N ==> C u = c)))
proof
  let M be num;
  (((!) :(((A->bool)->num)->bool)->bool)
   (\(C :(A->bool)->num).
    (((!) :((A->bool)->bool)->bool)
     (\(s :A->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((INFINITE :(A->bool)->bool) (s :A->bool)))
         (((!) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool)))
              ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((<=) :num->num->bool) ((C :(A->bool)->num) (t :A->bool)))
             (M :num)))))))
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         (((?) :(num->bool)->bool)
          (\(c :num).
           ((((/\) :bool->bool->bool)
             ((INFINITE :(A->bool)->bool) (t :A->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool)))
             (((!) :((A->bool)->bool)->bool)
              (\(u :A->bool).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                    (t :A->bool)))
                  ((((HAS_SIZE) :(A->bool)->num->bool) (u :A->bool))
                   ((NUMERAL :num->num) (_0 :num)))))
                ((((=) :num->num->bool)
                  ((C :(A->bool)->num) (u :A->bool))) (c :num)))))))))))))))) [base]
  proof
    let C be (A->bool)->num;
    let s be A->bool;
    assume INFINITE s /\ (forall t. t SUBSET s /\ t HAS_SIZE 0 ==> C t <= M) [hyp];
    INFINITE s [part] by MESON_TAC, hyp;
    forall t. t SUBSET s /\ t HAS_SIZE 0 ==> C t <= M [part2] by MESON_TAC, hyp;
    INFINITE s /\
    s SUBSET s /\
    (forall u. u SUBSET s /\ u HAS_SIZE 0 ==> C u = C {}) [sufficient]
    proof
      s SUBSET s /\ (forall u. u SUBSET s /\ u = {} ==> C u = C {}) [sufficient2]
      proof
        s SUBSET s [first] by ASM_REWRITE_TAC [SUBSET_REFL];
        now [second]
          let u be A->bool;
          assume u = {} [hyp3];
          thus C u = C {} by ASM_REWRITE_TAC [SUBSET_REFL], hyp3;
        end;
      qed by REPEAT STRIP_TAC, part, part2, first, second;
    qed by ASM_REWRITE_TAC [HAS_SIZE_0], part, part2, sufficient2;
  qed by MAP_EVERY EXISTS_TAC
    [parse_term "s:A->bool"; parse_term "(C:(A->bool)->num) {}"], part, part2, sufficient;
  now [step]
    let N be num;
    assume (((!) :(((A->bool)->num)->bool)->bool)
     (\(C :(A->bool)->num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((INFINITE :(A->bool)->bool) (s :A->bool)))
           (((!) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                 (N :num))))
              ((((<=) :num->num->bool) ((C :(A->bool)->num) (t :A->bool)))
               (M :num)))))))
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           (((?) :(num->bool)->bool)
            (\(c :num).
             ((((/\) :bool->bool->bool)
               ((INFINITE :(A->bool)->bool) (t :A->bool)))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool)))
               (((!) :((A->bool)->bool)->bool)
                (\(u :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                      (t :A->bool)))
                    ((((HAS_SIZE) :(A->bool)->num->bool) (u :A->bool))
                     (N :num))))
                  ((((=) :num->num->bool)
                    ((C :(A->bool)->num) (u :A->bool))) (c :num)))))))))))))))) [hyp4];
    thus (((!) :(((A->bool)->num)->bool)->bool)
     (\(C :(A->bool)->num).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((INFINITE :(A->bool)->bool) (s :A->bool)))
           (((!) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((HAS_SIZE) :(A->bool)->num->bool) (t :A->bool))
                 ((SUC :num->num) (N :num)))))
              ((((<=) :num->num->bool) ((C :(A->bool)->num) (t :A->bool)))
               (M :num)))))))
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           (((?) :(num->bool)->bool)
            (\(c :num).
             ((((/\) :bool->bool->bool)
               ((INFINITE :(A->bool)->bool) (t :A->bool)))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool)))
               (((!) :((A->bool)->bool)->bool)
                (\(u :A->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                      (t :A->bool)))
                    ((((HAS_SIZE) :(A->bool)->num->bool) (u :A->bool))
                     ((SUC :num->num) (N :num)))))
                  ((((=) :num->num->bool)
                    ((C :(A->bool)->num) (u :A->bool))) (c :num)))))))))))))))) by (MAP_EVERY MATCH_MP_TAC [RAMSEY_LEMMA3; RAMSEY_LEMMA2; RAMSEY_LEMMA1] THEN POP_ASSUM MATCH_ACCEPT_TAC), hyp4;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

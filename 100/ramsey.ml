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

let AND1_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:116:4:AND1_THM:0" {miz|!(t1:bool) (t2:bool). (t1:bool) /\ (t2:bool) ==> (t1:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 /\\ t2 ==> t1"));
|miz});;

let AND2_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:118:4:AND2_THM:0" {miz|!(t1:bool) (t2:bool). (t1:bool) /\ (t2:bool) ==> (t2:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 /\\ t2 ==> t2"));
|miz});;

let AND_IMP_INTRO = (Miz3_inline.theorem "@binding:100/ramsey.ml:120:4:AND_IMP_INTRO:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    (t1:bool)
    ==> (t2:bool)
    ==> (t3:bool) = (t1:bool) /\ (t2:bool)
    ==> (t3:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2 t3. t1 ==> t2 ==> t3 = t1 /\\ t2 ==> t3"));
|miz});;

let AND_INTRO_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:122:4:AND_INTRO_THM:0" {miz|!(t1:bool) (t2:bool).
    (t1:bool) ==> (t2:bool) ==> (t1:bool) /\ (t2:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 ==> t2 ==> t1 /\\ t2"));
|miz});;

let BOOL_EQ_DISTINCT = (Miz3_inline.theorem "@binding:100/ramsey.ml:124:4:BOOL_EQ_DISTINCT:0" {miz|~((T:bool) = (F:bool)) /\ ~((F:bool) = (T:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "~(T <=> F) /\\ ~(F <=> T)"));
|miz});;

let EQ_EXPAND = (Miz3_inline.theorem "@binding:100/ramsey.ml:126:4:EQ_EXPAND:0" {miz|!(t1:bool) (t2:bool).
    ((t1:bool) = (t2:bool)) =
    ((t1:bool) /\ (t2:bool) \/ ~(t1:bool) /\ ~(t2:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. (t1 <=> t2) <=> t1 /\\ t2 \\/ ~t1 /\\ ~t2"));
|miz});;

let EQ_IMP_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:128:4:EQ_IMP_THM:0" {miz|!(t1:bool) (t2:bool).
    ((t1:bool) = (t2:bool)) =
    (((t1:bool) ==> (t2:bool)) /\ ((t2:bool) ==> (t1:bool))) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. (t1 <=> t2) <=> (t1 ==> t2) /\\ (t2 ==> t1)"));
|miz});;

let FALSITY = (Miz3_inline.theorem "@binding:100/ramsey.ml:130:4:FALSITY:0" {miz|!(t:bool). (F:bool) ==> (t:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t. F ==> t"));
|miz});;

let F_IMP = (Miz3_inline.theorem "@binding:100/ramsey.ml:132:4:F_IMP:0" {miz|!(t:bool). ~(t:bool) ==> (t:bool) ==> (F:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t. ~t ==> t ==> F"));
|miz});;

let IMP_DISJ_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:134:4:IMP_DISJ_THM:0" {miz|!(t1:bool) (t2:bool).
    ((t1:bool) ==> (t2:bool)) = (~(t1:bool) \/ (t2:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 ==> t2 <=> ~t1 \\/ t2"));
|miz});;

let IMP_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:136:4:IMP_F:0" {miz|!(t:bool). ((t:bool) ==> (F:bool)) ==> ~(t:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t. (t ==> F) ==> ~t"));
|miz});;

let IMP_F_EQ_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:138:4:IMP_F_EQ_F:0" {miz|!(t:bool). ((t:bool) ==> (F:bool)) = (t:bool) = (F:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t. t ==> F <=> (t <=> F)"));
|miz});;

let LEFT_AND_OVER_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:140:4:LEFT_AND_OVER_OR:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t1:bool) /\ ((t2:bool) \/ (t3:bool))) =
    ((t1:bool) /\ (t2:bool) \/ (t1:bool) /\ (t3:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2 t3. t1 /\\ (t2 \\/ t3) <=> t1 /\\ t2 \\/ t1 /\\ t3"));
|miz});;

let LEFT_OR_OVER_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:143:4:LEFT_OR_OVER_AND:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t1:bool) \/ (t2:bool) /\ (t3:bool)) =
    (((t1:bool) \/ (t2:bool)) /\ ((t1:bool) \/ (t3:bool))) [1] by ACCEPT_TAC (TAUT
  (parse_term "!t1 t2 t3. t1 \\/ t2 /\\ t3 <=> (t1 \\/ t2) /\\ (t1 \\/ t3)"));
|miz});;

let NOT_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:146:4:NOT_AND:0" {miz|parameter t be bool;
~((t:bool) /\ ~(t:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "~(t /\\ ~t)"));
|miz});;

let NOT_F = (Miz3_inline.theorem "@binding:100/ramsey.ml:148:4:NOT_F:0" {miz|!(t:bool). ~(t:bool) ==> (t:bool) = (F:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t. ~t ==> (t <=> F)"));
|miz});;

let OR_ELIM_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:150:4:OR_ELIM_THM:0" {miz|!(t:bool) (t1:bool) (t2:bool).
    (t1:bool) \/ (t2:bool)
    ==> ((t1:bool) ==> (t:bool))
    ==> ((t2:bool) ==> (t:bool))
    ==> (t:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t t1 t2. t1 \\/ t2 ==> (t1 ==> t) ==> (t2 ==> t) ==> t"));
|miz});;

let OR_IMP_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:153:4:OR_IMP_THM:0" {miz|!(t1:bool) (t2:bool).
    ((t1:bool) = ((t2:bool) \/ (t1:bool))) = ((t2:bool) ==> (t1:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. (t1 <=> t2 \\/ t1) <=> t2 ==> t1"));
|miz});;

let OR_INTRO_THM1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:155:4:OR_INTRO_THM1:0" {miz|!(t1:bool) (t2:bool). (t1:bool) ==> (t1:bool) \/ (t2:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 ==> t1 \\/ t2"));
|miz});;

let OR_INTRO_THM2 = (Miz3_inline.theorem "@binding:100/ramsey.ml:157:4:OR_INTRO_THM2:0" {miz|!(t1:bool) (t2:bool). (t2:bool) ==> (t1:bool) \/ (t2:bool) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t2 ==> t1 \\/ t2"));
|miz});;

let RIGHT_AND_OVER_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:159:4:RIGHT_AND_OVER_OR:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    (((t2:bool) \/ (t3:bool)) /\ (t1:bool)) =
    ((t2:bool) /\ (t1:bool) \/ (t3:bool) /\ (t1:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2 t3. (t2 \\/ t3) /\\ t1 <=> t2 /\\ t1 \\/ t3 /\\ t1"));
|miz});;

let RIGHT_OR_OVER_AND = (Miz3_inline.theorem "@binding:100/ramsey.ml:162:4:RIGHT_OR_OVER_AND:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t2:bool) /\ (t3:bool) \/ (t1:bool)) =
    (((t2:bool) \/ (t1:bool)) /\ ((t3:bool) \/ (t1:bool))) [1] by ACCEPT_TAC (TAUT
  (parse_term "!t1 t2 t3. t2 /\\ t3 \\/ t1 <=> (t2 \\/ t1) /\\ (t3 \\/ t1)"));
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

let ZERO_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:773:4:ZERO_LESS_EQ:0" {miz|!(n:num). 0 <= (n:num) [1] by ACCEPT_TAC (LE_0);
|miz});;

let LESS_EQ_MONO = (Miz3_inline.theorem "@binding:100/ramsey.ml:775:4:LESS_EQ_MONO:0" {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) <= (SUC:num->num) (n:num)) =
    ((m:num) <= (n:num)) [1] by ACCEPT_TAC (LE_SUC);
|miz});;

let NOT_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:777:4:NOT_LESS:0" {miz|!(m:num) (n:num). ~((m:num) < (n:num)) = ((n:num) <= (m:num)) [1] by ACCEPT_TAC (NOT_LT);
|miz});;

let LESS_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:779:4:LESS_0:0" {miz|!(n:num). 0 < (SUC:num->num) (n:num) [1] by ACCEPT_TAC (LT_0);
|miz});;

let LESS_EQ_REFL = (Miz3_inline.theorem "@binding:100/ramsey.ml:781:4:LESS_EQ_REFL:0" {miz|!(n:num). (n:num) <= (n:num) [1] by ACCEPT_TAC (LE_REFL);
|miz});;

let LESS_EQUAL_ANTISYM = (Miz3_inline.theorem "@binding:100/ramsey.ml:783:4:LESS_EQUAL_ANTISYM:0" {miz|!(m:num) (n:num).
    (m:num) <= (n:num) /\ (n:num) <= (m:num) ==> (m:num) = (n:num) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_ANTISYM))));
|miz});;

let NOT_LESS_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:785:4:NOT_LESS_0:0" {miz|!(m:num). ~((m:num) < 0) [1] by ACCEPT_TAC (GEN_ALL (EQF_ELIM (SPEC_ALL (CONJUNCT1 LT))));
|miz});;

let LESS_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:787:4:LESS_TRANS:0" {miz|!(m:num) (n:num) (p:num).
    (m:num) < (n:num) /\ (n:num) < (p:num) ==> (m:num) < (p:num) [1] by ACCEPT_TAC (LT_TRANS);
|miz});;

let LESS_LEMMA1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:789:4:LESS_LEMMA1:0" {miz|!(m:num) (n:num).
    (m:num) < (SUC:num->num) (n:num)
    ==> (m:num) = (n:num) \/ (m:num) < (n:num) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL (CONJUNCT2 LT)))));
|miz});;

let LESS_SUC_REFL = Miz3_inline.prove(`!n. n < SUC n`,("@binding:100/ramsey.ml:791:4:LESS_SUC_REFL:0", {miz|!(n:num). (n:num) < (SUC:num->num) (n:num) [1] by REWRITE_TAC [LT];
|miz}));;

let FACT_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:793:4:FACT_LESS:0" {miz|!(n:num). 0 < (FACT:num->num) (n:num) [1] by ACCEPT_TAC (FACT_LT);
|miz});;

let LESS_EQ_SUC_REFL = Miz3_inline.prove(`!n. n <= SUC n`,("@binding:100/ramsey.ml:795:4:LESS_EQ_SUC_REFL:0", {miz|!(n:num). (n:num) <= (SUC:num->num) (n:num) [1] by REWRITE_TAC [LE; LE_REFL];
|miz}));;

let LESS_EQ_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:797:4:LESS_EQ_ADD:0" {miz|!(m:num) (n:num). (m:num) <= (m:num) + (n:num) [1] by ACCEPT_TAC (LE_ADD);
|miz});;

let GREATER_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:799:4:GREATER_EQ:0" {miz|!(n:num) (m:num). ((m:num) >= (n:num)) = ((n:num) <= (m:num)) [1] by ACCEPT_TAC (GE);
|miz});;

let LESS_EQUAL_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:801:4:LESS_EQUAL_ADD:0" {miz|!(n:num) (m:num).
    (m:num) <= (n:num) ==> (?(d:num). (n:num) = (m:num) + (d:num)) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_EXISTS))));
|miz});;

let LESS_EQ_IMP_LESS_SUC = (Miz3_inline.theorem "@binding:100/ramsey.ml:803:4:LESS_EQ_IMP_LESS_SUC:0" {miz|!(m:num) (n:num).
    (m:num) <= (n:num) ==> (m:num) < (SUC:num->num) (n:num) [1] by ACCEPT_TAC (GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL LT_SUC_LE))));
|miz});;

let LESS_IMP_LESS_OR_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:805:4:LESS_IMP_LESS_OR_EQ:0" {miz|!(m:num) (n:num). (m:num) < (n:num) ==> (m:num) <= (n:num) [1] by ACCEPT_TAC (LT_IMP_LE);
|miz});;

let LESS_MONO_ADD = (Miz3_inline.theorem "@binding:100/ramsey.ml:807:4:LESS_MONO_ADD:0" {miz|!(m:num) (n:num) (p:num).
    (m:num) < (n:num) ==> (m:num) + (p:num) < (n:num) + (p:num) [1] by ACCEPT_TAC (GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL LT_ADD_RCANCEL))));
|miz});;

let LESS_SUC = Miz3_inline.prove(`!m n. m < n ==> m < (SUC n)`,("@binding:100/ramsey.ml:809:4:LESS_SUC:0", {miz|!(m:num) (n:num).
    (m:num) < (n:num) ==> (m:num) < (SUC:num->num) (n:num) [1] by MESON_TAC [LT];
|miz}));;

let LESS_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:811:4:LESS_CASES:0" {miz|!(m:num) (n:num). (m:num) < (n:num) \/ (n:num) <= (m:num) [1] by ACCEPT_TAC (LTE_CASES);
|miz});;

let LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:813:4:LESS_EQ:0" {miz|!(m:num) (n:num).
    ((m:num) < (n:num)) = ((SUC:num->num) (m:num) <= (n:num)) [1] by ACCEPT_TAC (GSYM LE_SUC_LT);
|miz});;

let LESS_OR_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:815:4:LESS_OR_EQ:0" {miz|!(m:num) (n:num).
    ((m:num) <= (n:num)) = ((m:num) < (n:num) \/ (m:num) = (n:num)) [1] by ACCEPT_TAC (LE_LT);
|miz});;

let LESS_ADD_1 = (Miz3_inline.theorem "@binding:100/ramsey.ml:817:4:LESS_ADD_1:0" {miz|!(n:num) (m:num).
    (m:num) < (n:num) ==> (?(d:num). (n:num) = (m:num) + (d:num) + 1) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL (REWRITE_RULE [ADD1] LT_EXISTS)))));
|miz});;

let SUC_SUB1 = Miz3_inline.prove(`!m. SUC m - 1 = m`,
                     ("@binding:100/ramsey.ml:820:4:SUC_SUB1:0", {miz|!(m:num). (SUC:num->num) (m:num) - 1 = (m:num) [1] by REWRITE_TAC [num_CONV (parse_term "1"); SUB_SUC; SUB_0];
|miz}));;

let LESS_MONO_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:823:4:LESS_MONO_EQ:0" {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) < (SUC:num->num) (n:num)) =
    ((m:num) < (n:num)) [1] by ACCEPT_TAC (LT_SUC);
|miz});;

let LESS_ADD_SUC = Miz3_inline.prove (`!m n. m < m + SUC n`,
                          ("@binding:100/ramsey.ml:825:4:LESS_ADD_SUC:0", {miz|!(m:num) (n:num). (m:num) < (m:num) + (SUC:num->num) (n:num) [1] by REWRITE_TAC [ADD_CLAUSES; LT_SUC_LE; LE_ADD];
|miz}));;

let LESS_REFL = (Miz3_inline.theorem "@binding:100/ramsey.ml:828:4:LESS_REFL:0" {miz|!(n:num). ~((n:num) < (n:num)) [1] by ACCEPT_TAC (LT_REFL);
|miz});;

let INV_SUC_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:830:4:INV_SUC_EQ:0" {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) = (SUC:num->num) (n:num)) =
    (m:num) =
    (n:num) [1] by ACCEPT_TAC (SUC_INJ);
|miz});;

let LESS_EQ_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:832:4:LESS_EQ_CASES:0" {miz|!(m:num) (n:num). (m:num) <= (n:num) \/ (n:num) <= (m:num) [1] by ACCEPT_TAC (LE_CASES);
|miz});;

let LESS_EQ_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:834:4:LESS_EQ_TRANS:0" {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) /\ (n:num) <= (p:num) ==> (m:num) <= (p:num) [1] by ACCEPT_TAC (LE_TRANS);
|miz});;

let LESS_THM = (Miz3_inline.theorem "@binding:100/ramsey.ml:836:4:LESS_THM:0" {miz|!(m:num) (n:num).
    ((m:num) < (SUC:num->num) (n:num)) =
    ((m:num) = (n:num) \/ (m:num) < (n:num)) [1] by ACCEPT_TAC (CONJUNCT2 LT);
|miz});;

let GREATER = (Miz3_inline.theorem "@binding:100/ramsey.ml:838:4:GREATER:0" {miz|!(n:num) (m:num). ((m:num) > (n:num)) = ((n:num) < (m:num)) [1] by ACCEPT_TAC (GT);
|miz});;

let LESS_EQ_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:840:4:LESS_EQ_0:0" {miz|!(m:num). ((m:num) <= 0) = (m:num) = 0 [1] by ACCEPT_TAC (CONJUNCT1 LE);
|miz});;

let OR_LESS = (Miz3_inline.theorem "@binding:100/ramsey.ml:842:4:OR_LESS:0" {miz|!(m:num) (n:num).
    (SUC:num->num) (m:num) <= (n:num) ==> (m:num) < (n:num) [1] by ACCEPT_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL LE_SUC_LT))));
|miz});;

let SUB_EQUAL_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:844:4:SUB_EQUAL_0:0" {miz|!(n:num). (n:num) - (n:num) = 0 [1] by ACCEPT_TAC (SUB_REFL);
|miz});;

let SUB_MONO_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:846:4:SUB_MONO_EQ:0" {miz|!(m:num) (n:num).
    (SUC:num->num) (m:num) - (SUC:num->num) (n:num) = (m:num) - (n:num) [1] by ACCEPT_TAC (SUB_SUC);
|miz});;

let NOT_SUC_LESS_EQ = Miz3_inline.prove (`!n m. ~(SUC n <= m) <=> m <= n`,
                             ("@binding:100/ramsey.ml:848:4:NOT_SUC_LESS_EQ:0", {miz|!(n:num) (m:num).
    ~((SUC:num->num) (n:num) <= (m:num)) = ((m:num) <= (n:num)) [1]
proof
  !(n:num) (m:num).
      ((m:num) = (n:num) \/ (m:num) < (n:num)) = ((m:num) <= (n:num)) [2]
    by MESON_TAC [LE_LT];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_LE; LT]),2;
|miz}));;

let SUC_NOT = (Miz3_inline.theorem "@binding:100/ramsey.ml:852:4:SUC_NOT:0" {miz|!(n:num). ~(0 = (SUC:num->num) (n:num)) [1] by ACCEPT_TAC (GSYM NOT_SUC);
|miz});;

let LESS_LESS_CASES = Miz3_inline.prove(`!m n:num. (m = n) \/ m < n \/ n < m`,
                            ("@binding:100/ramsey.ml:854:4:LESS_LESS_CASES:0", {miz|!(m:num) (n:num).
    (m:num) = (n:num) \/ (m:num) < (n:num) \/ (n:num) < (m:num) [1] by MESON_TAC [LT_CASES];
|miz}));;

let NOT_LESS_EQUAL = (Miz3_inline.theorem "@binding:100/ramsey.ml:857:4:NOT_LESS_EQUAL:0" {miz|!(m:num) (n:num). ~((m:num) <= (n:num)) = ((n:num) < (m:num)) [1] by ACCEPT_TAC (NOT_LE);
|miz});;

let LESS_EQ_EXISTS = (Miz3_inline.theorem "@binding:100/ramsey.ml:859:4:LESS_EQ_EXISTS:0" {miz|!(m:num) (n:num).
    ((m:num) <= (n:num)) = (?(d:num). (n:num) = (m:num) + (d:num)) [1] by ACCEPT_TAC (LE_EXISTS);
|miz});;

let LESS_MONO_ADD_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:861:4:LESS_MONO_ADD_EQ:0" {miz|!(m:num) (n:num) (p:num).
    ((m:num) + (p:num) < (n:num) + (p:num)) = ((m:num) < (n:num)) [1] by ACCEPT_TAC (LT_ADD_RCANCEL);
|miz});;

let LESS_LESS_EQ_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:863:4:LESS_LESS_EQ_TRANS:0" {miz|!(m:num) (n:num) (p:num).
    (m:num) < (n:num) /\ (n:num) <= (p:num) ==> (m:num) < (p:num) [1] by ACCEPT_TAC (LTE_TRANS);
|miz});;

let SUB_SUB = (Miz3_inline.theorem "@binding:100/ramsey.ml:865:4:SUB_SUB:0" {miz|!(b:num) (c:num).
    (c:num) <= (b:num)
    ==> (!(a:num).
             (a:num) - ((b:num) - (c:num)) =
             ((a:num) + (c:num)) - (b:num)) [1] by ACCEPT_TAC (ARITH_RULE
  (parse_term "!b c. c <= b ==> (!a:num. a - (b - c) = (a + c) - b)"));
|miz});;

let LESS_CASES_IMP = (Miz3_inline.theorem "@binding:100/ramsey.ml:868:4:LESS_CASES_IMP:0" {miz|!(m:num) (n:num).
    ~((m:num) < (n:num)) /\ ~((m:num) = (n:num)) ==> (n:num) < (m:num) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!m n:num. ~(m < n) /\\ ~(m = n) ==> n < m"));
|miz});;

let SUB_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:871:4:SUB_LESS_EQ:0" {miz|!(n:num) (m:num). (n:num) - (m:num) <= (n:num) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!n m:num. (n - m) <= n"));
|miz});;

let SUB_EQ_EQ_0 = (Miz3_inline.theorem "@binding:100/ramsey.ml:874:4:SUB_EQ_EQ_0:0" {miz|!(m:num) (n:num).
    ((m:num) - (n:num) = (m:num)) = ((m:num) = 0 \/ (n:num) = 0) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!m n:num. (m - n = m) <=> (m = 0) \\/ (n = 0)"));
|miz});;

let SUB_LEFT_LESS_EQ = (Miz3_inline.theorem "@binding:100/ramsey.ml:877:4:SUB_LEFT_LESS_EQ:0" {miz|!(m:num) (n:num) (p:num).
    ((m:num) <= (n:num) - (p:num)) =
    ((m:num) + (p:num) <= (n:num) \/ (m:num) <= 0) [1] by ACCEPT_TAC (ARITH_RULE
  (parse_term "!m n p:num. m <= (n - p) <=> (m + p) <= n \\/ m <= 0"));
|miz});;

let SUB_LEFT_GREATER_EQ =
  (Miz3_inline.theorem "@binding:100/ramsey.ml:880:4:SUB_LEFT_GREATER_EQ:0" {miz|!(m:num) (n:num) (p:num).
    ((m:num) >= (n:num) - (p:num)) = ((m:num) + (p:num) >= (n:num)) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!m n p:num. m >= (n - p) <=> (m + p) >= n"));
|miz});;

let LESS_EQ_LESS_TRANS = (Miz3_inline.theorem "@binding:100/ramsey.ml:883:4:LESS_EQ_LESS_TRANS:0" {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) /\ (n:num) < (p:num) ==> (m:num) < (p:num) [1] by ACCEPT_TAC (LET_TRANS);
|miz});;

let LESS_0_CASES = (Miz3_inline.theorem "@binding:100/ramsey.ml:885:4:LESS_0_CASES:0" {miz|!(m:num). 0 = (m:num) \/ 0 < (m:num) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!m. (0 = m) \\/ 0 < m"));
|miz});;

let LESS_OR = (Miz3_inline.theorem "@binding:100/ramsey.ml:887:4:LESS_OR:0" {miz|!(m:num) (n:num).
    (m:num) < (n:num) ==> (SUC:num->num) (m:num) <= (n:num) [1] by ACCEPT_TAC (ARITH_RULE (parse_term "!m n. m < n ==> (SUC m) <= n"));
|miz});;

let SUB = (Miz3_inline.theorem "@binding:100/ramsey.ml:889:4:SUB:0" {miz|(!(m:num). 0 - (m:num) = 0) /\
(!(m:num) (n:num).
     (SUC:num->num) (m:num) - (n:num) =
     (if (m:num) < (n:num)
      then 0
      else (SUC:num->num) ((m:num) - (n:num)))) [1] by ACCEPT_TAC (ARITH_RULE
  (parse_term
     "(!m. 0 - m = 0) /\\\n   (!m n. (SUC m) - n = (if m < n then 0 else SUC(m - n)))"));
|miz});;

let LESS_MULT_MONO = Miz3_inline.prove
 (`!m i n. ((SUC n) * m) < ((SUC n) * i) <=> m < i`,
  ("@binding:100/ramsey.ml:893:4:LESS_MULT_MONO:0", {miz|!(m:num) (i:num) (n:num).
    ((SUC:num->num) (n:num) * (m:num) <
     (SUC:num->num) (n:num) * (i:num)) =
    ((m:num) < (i:num)) [1] by REWRITE_TAC [LT_MULT_LCANCEL; NOT_SUC];
|miz}));;

let LESS_MONO_MULT = Miz3_inline.prove
 (`!m n p. m <= n ==> (m * p) <= (n * p)`,
  ("@binding:100/ramsey.ml:897:4:LESS_MONO_MULT:0", {miz|!(m:num) (n:num) (p:num).
    (m:num) <= (n:num) ==> (m:num) * (p:num) <= (n:num) * (p:num) [1] by SIMP_TAC [LE_MULT_RCANCEL];
|miz}));;

let LESS_MULT2 = Miz3_inline.prove
 (`!m n. 0 < m /\ 0 < n ==> 0 < (m * n)`,
  ("@binding:100/ramsey.ml:901:4:LESS_MULT2:0", {miz|!(m:num) (n:num). 0 < (m:num) /\ 0 < (n:num) ==> 0 < (m:num) * (n:num) [1] by REWRITE_TAC [LT_MULT];
|miz}));;

let SUBSET_FINITE = Miz3_inline.prove
 (`!s. FINITE s ==> (!t. t SUBSET s ==> FINITE t)`,
  ("@binding:100/ramsey.ml:905:4:SUBSET_FINITE:0", {miz|!(s:?143774->bool).
    (FINITE:(?143774->bool)->bool) (s:?143774->bool)
    ==> (!(t:?143774->bool).
             (t:?143774->bool) SUBSET (s:?143774->bool)
             ==> (FINITE:(?143774->bool)->bool) (t:?143774->bool)) [1] by MESON_TAC [FINITE_SUBSET];
|miz}));;

let LESS_EQ_SUC = Miz3_inline.prove
 (`!n. m <= SUC n <=> (m = SUC n) \/ m <= n`,
  ("@binding:100/ramsey.ml:909:4:LESS_EQ_SUC:0", {miz|parameter m be num;
!(n:num).
    ((m:num) <= (SUC:num->num) (n:num)) =
    ((m:num) = (SUC:num->num) (n:num) \/ (m:num) <= (n:num)) [1] by REWRITE_TAC [LE];
|miz}));;

let ANTE_RES_THEN ttac th = FIRST_ASSUM(fun t -> ttac (MATCH_MP t th));;

let IMP_RES_THEN ttac th = FIRST_ASSUM(fun t -> ttac (MATCH_MP th t));;

(* ------------------------------------------------------------------------ *)
(* Set theory lemmas.                                                       *)
(* ------------------------------------------------------------------------ *)

let INFINITE_MEMBER = Miz3_inline.prove(
  `!s. INFINITE(s:A->bool) ==> ?x. x IN s`,
  ("@binding:100/ramsey.ml:921:4:INFINITE_MEMBER:0", {miz|!(s:A->bool).
    (INFINITE:(A->bool)->bool) (s:A->bool)
    ==> (?(x:A). (x:A) IN (s:A->bool)) [1]
proof
  let s be A->bool;
  (INFINITE:(A->bool)->bool) (s:A->bool)
  ==> (?(x:A). (x:A) IN (s:A->bool)) [2]
  proof
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [3];
    ~(INFINITE:(A->bool)->bool) {} [4]
      by REWRITE_TAC [INFINITE; FINITE_EMPTY];
    (s:A->bool) = {} ==> ~(INFINITE:(A->bool)->bool) (s:A->bool) [5]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN SUBST1_TAC),4;
    ~ ~((s:A->bool) = {}) ==> ~(INFINITE:(A->bool)->bool) (s:A->bool) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),5;
    (INFINITE:(A->bool)->bool) (s:A->bool) ==> ~((s:A->bool) = {}) [7]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC CONTRAPOS_CONV),6;
    ~((s:A->bool) = {}) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_TAC (parse_term "INFINITE (s:A->bool)")),3,7;
    (?(x:A). ~ ~((x:A) IN (s:A->bool)))
    ==> (?(x:A). (x:A) IN (s:A->bool)) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),3;
    ~(!(x:A). ~((x:A) IN (s:A->bool)))
    ==> (?(x:A). (x:A) IN (s:A->bool)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (PURE_ONCE_REWRITE_TAC [NOT_FORALL_THM]),3,9;
    ~((s:A->bool) = {}) ==> (?(x:A). (x:A) IN (s:A->bool)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY]),3,10;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "~(s:A->bool = {})") MP_TAC),3,8,11;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

let INFINITE_CHOOSE = Miz3_inline.prove(
  `!s:A->bool. INFINITE(s) ==> ((@) s) IN s`,
  ("@binding:100/ramsey.ml:932:4:INFINITE_CHOOSE:0", {miz|!(s:A->bool).
    (INFINITE:(A->bool)->bool) (s:A->bool)
    ==> ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [1]
proof
  let s be A->bool;
  (s:A->bool) (((@):(A->bool)->A) (s:A->bool))
  ==> (s:A->bool) (((@):(A->bool)->A) (s:A->bool)) [2] by REWRITE_TAC [];
  (s:A->bool) (@(x:A). (s:A->bool) (x:A))
  ==> (s:A->bool) (((@):(A->bool)->A) (s:A->bool)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2;
  (@(x:A). (x:A) IN (s:A->bool)) IN (s:A->bool)
  ==> ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),3;
  (?(x:A). (x:A) IN (s:A->bool))
  ==> ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC SELECT_RULE)),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP INFINITE_MEMBER))),5;
|miz}));;

let INFINITE_DELETE = Miz3_inline.prove(
  `!(t:A->bool) x. INFINITE (t DELETE x) = INFINITE(t)`,
  ("@binding:100/ramsey.ml:938:4:INFINITE_DELETE:0", {miz|!(t:A->bool) (x:A).
    (INFINITE:(A->bool)->bool) ((t:A->bool) DELETE (x:A)) =
    (INFINITE:(A->bool)->bool) (t:A->bool) [1] by REWRITE_TAC [INFINITE; FINITE_DELETE];
|miz}));;

let INFINITE_INSERT = Miz3_inline.prove(
  `!(x:A) t. INFINITE(x INSERT t) = INFINITE(t)`,
  ("@binding:100/ramsey.ml:942:4:INFINITE_INSERT:0", {miz|!(x:A) (t:A->bool).
    (INFINITE:(A->bool)->bool) ((x:A) INSERT (t:A->bool)) =
    (INFINITE:(A->bool)->bool) (t:A->bool) [1] by REWRITE_TAC [INFINITE; FINITE_INSERT];
|miz}));;

let SIZE_INSERT = Miz3_inline.prove(
  `!(x:A) t. ~(x IN t) /\ t HAS_SIZE n ==> (x INSERT t) HAS_SIZE (SUC n)`,
  ("@binding:100/ramsey.ml:946:4:SIZE_INSERT:0", {miz|parameter n be num;
!(x:A) (t:A->bool).
    ~((x:A) IN (t:A->bool)) /\ (t:A->bool) HAS_SIZE (n:num)
    ==> (x:A) INSERT (t:A->bool) HAS_SIZE (SUC:num->num) (n:num) [1] by SIMP_TAC [HAS_SIZE; CARD_CLAUSES; FINITE_RULES];
|miz}));;

let SIZE_DELETE = Miz3_inline.prove(
  `!(x:A) t. x IN t /\ t HAS_SIZE (SUC n) ==> (t DELETE x) HAS_SIZE n`,
  ("@binding:100/ramsey.ml:950:4:SIZE_DELETE:0", {miz|parameter n be num;
!(x:A) (t:A->bool).
    (x:A) IN (t:A->bool) /\ (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)
    ==> (t:A->bool) DELETE (x:A) HAS_SIZE (n:num) [1] by SIMP_TAC [HAS_SIZE_SUC];
|miz}));;

let SIZE_EXISTS = Miz3_inline.prove(
  `!s N. s HAS_SIZE (SUC N) ==> ?x:A. x IN s`,
  ("@binding:100/ramsey.ml:954:4:SIZE_EXISTS:0", {miz|!(s:A->bool) (N:num).
    (s:A->bool) HAS_SIZE (SUC:num->num) (N:num)
    ==> (?(x:A). (x:A) IN (s:A->bool)) [1] by SIMP_TAC [HAS_SIZE_SUC; GSYM MEMBER_NOT_EMPTY];
|miz}));;

let SUBSET_DELETE = Miz3_inline.prove(
  `!s t (x:A). s SUBSET t ==> (s DELETE x) SUBSET t`,
  ("@binding:100/ramsey.ml:958:4:SUBSET_DELETE:0", {miz|!(s:A->bool) (t:A->bool) (x:A).
    (s:A->bool) SUBSET (t:A->bool)
    ==> (s:A->bool) DELETE (x:A) SUBSET (t:A->bool) [1]
proof
  let s t be A->bool;
  let x be A;
  assume (s:A->bool) SUBSET (t:A->bool) [2];
  (s:A->bool) DELETE (x:A) SUBSET (s:A->bool) /\
  (s:A->bool) SUBSET (t:A->bool) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DELETE_SUBSET]),2;
  ?(t':A->bool).
      (s:A->bool) DELETE (x:A) SUBSET (t':A->bool) /\
      (t':A->bool) SUBSET (t:A->bool) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s:A->bool")),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUBSET_TRANS),2,4;
|miz}));;

let INFINITE_FINITE_CHOICE = Miz3_inline.prove(
  `!n (s:A->bool). INFINITE(s) ==> ?t. t SUBSET s /\ t HAS_SIZE n`,
  ("@binding:100/ramsey.ml:963:4:INFINITE_FINITE_CHOICE:0", {miz|!(n:num) (s:A->bool).
    (INFINITE:(A->bool)->bool) (s:A->bool)
    ==> (?(t:A->bool).
             (t:A->bool) SUBSET (s:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num)) [1]
proof
  !(s:A->bool).
      (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0) [2]
  proof
    let s be A->bool;
    (INFINITE:(A->bool)->bool) (s:A->bool)
    ==> (?(t:A->bool).
             (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0) [3]
    proof
      assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
      ((((/\) :bool->bool->bool)
        ((((SUBSET) :(A->bool)->(A->bool)->bool) (EMPTY :A->bool))
         (s :A->bool)))
       ((((HAS_SIZE) :(A->bool)->num->bool) (EMPTY :A->bool))
        ((NUMERAL :num->num) (_0 :num)))) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [HAS_SIZE; EMPTY_SUBSET; HAS_SIZE_0]),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{}:A->bool")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(n:num).
      (!(s:A->bool).
           (INFINITE:(A->bool)->bool) (s:A->bool)
           ==> (?(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num)))
      ==> (!(s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool)
               ==> (?(t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (t:A->bool) HAS_SIZE (SUC:num->num) (n:num))) [6]
  proof
    let n be num;
    assume !(s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool)
               ==> (?(t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (t:A->bool) HAS_SIZE (n:num)) [7];
    !(s:A->bool).
        (INFINITE:(A->bool)->bool) (s:A->bool)
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [8]
    proof
      let s be A->bool;
      (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (?(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [9]
      proof
        assume (INFINITE:(A->bool)->bool) (s:A->bool) [10];
        !(t:A->bool).
            (t:A->bool) HAS_SIZE (n:num)
            ==> (t:A->bool) SUBSET
                (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
            ==> (?(t:A->bool).
                     (t:A->bool) SUBSET (s:A->bool) /\
                     (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [11]
        proof
          let t be A->bool;
          assume (t:A->bool) HAS_SIZE (n:num) [12];
          assume (t:A->bool) SUBSET
                 (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) [13];
          ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),10,13,12,10;
          (t:A->bool) HAS_SIZE (n:num)
          ==> (!(x:A).
                   (x:A) IN (t:A->bool)
                   ==> (x:A) IN
                       (s:A->bool) DELETE
                       ((@):(A->bool)->A) (s:A->bool))
          ==> (!(x:A). (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool)) [15]
          proof
            assume (t:A->bool) HAS_SIZE (n:num) [16];
            assume !(x:A).
                       (x:A) IN (t:A->bool)
                       ==> (x:A) IN
                           (s:A->bool) DELETE
                           ((@):(A->bool)->A) (s:A->bool) [17];
            !(x:A). (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool) [18]
            proof
              let x be A;
              (x:A) IN (s:A->bool) /\
              ~((x:A) = ((@):(A->bool)->A) (s:A->bool))
              ==> (x:A) IN (s:A->bool) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC ((o) EQT_INTRO TAUT)),10,17,16;
              (x:A) IN
              (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
              ==> (x:A) IN (s:A->bool) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),10,17,16,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),10,17,16,20;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_TAC),10,17,16,18;
          !(x:A). (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET])),10,13,12,15;
          (t:A->bool) SUBSET (s:A->bool) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET]),10,13,12,21;
          ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) /\
          (t:A->bool) SUBSET (s:A->bool) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,13,12,14,22;
          ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) SUBSET
          (s:A->bool) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET]),10,13,12,23;
          ((@):(A->bool)->A) (s:A->bool) IN (t:A->bool) ==> (F:bool) [25]
          proof
            assume ((@):(A->bool)->A) (s:A->bool) IN (t:A->bool) [26];
            ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) /\
            ~(((@):(A->bool)->A) (s:A->bool) =
              ((@):(A->bool)->A) (s:A->bool))
            ==> (F:bool) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC []),10,12,26;
            ~(!(x:A).
                  (x:A) IN (t:A->bool)
                  ==> (x:A) IN (s:A->bool) /\
                      ~((x:A) = ((@):(A->bool)->A) (s:A->bool))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (IMP_RES_THEN MP_TAC)),10,12,26,27;
            (t:A->bool) SUBSET
            (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
            ==> (F:bool) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_DELETE]),10,12,26,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s:A))")),10,13,12,26,29;
          ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),10,13,12,25;
          ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
          (t:A->bool) HAS_SIZE (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,12,30;
          ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) HAS_SIZE
          (SUC:num->num) (n:num) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SIZE_INSERT),10,13,12,31;
          ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) SUBSET
          (s:A->bool) /\
          ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) HAS_SIZE
          (SUC:num->num) (n:num) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),10,13,12,24,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "((@) s :A) INSERT t")),10,13,12,33;
        (?(t:A->bool).
             (t:A->bool) SUBSET
             (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [34]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") STRIP_ASSUME_TAC)),10,11;
        ((INFINITE:(A->bool)->bool)
         ((s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool))
         ==> (?(t:A->bool).
                  (t:A->bool) SUBSET
                  (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
                  (t:A->bool) HAS_SIZE (n:num)))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [35]
          by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INFINITE_DELETE]),10,34;
        (!(s:A->bool).
             (INFINITE:(A->bool)->bool) (s:A->bool)
             ==> (?(t:A->bool).
                      (t:A->bool) SUBSET (s:A->bool) /\
                      (t:A->bool) HAS_SIZE (n:num)))
        ==> (?(t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (t:A->bool) HAS_SIZE (SUC:num->num) (n:num)) [36]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s DELETE ((@) s :A)")))),10,35;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_forall)) concl)),7,10,36;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),7,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),7,8;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,6;
|miz}));;

let IMAGE_WOP_LEMMA = Miz3_inline.prove(
  `!N (t:num->bool) (u:A->bool).
        u SUBSET (IMAGE f t) /\ u HAS_SIZE (SUC N) ==>
        ?n v. (u = (f n) INSERT v) /\
              !y. y IN v ==> ?m. (y = f m) /\ n < m`,
  ("@binding:100/ramsey.ml:984:4:IMAGE_WOP_LEMMA:0", {miz|parameter f be num->A;
!(N:num) (t:num->bool) (u:A->bool).
    (u:A->bool) SUBSET
    (IMAGE:(num->A)->(num->bool)->A->bool) (f:num->A) (t:num->bool) /\
    (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
    ==> (?(n:num) (v:A->bool).
             (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
             (!(y:A).
                  (y:A) IN (v:A->bool)
                  ==> (?(m:num).
                           (y:A) = (f:num->A) (m:num) /\
                           (n:num) < (m:num)))) [1]
proof
  !(N:num) (t:num->bool) (u:A->bool).
      (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
      ==> (u:A->bool) SUBSET
          (IMAGE:(num->A)->(num->bool)->A->bool) (f:num->A)
          (t:num->bool)
      ==> (?(n:num) (v:A->bool).
               (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
               (!(y:A).
                    (y:A) IN (v:A->bool)
                    ==> (?(m:num).
                             (y:A) = (f:num->A) (m:num) /\
                             (n:num) < (m:num)))) [2]
  proof
    let N be num;
    let t be num->bool;
    let u be A->bool;
    assume (u:A->bool) HAS_SIZE (SUC:num->num) (N:num) [3];
    assume (u:A->bool) SUBSET
           (IMAGE:(num->A)->(num->bool)->A->bool) (f:num->A)
           (t:num->bool) [4];
    !(y:A).
        (y:A) IN (u:A->bool)
        ==> ((?(n:num) (y:A).
                  (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
             ==> (?(n:num).
                      (?(y:A).
                           (y:A) IN (u:A->bool) /\
                           (y:A) = (f:num->A) (n:num)) /\
                      (!(m:num).
                           (m:num) < (n:num)
                           ==> ~(?(y:A).
                                     (y:A) IN (u:A->bool) /\
                                     (y:A) = (f:num->A) (m:num)))))
        ==> (?(n:num) (v:A->bool).
                 (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
                 (!(y:A).
                      (y:A) IN (v:A->bool)
                      ==> (?(m:num).
                               (y:A) = (f:num->A) (m:num) /\
                               (n:num) < (m:num)))) [5]
    proof
      let y be A;
      assume (y:A) IN (u:A->bool) [6];
      !(n:num).
          (n:num) IN (t:num->bool)
          ==> (y:A) = (f:num->A) (n:num)
          ==> ((?(n:num) (y:A).
                    (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
               ==> (?(n:num).
                        (?(y:A).
                             (y:A) IN (u:A->bool) /\
                             (y:A) = (f:num->A) (n:num)) /\
                        (!(m:num).
                             (m:num) < (n:num)
                             ==> ~(?(y:A).
                                       (y:A) IN (u:A->bool) /\
                                       (y:A) = (f:num->A) (m:num)))))
          ==> (?(n:num) (v:A->bool).
                   (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
                   (!(y:A).
                        (y:A) IN (v:A->bool)
                        ==> (?(m:num).
                                 (y:A) = (f:num->A) (m:num) /\
                                 (n:num) < (m:num)))) [7]
      proof
        let n be num;
        assume (n:num) IN (t:num->bool) [8];
        assume (y:A) = (f:num->A) (n:num) [9];
        (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,8;
        ?(n:num) (y:A).
            (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "n:num"; parse_term "y:A"]),4,3,6,9,8,10;
        !(m:num).
            (!(m':num).
                 (m':num) < (m:num)
                 ==> ~(?(y:A).
                           (y:A) IN (u:A->bool) /\
                           (y:A) = (f:num->A) (m':num)))
            ==> (?(y:A).
                     (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (m:num))
            ==> (?(n:num) (v:A->bool).
                     (u:A->bool) =
                     (f:num->A) (n:num) INSERT (v:A->bool) /\
                     (!(y:A).
                          (y:A) IN (v:A->bool)
                          ==> (?(m:num).
                                   (y:A) = (f:num->A) (m:num) /\
                                   (n:num) < (m:num)))) [12]
        proof
          let m be num;
          assume !(m':num).
                     (m':num) < (m:num)
                     ==> ~(?(y:A).
                               (y:A) IN (u:A->bool) /\
                               (y:A) = (f:num->A) (m':num)) [13];
          !(x:A).
              (x:A) = (f:num->A) (m:num)
              ==> (x:A) IN (u:A->bool)
              ==> (?(n:num) (v:A->bool).
                       (u:A->bool) =
                       (f:num->A) (n:num) INSERT (v:A->bool) /\
                       (!(y:A).
                            (y:A) IN (v:A->bool)
                            ==> (?(m:num).
                                     (y:A) = (f:num->A) (m:num) /\
                                     (n:num) < (m:num)))) [14]
          proof
            let x be A;
            assume (x:A) = (f:num->A) (m:num) [15];
            assume (x:A) IN (u:A->bool) [16];
            (f:num->A) (m:num) IN (u:A->bool) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),4,3,6,9,8,13,16,15,16;
            (f:num->A) (m:num) INSERT
            ((u:A->bool) DELETE (f:num->A) (m:num)) =
            (u:A->bool) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INSERT_DELETE),4,3,6,9,8,13,16,15,17;
            (u:A->bool) =
            (f:num->A) (m:num) INSERT
            ((u:A->bool) DELETE (f:num->A) (m:num)) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,6,9,8,13,16,15,18;
            (u:A->bool) =
            (f:num->A) (m:num) INSERT ((u:A->bool) DELETE (x:A)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,9,8,13,16,15,19;
            !(z:A).
                (z:A) IN (u:A->bool) DELETE (x:A)
                ==> (?(m':num).
                         (z:A) = (f:num->A) (m':num) /\
                         (m:num) < (m':num)) [21]
            proof
              let z be A;
              ~((z:A) = (x:A))
              ==> (z:A) IN (u:A->bool)
              ==> (?(m':num).
                       (z:A) = (f:num->A) (m':num) /\
                       (m:num) < (m':num)) [22]
              proof
                assume ~((z:A) = (x:A)) [23];
                assume (z:A) IN (u:A->bool) [24];
                !(k:num).
                    (k:num) IN (t:num->bool)
                    ==> (z:A) = (f:num->A) (k:num)
                    ==> (?(m':num).
                             (z:A) = (f:num->A) (m':num) /\
                             (m:num) < (m':num)) [25]
                proof
                  let k be num;
                  assume (k:num) IN (t:num->bool) [26];
                  assume (z:A) = (f:num->A) (k:num) [27];
                  (z:A) IN (u:A->bool) /\ (z:A) = (f:num->A) (k:num) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,24,23,27,26,24,27;
                  ~((z:A) IN (u:A->bool) /\ (z:A) = (f:num->A) (k:num))
                  ==> (F:bool) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,6,9,8,13,16,15,24,23,27,26,28;
                  (!(y:A).
                       ~((y:A) IN (u:A->bool) /\
                         (y:A) = (f:num->A) (k:num)))
                  ==> (F:bool) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "z:A")))),4,3,6,9,8,13,16,15,24,23,27,26,29;
                  ~((k:num) < (m:num)) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN ((o) MP_TAC (CONV_RULE NOT_EXISTS_CONV)))),4,3,6,9,8,13,16,15,24,23,27,26,30;
                  (m:num) IN (t:num->bool)
                  ==> (z:A) = (f:num->A) (m:num)
                  ==> (F:bool) [32]
                  proof
                    assume (m:num) IN (t:num->bool) [33];
                    assume (z:A) = (f:num->A) (m:num) [34];
                    ~((z:A) = (x:A)) ==> (F:bool) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,8,13,16,15,24,34,33;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(z:A = x)")),4,3,6,9,8,13,16,15,24,23,34,33,35;
                  ~((k:num) = (m:num)) [36]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,3,6,9,8,13,16,15,24,23,27,26,32;
                  ~((k:num) < (m:num)) /\ ~((k:num) = (m:num)) [37]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,24,23,27,26,31,36;
                  ~((k:num) <= (m:num)) [38]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_OR_EQ; DE_MORGAN_THM]),4,3,6,9,8,13,16,15,24,23,27,26,37;
                  (z:A) = (f:num->A) (k:num) /\ (m:num) < (k:num) [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM NOT_LESS_EQUAL]),4,3,6,9,8,13,16,15,24,23,27,26,38;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),4,3,6,9,8,13,16,15,24,23,27,26,39;
                (?(x:num).
                     (z:A) = (f:num->A) (x:num) /\
                     (x:num) IN (t:num->bool))
                ==> (?(m':num).
                         (z:A) = (f:num->A) (m':num) /\
                         (m:num) < (m':num)) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),4,3,6,9,8,13,16,15,24,23,25;
                ((z:A) IN (u:A->bool)
                 ==> (z:A) IN
                     (IMAGE:(num->A)->(num->bool)->A->bool) (f:num->A)
                     (t:num->bool))
                ==> (?(m':num).
                         (z:A) = (f:num->A) (m':num) /\
                         (m:num) < (m':num)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE]),4,3,6,9,8,13,16,15,24,23,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "z:A"))) (REWRITE_RULE [SUBSET]))),4,3,6,9,8,13,16,15,24,23,41;
              (z:A) IN (u:A->bool) /\ ~((z:A) = (x:A))
              ==> (?(m':num).
                       (z:A) = (f:num->A) (m':num) /\
                       (m:num) < (m':num)) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,6,9,8,13,16,15,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE]),4,3,6,9,8,13,16,15,42;
            !(y:A).
                (y:A) IN (u:A->bool) DELETE (x:A)
                ==> (?(m':num).
                         (y:A) = (f:num->A) (m':num) /\
                         (m:num) < (m':num)) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:A")),4,3,6,9,8,13,16,15,21;
            (u:A->bool) =
            (f:num->A) (m:num) INSERT ((u:A->bool) DELETE (x:A)) /\
            (!(y:A).
                 (y:A) IN (u:A->bool) DELETE (x:A)
                 ==> (?(m':num).
                          (y:A) = (f:num->A) (m':num) /\
                          (m:num) < (m':num))) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,6,9,8,13,16,15,20,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "m:num"; parse_term "u DELETE (x:A)"]),4,3,6,9,8,13,16,15,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC)),4,3,6,9,8,13,14;
        (?(n:num).
             (?(y:A).
                  (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num)) /\
             (!(m:num).
                  (m:num) < (n:num)
                  ==> ~(?(y:A).
                            (y:A) IN (u:A->bool) /\
                            (y:A) = (f:num->A) (m:num))))
        ==> (?(n:num) (v:A->bool).
                 (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
                 (!(y:A).
                      (y:A) IN (v:A->bool)
                      ==> (?(m:num).
                               (y:A) = (f:num->A) (m:num) /\
                               (n:num) < (m:num)))) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "m:num") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))),4,3,6,9,8,12;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (W
  ((o)
     ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t]))
        (funpow 2 ((o) fst dest_imp))) snd)),4,3,6,9,8,11,45;
      (?(x:num).
           (y:A) = (f:num->A) (x:num) /\ (x:num) IN (t:num->bool))
      ==> ((?(n:num) (y:A).
                (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
           ==> (?(n:num).
                    (?(y:A).
                         (y:A) IN (u:A->bool) /\
                         (y:A) = (f:num->A) (n:num)) /\
                    (!(m:num).
                         (m:num) < (n:num)
                         ==> ~(?(y:A).
                                   (y:A) IN (u:A->bool) /\
                                   (y:A) = (f:num->A) (m:num)))))
      ==> (?(n:num) (v:A->bool).
               (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
               (!(y:A).
                    (y:A) IN (v:A->bool)
                    ==> (?(m:num).
                             (y:A) = (f:num->A) (m:num) /\
                             (n:num) < (m:num)))) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),4,3,6,7;
      ((y:A) IN (u:A->bool)
       ==> (y:A) IN
           (IMAGE:(num->A)->(num->bool)->A->bool) (f:num->A)
           (t:num->bool))
      ==> ((?(n:num) (y:A).
                (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
           ==> (?(n:num).
                    (?(y:A).
                         (y:A) IN (u:A->bool) /\
                         (y:A) = (f:num->A) (n:num)) /\
                    (!(m:num).
                         (m:num) < (n:num)
                         ==> ~(?(y:A).
                                   (y:A) IN (u:A->bool) /\
                                   (y:A) = (f:num->A) (m:num)))))
      ==> (?(n:num) (v:A->bool).
               (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
               (!(y:A).
                    (y:A) IN (v:A->bool)
                    ==> (?(m:num).
                             (y:A) = (f:num->A) (m:num) /\
                             (n:num) < (m:num)))) [47]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [IN_IMAGE]),4,3,6,46;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "y:A"))) (REWRITE_RULE [SUBSET]))),4,3,6,47;
    ((?(n:num) (y:A).
          (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
     ==> (?(n:num).
              (?(y:A).
                   (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num)) /\
              (!(m:num).
                   (m:num) < (n:num)
                   ==> ~(?(y:A).
                             (y:A) IN (u:A->bool) /\
                             (y:A) = (f:num->A) (m:num)))))
    ==> (?(n:num) (v:A->bool).
             (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
             (!(y:A).
                  (y:A) IN (v:A->bool)
                  ==> (?(m:num).
                           (y:A) = (f:num->A) (m:num) /\
                           (n:num) < (m:num)))) [48]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) (X_CHOOSE_TAC (parse_term "y:A")) (MATCH_MP SIZE_EXISTS))),4,3,5;
    (?(n:num) (y:A).
         (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num)) =
    (?(n:num).
         (?(y:A). (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num)) /\
         (!(m:num).
              (m:num) < (n:num)
              ==> ~(?(y:A).
                        (y:A) IN (u:A->bool) /\
                        (y:A) = (f:num->A) (m:num))))
    ==> (?(n:num) (v:A->bool).
             (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
             (!(y:A).
                  (y:A) IN (v:A->bool)
                  ==> (?(m:num).
                           (y:A) = (f:num->A) (m:num) /\
                           (n:num) < (m:num)))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC fst) EQ_IMP_RULE)),4,3,48;
    (?(n:num).
         (\(n:num).
              ?(y:A).
                  (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
         (n:num)) =
    (?(n:num).
         (\(n:num).
              ?(y:A).
                  (y:A) IN (u:A->bool) /\ (y:A) = (f:num->A) (n:num))
         (n:num) /\
         (!(m:num).
              (m:num) < (n:num)
              ==> ~(\(n:num).
                        ?(y:A).
                            (y:A) IN (u:A->bool) /\
                            (y:A) = (f:num->A) (n:num))
                   (m:num)))
    ==> (?(n:num) (v:A->bool).
             (u:A->bool) = (f:num->A) (n:num) INSERT (v:A->bool) /\
             (!(y:A).
                  (y:A) IN (v:A->bool)
                  ==> (?(m:num).
                           (y:A) = (f:num->A) (m:num) /\
                           (n:num) < (m:num)))) [50]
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
  ("@binding:100/ramsey.ml:1021:4:COLOURING_LEMMA:0", {miz|!(M:num) (col:A->num) (s:A->bool).
    (INFINITE:(A->bool)->bool) (s:A->bool) /\
    (!(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) <= (M:num))
    ==> (?(c:num) (t:A->bool).
             (t:A->bool) SUBSET (s:A->bool) /\
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (!(n:A).
                  (n:A) IN (t:A->bool) ==> (col:A->num) (n:A) = (c:num))) [1]
proof
  !(s:A->bool) (col:A->num).
      (!(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) = 0)
      ==> (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (?(c:num) (t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (!(n:A).
                    (n:A) IN (t:A->bool)
                    ==> (col:A->num) (n:A) = (c:num))) [2]
  proof
    let s be A->bool;
    let col be A->num;
    assume !(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) = 0 [3];
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
    (s:A->bool) SUBSET (s:A->bool) /\
    (INFINITE:(A->bool)->bool) (s:A->bool) /\
    (!(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) = 0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "0"; parse_term "s:A->bool"]),4,3,5;
  !(col:A->num) (s:A->bool).
      (INFINITE:(A->bool)->bool) (s:A->bool) /\
      (!(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) = 0)
      ==> (?(c:num) (t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (!(n:A).
                    (n:A) IN (t:A->bool)
                    ==> (col:A->num) (n:A) = (c:num))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(col:A->num) (s:A->bool).
      (INFINITE:(A->bool)->bool) (s:A->bool) /\
      (!(n:A). (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) <= 0)
      ==> (?(c:num) (t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (!(n:A).
                    (n:A) IN (t:A->bool)
                    ==> (col:A->num) (n:A) = (c:num))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LESS_EQ_0]),6;
  !(M:num).
      (!(col:A->num) (s:A->bool).
           (INFINITE:(A->bool)->bool) (s:A->bool) /\
           (!(n:A).
                (n:A) IN (s:A->bool) ==> (col:A->num) (n:A) <= (M:num))
           ==> (?(c:num) (t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (INFINITE:(A->bool)->bool) (t:A->bool) /\
                    (!(n:A).
                         (n:A) IN (t:A->bool)
                         ==> (col:A->num) (n:A) = (c:num))))
      ==> (!(col:A->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(n:A).
                    (n:A) IN (s:A->bool)
                    ==> (col:A->num) (n:A) <= (SUC:num->num) (M:num))
               ==> (?(c:num) (t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (!(n:A).
                             (n:A) IN (t:A->bool)
                             ==> (col:A->num) (n:A) = (c:num)))) [8]
  proof
    let M be num;
    assume !(col:A->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(n:A).
                    (n:A) IN (s:A->bool)
                    ==> (col:A->num) (n:A) <= (M:num))
               ==> (?(c:num) (t:A->bool).
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (!(n:A).
                             (n:A) IN (t:A->bool)
                             ==> (col:A->num) (n:A) = (c:num))) [9];
    !(s:A->bool) (col:A->num).
        (!(n:A).
             (n:A) IN (s:A->bool)
             ==> (col:A->num) (n:A) <= (SUC:num->num) (M:num))
        ==> (INFINITE:(A->bool)->bool) (s:A->bool)
        ==> (?(c:num) (t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (!(n:A).
                      (n:A) IN (t:A->bool)
                      ==> (col:A->num) (n:A) = (c:num))) [10]
    proof
      let s be A->bool;
      let col be A->num;
      assume !(n:A).
                 (n:A) IN (s:A->bool)
                 ==> (col:A->num) (n:A) <= (SUC:num->num) (M:num) [11];
      assume (INFINITE:(A->bool)->bool) (s:A->bool) [12];
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> (x:A) IN (s:A->bool) /\
              (col:A->num) (x:A) = (SUC:num->num) (M:num) \/
              (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num) [13]
      proof
        let x be A;
        (x:A) IN (s:A->bool)
        ==> (x:A) IN (s:A->bool) /\
            (col:A->num) (x:A) = (SUC:num->num) (M:num) \/
            (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num) [14]
        proof
          assume (x:A) IN (s:A->bool) [15];
          (col:A->num) (x:A) <= (SUC:num->num) (M:num) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),9,11,15,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LESS_EQ_SUC]),9,11,15,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),9,11,14;
      !(x:A).
          (x:A) IN (s:A->bool)
          ==> (x:A) IN
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (col:A->num) (x:A) = (SUC:num->num) (M:num)} \/
              (x:A) IN
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (col:A->num) (x:A) <= (M:num)} [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,11,13;
      (s:A->bool) SUBSET
      {(x:A) | (x:A) IN (s:A->bool) /\
               (col:A->num) (x:A) = (SUC:num->num) (M:num)} UNION
      {(x:A) | (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num)} [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_UNION]),9,11,17;
      (FINITE:(A->bool)->bool)
      ({(x:A) | (x:A) IN (s:A->bool) /\
                (col:A->num) (x:A) = (SUC:num->num) (M:num)} UNION
       {(x:A) | (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num)})
      ==> (FINITE:(A->bool)->bool) (s:A->bool) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MATCH_MP_TAC (MATCH_MP SUBSET_FINITE))),9,11,18;
      ~ ~(FINITE:(A->bool)->bool)
         ({(x:A) | (x:A) IN (s:A->bool) /\
                   (col:A->num) (x:A) = (SUC:num->num) (M:num)} UNION
          {(x:A) | (x:A) IN (s:A->bool) /\
                   (col:A->num) (x:A) <= (M:num)})
      ==> ~ ~(FINITE:(A->bool)->bool) (s:A->bool) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),9,11,19;
      ~(FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~(FINITE:(A->bool)->bool)
           ({(x:A) | (x:A) IN (s:A->bool) /\
                     (col:A->num) (x:A) = (SUC:num->num) (M:num)} UNION
            {(x:A) | (x:A) IN (s:A->bool) /\
                     (col:A->num) (x:A) <= (M:num)}) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC CONTRAPOS_CONV),9,11,20;
      (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (INFINITE:(A->bool)->bool)
          {(x:A) | (x:A) IN (s:A->bool) /\
                   (col:A->num) (x:A) = (SUC:num->num) (M:num)} \/
          (INFINITE:(A->bool)->bool)
          {(x:A) | (x:A) IN (s:A->bool) /\
                   (col:A->num) (x:A) <= (M:num)} [22]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INFINITE; GSYM DE_MORGAN_THM; GSYM FINITE_UNION]),9,11,21;
      (INFINITE:(A->bool)->bool)
      {(x:A) | (x:A) IN (s:A->bool) /\
               (col:A->num) (x:A) = (SUC:num->num) (M:num)} \/
      (INFINITE:(A->bool)->bool)
      {(x:A) | (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num)} [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "INFINITE(s:A->bool)")),9,12,11,22;
      (INFINITE:(A->bool)->bool)
      {(x:A) | (x:A) IN (s:A->bool) /\
               (col:A->num) (x:A) = (SUC:num->num) (M:num)}
      ==> (?(c:num) (t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (!(n:A).
                    (n:A) IN (t:A->bool)
                    ==> (col:A->num) (n:A) = (c:num))) [24]
      proof
        assume (INFINITE:(A->bool)->bool)
               {(x:A) | (x:A) IN (s:A->bool) /\
                        (col:A->num) (x:A) = (SUC:num->num) (M:num)} [25];
        (!(x:A).
             (x:A) IN (s:A->bool) /\
             (col:A->num) (x:A) = (SUC:num->num) (M:num)
             ==> (x:A) IN (s:A->bool)) /\
        (!(n:A).
             (n:A) IN (s:A->bool) /\
             (col:A->num) (n:A) = (SUC:num->num) (M:num)
             ==> (col:A->num) (n:A) = (SUC:num->num) (M:num)) [26]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REPEAT STRIP_TAC),9,12,11,25;
        ((((/\) :bool->bool->bool)
          (((!) :(A->bool)->bool)
           (\(x :A).
            ((((==>) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (x :A))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        (s :A->bool)))
                      ((((=) :num->num->bool) ((col :A->num) (x :A)))
                       ((SUC :num->num) (M :num))))) (x :A))))))))
             ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))))
         (((!) :(A->bool)->bool)
          (\(n :A).
           ((((==>) :bool->bool->bool)
             ((((IN) :A->(A->bool)->bool) (n :A))
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       (s :A->bool)))
                     ((((=) :num->num->bool) ((col :A->num) (x :A)))
                      ((SUC :num->num) (M :num))))) (x :A))))))))
            ((((=) :num->num->bool) ((col :A->num) (n :A)))
             ((SUC :num->num) (M :num))))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,12,11,25,26;
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(A->bool)->(A->bool)->bool)
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(x :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                   ((((=) :num->num->bool) ((col :A->num) (x :A)))
                    ((SUC :num->num) (M :num))))) (x :A)))))))
           (s :A->bool)))
         ((((/\) :bool->bool->bool)
           ((INFINITE :(A->bool)->bool)
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(x :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                   ((((=) :num->num->bool) ((col :A->num) (x :A)))
                    ((SUC :num->num) (M :num))))) (x :A))))))))
          (((!) :(A->bool)->bool)
           (\(n :A).
            ((((==>) :bool->bool->bool)
              ((((IN) :A->(A->bool)->bool) (n :A))
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        (s :A->bool)))
                      ((((=) :num->num->bool) ((col :A->num) (x :A)))
                       ((SUC :num->num) (M :num))))) (x :A))))))))
             ((((=) :num->num->bool) ((col :A->num) (n :A)))
              ((SUC :num->num) (M :num)))))))) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET]),9,12,11,25,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "SUC M"; parse_term "{ x:A | x IN s /\\ (col x = SUC M)}"]),9,12,11,25,28;
      (INFINITE:(A->bool)->bool)
      {(x:A) | (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num)}
      ==> (?(c:num) (t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (!(n:A).
                    (n:A) IN (t:A->bool)
                    ==> (col:A->num) (n:A) = (c:num))) [29]
      proof
        assume (INFINITE:(A->bool)->bool)
               {(x:A) | (x:A) IN (s:A->bool) /\
                        (col:A->num) (x:A) <= (M:num)} [30];
        !(n:A).
            (n:A) IN
            {(x:A) | (x:A) IN (s:A->bool) /\
                     (col:A->num) (x:A) <= (M:num)}
            ==> (col:A->num) (n:A) <= (M:num) [31]
        proof
          let n be A;
          (n:A) IN (s:A->bool) /\ (col:A->num) (n:A) <= (M:num)
          ==> (col:A->num) (n:A) <= (M:num) [32]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (DISCH_THEN ((o) MATCH_ACCEPT_TAC CONJUNCT2)),9,12,11,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),9,12,11,30,32;
        !(t:A->bool) (c:num).
            (t:A->bool) SUBSET
            {(x:A) | (x:A) IN (s:A->bool) /\
                     (col:A->num) (x:A) <= (M:num)} /\
            (INFINITE:(A->bool)->bool) (t:A->bool) /\
            (!(n:A).
                 (n:A) IN (t:A->bool) ==> (col:A->num) (n:A) = (c:num))
            ==> (?(c:num) (t:A->bool).
                     (t:A->bool) SUBSET (s:A->bool) /\
                     (INFINITE:(A->bool)->bool) (t:A->bool) /\
                     (!(n:A).
                          (n:A) IN (t:A->bool)
                          ==> (col:A->num) (n:A) = (c:num))) [33]
        proof
          let t be A->bool;
          let c be num;
          assume (t:A->bool) SUBSET
                 {(x:A) | (x:A) IN (s:A->bool) /\
                          (col:A->num) (x:A) <= (M:num)} /\
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (!(n:A).
                      (n:A) IN (t:A->bool)
                      ==> (col:A->num) (n:A) = (c:num)) [34];
          !(x:A).
              (x:A) IN (s:A->bool) /\ (col:A->num) (x:A) <= (M:num)
              ==> (x:A) IN (s:A->bool) [35]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REPEAT STRIP_TAC),12,11,30,34;
          !(x:A).
              (x:A) IN
              {(x:A) | (x:A) IN (s:A->bool) /\
                       (col:A->num) (x:A) <= (M:num)}
              ==> (x:A) IN (s:A->bool) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),12,11,30,34,35;
          {(x:A) | (x:A) IN (s:A->bool) /\
                   (col:A->num) (x:A) <= (M:num)} SUBSET
          (s:A->bool) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),12,11,30,34,36;
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    ((((<=) :num->num->bool) ((col :A->num) (x :A)))
                     (M :num)))) (x :A))))))))
           ((((SUBSET) :(A->bool)->(A->bool)->bool)
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(x :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    ((((<=) :num->num->bool) ((col :A->num) (x :A)))
                     (M :num)))) (x :A))))))) (s :A->bool))) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,30,34,37;
          ?(t':A->bool).
              (t:A->bool) SUBSET (t':A->bool) /\
              (t':A->bool) SUBSET (s:A->bool) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{ x:A | x IN s /\\ col x <= M }")),12,11,30,34,38;
          (t:A->bool) SUBSET (s:A->bool) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),12,11,30,34,39;
          (t:A->bool) SUBSET (s:A->bool) /\
          (INFINITE:(A->bool)->bool) (t:A->bool) /\
          (!(n:A).
               (n:A) IN (t:A->bool) ==> (col:A->num) (n:A) = (c:num)) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,30,34,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "c:num"; parse_term "t:A->bool"]),12,11,30,34,41;
        (?(c:num) (t:A->bool).
             (t:A->bool) SUBSET
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (col:A->num) (x:A) <= (M:num)} /\
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (!(n:A).
                  (n:A) IN (t:A->bool) ==> (col:A->num) (n:A) = (c:num)))
        ==> (?(c:num) (t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (!(n:A).
                      (n:A) IN (t:A->bool)
                      ==> (col:A->num) (n:A) = (c:num))) [42]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "c:num") (X_CHOOSE_TAC (parse_term "t:A->bool")))),12,11,30,33;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(A->bool)->bool)
             (\(n :A).
              ((((==>) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (n :A))
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(x :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x :A))
                          (s :A->bool)))
                        ((((<=) :num->num->bool)
                          ((col :A->num) (x :A))) (M :num)))) (x :A))))))))
               ((((<=) :num->num->bool) ((col :A->num) (n :A)))
                (M :num))))))
           (((?) :(num->bool)->bool)
            (\(c :num).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           (s :A->bool)))
                         ((((<=) :num->num->bool)
                           ((col :A->num) (x :A))) (M :num)))) (x :A))))))))
                ((((/\) :bool->bool->bool)
                  ((INFINITE :(A->bool)->bool) (t :A->bool)))
                 (((!) :(A->bool)->bool)
                  (\(n :A).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (n :A)) (t :A->bool)))
                    ((((=) :num->num->bool) ((col :A->num) (n :A)))
                     (c :num)))))))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(A->bool)->bool)
            (\(n :A).
             ((((==>) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (n :A))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool)))
                       ((((<=) :num->num->bool) ((col :A->num) (x :A)))
                        (M :num)))) (x :A))))))))
              ((((<=) :num->num->bool) ((col :A->num) (n :A)))
               (M :num))))))
          (((?) :(num->bool)->bool)
           (\(c :num).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool)))
               ((((/\) :bool->bool->bool)
                 ((INFINITE :(A->bool)->bool) (t :A->bool)))
                (((!) :(A->bool)->bool)
                 (\(n :A).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (n :A)) (t :A->bool)))
                   ((((=) :num->num->bool) ((col :A->num) (n :A)))
                    (c :num))))))))))))) [43]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(c ==> d) ==> (b ==> c) ==> b ==> d"))),12,11,30,42;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((INFINITE :(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x :A))
                        (s :A->bool)))
                      ((((<=) :num->num->bool) ((col :A->num) (x :A)))
                       (M :num)))) (x :A))))))))
             (((!) :(A->bool)->bool)
              (\(n :A).
               ((((==>) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (n :A))
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           (s :A->bool)))
                         ((((<=) :num->num->bool)
                           ((col :A->num) (x :A))) (M :num)))) (x :A))))))))
                ((((<=) :num->num->bool) ((col :A->num) (n :A)))
                 (M :num)))))))
           (((?) :(num->bool)->bool)
            (\(c :num).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x :A))
                           (s :A->bool)))
                         ((((<=) :num->num->bool)
                           ((col :A->num) (x :A))) (M :num)))) (x :A))))))))
                ((((/\) :bool->bool->bool)
                  ((INFINITE :(A->bool)->bool) (t :A->bool)))
                 (((!) :(A->bool)->bool)
                  (\(n :A).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (n :A)) (t :A->bool)))
                    ((((=) :num->num->bool) ((col :A->num) (n :A)))
                     (c :num)))))))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(A->bool)->bool)
            (\(n :A).
             ((((==>) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (n :A))
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x :A))
                         (s :A->bool)))
                       ((((<=) :num->num->bool) ((col :A->num) (x :A)))
                        (M :num)))) (x :A))))))))
              ((((<=) :num->num->bool) ((col :A->num) (n :A)))
               (M :num))))))
          (((?) :(num->bool)->bool)
           (\(c :num).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool)))
               ((((/\) :bool->bool->bool)
                 ((INFINITE :(A->bool)->bool) (t :A->bool)))
                (((!) :(A->bool)->bool)
                 (\(n :A).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :A->(A->bool)->bool) (n :A)) (t :A->bool)))
                   ((((=) :num->num->bool) ((col :A->num) (n :A)))
                    (c :num))))))))))))) [44]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC []),12,11,30,43;
        (!(n:A).
             (n:A) IN
             {(x:A) | (x:A) IN (s:A->bool) /\
                      (col:A->num) (x:A) <= (M:num)}
             ==> (col:A->num) (n:A) <= (M:num))
        ==> (?(c:num) (t:A->bool).
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (!(n:A).
                      (n:A) IN (t:A->bool)
                      ==> (col:A->num) (n:A) = (c:num))) [45] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "col:A->num";
        parse_term "{ x:A | x IN s /\\ col x <= M}"]))),9,12,11,30,44;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!n:A. n IN { x | x IN s /\\ col x <= M } ==> col(n) <= M")
  MP_TAC),9,12,11,30,31,45;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "INFINITE { x:A | x IN s /\\ (col x = SUC M) } \\/\n      INFINITE { x:A | x IN s /\\ col x <= M}")
  DISJ_CASES_TAC),9,12,11,23,24,29;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),9,10;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),7,8;
|miz}));;

let COLOURING_THM = Miz3_inline.prove(
  `!M col. (!n. col n <= M) ==>
           ?c s. INFINITE(s) /\ !n:num. n IN s ==> (col(n) = c)`,
  ("@binding:100/ramsey.ml:1058:4:COLOURING_THM:0", {miz|!(M:num) (col:num->num).
    (!(n:num). (col:num->num) (n:num) <= (M:num))
    ==> (?(c:num) (s:num->bool).
             (INFINITE:(num->bool)->bool) (s:num->bool) /\
             (!(n:num).
                  (n:num) IN (s:num->bool)
                  ==> (col:num->num) (n:num) = (c:num))) [1]
proof
  let M be num;
  let col be num->num;
  assume !(n:num). (col:num->num) (n:num) <= (M:num) [2];
  !(t:num->bool) (c:num).
      (t:num->bool) SUBSET (:num) /\
      (INFINITE:(num->bool)->bool) (t:num->bool) /\
      (!(n:num).
           (n:num) IN (t:num->bool)
           ==> (col:num->num) (n:num) = (c:num))
      ==> (?(c:num) (s:num->bool).
               (INFINITE:(num->bool)->bool) (s:num->bool) /\
               (!(n:num).
                    (n:num) IN (s:num->bool)
                    ==> (col:num->num) (n:num) = (c:num))) [3]
  proof
    let t be num->bool;
    let c be num;
    assume (t:num->bool) SUBSET (:num) /\
           (INFINITE:(num->bool)->bool) (t:num->bool) /\
           (!(n:num).
                (n:num) IN (t:num->bool)
                ==> (col:num->num) (n:num) = (c:num)) [4];
    (INFINITE:(num->bool)->bool) (t:num->bool) /\
    (!(n:num).
         (n:num) IN (t:num->bool) ==> (col:num->num) (n:num) = (c:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "c:num"; parse_term "t:num->bool"]),2,4,5;
  (?(c:num) (t:num->bool).
       (t:num->bool) SUBSET (:num) /\
       (INFINITE:(num->bool)->bool) (t:num->bool) /\
       (!(n:num).
            (n:num) IN (t:num->bool)
            ==> (col:num->num) (n:num) = (c:num)))
  ==> (?(c:num) (s:num->bool).
           (INFINITE:(num->bool)->bool) (s:num->bool) /\
           (!(n:num).
                (n:num) IN (s:num->bool)
                ==> (col:num->num) (n:num) = (c:num))) [6] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "c:num")
     (X_CHOOSE_TAC (parse_term "t:num->bool")))),2,3;
  ((INFINITE:(num->bool)->bool) (:num) /\
   (!(n:num). (n:num) IN (:num) ==> (col:num->num) (n:num) <= (M:num))
   ==> (?(c:num) (t:num->bool).
            (t:num->bool) SUBSET (:num) /\
            (INFINITE:(num->bool)->bool) (t:num->bool) /\
            (!(n:num).
                 (n:num) IN (t:num->bool)
                 ==> (col:num->num) (n:num) = (c:num))))
  ==> (?(c:num) (s:num->bool).
           (INFINITE:(num->bool)->bool) (s:num->bool) /\
           (!(n:num).
                (n:num) IN (s:num->bool)
                ==> (col:num->num) (n:num) = (c:num))) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [num_INFINITE]),2,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "M:num";
     parse_term "col:num->num";
     parse_term "UNIV:num->bool"] COLOURING_LEMMA)),2,7;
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
(!(C:(A->bool)->num) (s:A->bool).
     (INFINITE:(A->bool)->bool) (s:A->bool) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) HAS_SIZE (N:num)
          ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
     ==> (?(t:A->bool) (c:num).
              (INFINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET (s:A->bool) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num) (u:A->bool) = (c:num))))
==> (!(C:(A->bool)->num) (s:A->bool).
         (INFINITE:(A->bool)->bool) (s:A->bool) /\
         (!(t:A->bool).
              (t:A->bool) SUBSET (s:A->bool) /\
              (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
              ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
         ==> (?(t:A->bool) (c:num).
                  (INFINITE:(A->bool)->bool) (t:A->bool) /\
                  (t:A->bool) SUBSET (s:A->bool) /\
                  ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
                  (!(u:A->bool).
                       (u:A->bool) SUBSET (t:A->bool) /\
                       (u:A->bool) HAS_SIZE (N:num)
                       ==> (C:(A->bool)->num)
                           (((@):(A->bool)->A) (s:A->bool) INSERT
                            (u:A->bool)) =
                           (c:num)))) [1]
proof
  !(C:(A->bool)->num) (s:A->bool).
      (!(t:A->bool).
           (t:A->bool) SUBSET (s:A->bool) /\
           (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
      ==> (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(C:(A->bool)->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:A->bool) (c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> (C:(A->bool)->num) (u:A->bool) =
                                 (c:num))))
      ==> (?(t:A->bool) (c:num).
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
               (!(u:A->bool).
                    (u:A->bool) SUBSET (t:A->bool) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        (((@):(A->bool)->A) (s:A->bool) INSERT
                         (u:A->bool)) =
                        (c:num))) [2]
  proof
    let C be (A->bool)->num;
    let s be A->bool;
    assume !(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
               ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [3];
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
    !(t:A->bool).
        (t:A->bool) HAS_SIZE (N:num)
        ==> (t:A->bool) SUBSET
            (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
        ==> (C:(A->bool)->num)
            (((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool)) <=
            (M:num) [5]
    proof
      let t be A->bool;
      assume (t:A->bool) HAS_SIZE (N:num) [6];
      assume (t:A->bool) SUBSET
             (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) [7];
      (!(x:A).
           (x:A) IN (t:A->bool)
           ==> (x:A) IN (s:A->bool) /\
               ~((x:A) = ((@):(A->bool)->A) (s:A->bool)))
      ==> (!(x:A).
               (x:A) = ((@):(A->bool)->A) (s:A->bool) \/
               (x:A) IN (t:A->bool)
               ==> (x:A) IN (s:A->bool)) [8]
      proof
        assume !(x:A).
                   (x:A) IN (t:A->bool)
                   ==> (x:A) IN (s:A->bool) /\
                       ~((x:A) = ((@):(A->bool)->A) (s:A->bool)) [9];
        !(x:A).
            (x:A) = ((@):(A->bool)->A) (s:A->bool) \/
            (x:A) IN (t:A->bool)
            ==> (x:A) IN (s:A->bool) [10]
        proof
          let x be A;
          (x:A) = ((@):(A->bool)->A) (s:A->bool)
          ==> (x:A) IN (s:A->bool) [11]
          proof
            assume (x:A) = ((@):(A->bool)->A) (s:A->bool) [12];
            ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),4,3,6,9,12,4;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,9,12,13;
          (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool) [14]
          proof
            assume (x:A) IN (t:A->bool) [15];
            (x:A) IN (s:A->bool) /\
            ~((x:A) = ((@):(A->bool)->A) (s:A->bool))
            ==> (x:A) IN (s:A->bool) [16]
            proof
              assume (x:A) IN (s:A->bool) /\
                     ~((x:A) = ((@):(A->bool)->A) (s:A->bool)) [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,9,15,17;
            (x:A) IN (s:A->bool) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN ASSUME_TAC)),4,3,6,9,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,6,9,15,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),4,3,6,9,11,14;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_TAC),4,3,6,9,10;
      (t:A->bool) SUBSET
      (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
      ==> ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) SUBSET
          (s:A->bool) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_INSERT; IN_DELETE; NOT_IN_EMPTY]),4,3,6,8;
      ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) SUBSET
      (s:A->bool) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s :A))")),4,3,7,6,19;
      ((@):(A->bool)->A) (s:A->bool) IN (t:A->bool) ==> (F:bool) [21]
      proof
        assume ((@):(A->bool)->A) (s:A->bool) IN (t:A->bool) [22];
        (((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)
         ==> ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) =
               ((@):(A->bool)->A) (s:A->bool)))
        ==> (F:bool) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,6,22;
        ~(!(x:A).
              (x:A) IN (t:A->bool)
              ==> (x:A) IN (s:A->bool) /\
                  ~((x:A) = ((@):(A->bool)->A) (s:A->bool))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(@)s:A")))),4,3,6,22,23;
        (t:A->bool) SUBSET
        (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
        ==> (F:bool) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_DELETE]),4,3,6,22,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "t SUBSET (s DELETE ((@) s :A))")),4,3,7,6,22,25;
      ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,3,7,6,21;
      ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
      (t:A->bool) HAS_SIZE (N:num) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,7,6,26;
      ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) HAS_SIZE
      (SUC:num->num) (N:num) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_INSERT),4,3,7,6,27;
      ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) SUBSET
      (s:A->bool) /\
      ((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool) HAS_SIZE
      (SUC:num->num) (N:num) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,6,20,28;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,7,6,29;
    !(t:A->bool).
        (t:A->bool) SUBSET
        (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
        (t:A->bool) HAS_SIZE (N:num)
        ==> (C:(A->bool)->num)
            (((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool)) <=
            (M:num) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    !(t:A->bool).
        (?(c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET
             (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num)))
        ==> (?(t:A->bool) (c:num).
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
                 (!(u:A->bool).
                      (u:A->bool) SUBSET (t:A->bool) /\
                      (u:A->bool) HAS_SIZE (N:num)
                      ==> (C:(A->bool)->num)
                          (((@):(A->bool)->A) (s:A->bool) INSERT
                           (u:A->bool)) =
                          (c:num))) [31]
    proof
      let t be A->bool;
      !(c:num).
          (!(u:A->bool).
               (u:A->bool) SUBSET (t:A->bool) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) (s:A->bool) INSERT (u:A->bool)) =
                   (c:num))
          ==> (t:A->bool) SUBSET
              (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)
          ==> (INFINITE:(A->bool)->bool) (t:A->bool)
          ==> (?(t:A->bool) (c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (s:A->bool) /\
                   ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (N:num)
                        ==> (C:(A->bool)->num)
                            (((@):(A->bool)->A) (s:A->bool) INSERT
                             (u:A->bool)) =
                            (c:num))) [32]
      proof
        let c be num;
        assume !(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) (s:A->bool) INSERT
                        (u:A->bool)) =
                       (c:num) [33];
        assume (t:A->bool) SUBSET
               (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) [34];
        assume (INFINITE:(A->bool)->bool) (t:A->bool) [35];
        (!(u:A->bool).
             (!(x:A). (x:A) IN (u:A->bool) ==> (x:A) IN (t:A->bool)) /\
             (u:A->bool) HAS_SIZE (N:num)
             ==> (C:(A->bool)->num)
                 (((@):(A->bool)->A) (s:A->bool) INSERT (u:A->bool)) =
                 (c:num))
        ==> (!(x:A).
                 (x:A) IN (t:A->bool)
                 ==> (x:A) IN (s:A->bool) /\
                     ~((x:A) = ((@):(A->bool)->A) (s:A->bool)))
        ==> (INFINITE:(A->bool)->bool) (t:A->bool)
        ==> (!(t:A->bool).
                 (!(x:A).
                      (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool)) /\
                 (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                 ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
        ==> (t:A->bool) SUBSET (s:A->bool) /\
            ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) [36]
        proof
          assume !(u:A->bool).
                     (!(x:A).
                          (x:A) IN (u:A->bool) ==> (x:A) IN (t:A->bool)) /\
                     (u:A->bool) HAS_SIZE (N:num)
                     ==> (C:(A->bool)->num)
                         (((@):(A->bool)->A) (s:A->bool) INSERT
                          (u:A->bool)) =
                         (c:num) [37];
          assume !(x:A).
                     (x:A) IN (t:A->bool)
                     ==> (x:A) IN (s:A->bool) /\
                         ~((x:A) = ((@):(A->bool)->A) (s:A->bool)) [38];
          assume (INFINITE:(A->bool)->bool) (t:A->bool) [39];
          assume !(t:A->bool).
                     (!(x:A).
                          (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool)) /\
                     (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                     ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [40];
          !(x:A). (x:A) IN (t:A->bool) ==> (x:A) IN (s:A->bool) [41]
          proof
            let x be A;
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (DISCH_THEN (ANTE_RES_THEN (fun th -> REWRITE_TAC [th]))),4,40,39,38,37;
          (t:A->bool) SUBSET (s:A->bool) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,40,39,38,37,41;
          ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) /\
          ~(((@):(A->bool)->A) (s:A->bool) =
            ((@):(A->bool)->A) (s:A->bool))
          ==> (F:bool) [43]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC []),4,40,39,38,37;
          ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,40,39,38,37,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,40,39,38,37,42,44;
        (t:A->bool) SUBSET (s:A->bool) /\
        ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) [45]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET; IN_DELETE])),4,3,35,34,33,36;
        (INFINITE:(A->bool)->bool) (t:A->bool) /\
        (t:A->bool) SUBSET (s:A->bool) /\
        ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
        (!(u:A->bool).
             (u:A->bool) SUBSET (t:A->bool) /\
             (u:A->bool) HAS_SIZE (N:num)
             ==> (C:(A->bool)->num)
                 (((@):(A->bool)->A) (s:A->bool) INSERT (u:A->bool)) =
                 (c:num)) [46]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,35,34,33,45;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "t:A->bool"; parse_term "c:num"]),4,3,35,34,33,46;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num") STRIP_ASSUME_TAC)),4,3,32;
    (?(t:A->bool) (c:num).
         (INFINITE:(A->bool)->bool) (t:A->bool) /\
         (t:A->bool) SUBSET
         (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
         (!(u:A->bool).
              (u:A->bool) SUBSET (t:A->bool) /\
              (u:A->bool) HAS_SIZE (N:num)
              ==> (C:(A->bool)->num)
                  (((@):(A->bool)->A) (s:A->bool) INSERT (u:A->bool)) =
                  (c:num)))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num))) [47]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:A->bool") MP_TAC)),4,3,31;
    ((!(t:A->bool).
          (t:A->bool) SUBSET
          (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
          (t:A->bool) HAS_SIZE (N:num)
          ==> (C:(A->bool)->num)
              (((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool)) <=
              (M:num))
     ==> (?(t:A->bool) (c:num).
              (INFINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET
              (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) (s:A->bool) INSERT
                        (u:A->bool)) =
                       (c:num))))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num))) [48] by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o)
     ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t]))
        (funpow 2 ((o) fst dest_imp))) snd)),4,3,30,47;
    ((INFINITE:(A->bool)->bool)
     ((s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET
          (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
          (t:A->bool) HAS_SIZE (N:num)
          ==> (C:(A->bool)->num)
              (((@):(A->bool)->A) (s:A->bool) INSERT (t:A->bool)) <=
              (M:num))
     ==> (?(t:A->bool) (c:num).
              (INFINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET
              (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) (s:A->bool) INSERT
                        (u:A->bool)) =
                       (c:num))))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num))) [49]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INFINITE_DELETE]),4,3,48;
    ((INFINITE:(A->bool)->bool)
     ((s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool)) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET
          (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
          (t:A->bool) HAS_SIZE (N:num)
          ==> (\(u:A->bool).
                   (C:(A->bool)->num)
                   (((@):(A->bool)->A) (s:A->bool) INSERT (u:A->bool)))
              (t:A->bool) <=
              (M:num))
     ==> (?(t:A->bool) (c:num).
              (INFINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET
              (s:A->bool) DELETE ((@):(A->bool)->A) (s:A->bool) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (\(u:A->bool).
                            (C:(A->bool)->num)
                            (((@):(A->bool)->A) (s:A->bool) INSERT
                             (u:A->bool)))
                       (u:A->bool) =
                       (c:num))))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num))) [50]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (BETA_TAC)),4,3,49;
    (!(s':A->bool).
         (INFINITE:(A->bool)->bool) (s':A->bool) /\
         (!(t:A->bool).
              (t:A->bool) SUBSET (s':A->bool) /\
              (t:A->bool) HAS_SIZE (N:num)
              ==> (\(u:A->bool).
                       (C:(A->bool)->num)
                       (((@):(A->bool)->A) (s:A->bool) INSERT
                        (u:A->bool)))
                  (t:A->bool) <=
                  (M:num))
         ==> (?(t:A->bool) (c:num).
                  (INFINITE:(A->bool)->bool) (t:A->bool) /\
                  (t:A->bool) SUBSET (s':A->bool) /\
                  (!(u:A->bool).
                       (u:A->bool) SUBSET (t:A->bool) /\
                       (u:A->bool) HAS_SIZE (N:num)
                       ==> (\(u:A->bool).
                                (C:(A->bool)->num)
                                (((@):(A->bool)->A) (s:A->bool) INSERT
                                 (u:A->bool)))
                           (u:A->bool) =
                           (c:num))))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      (((@):(A->bool)->A) (s:A->bool) INSERT
                       (u:A->bool)) =
                      (c:num))) [51]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s DELETE ((@)s:A)"))))),4,3,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "\\u. C (((@) s :A) INSERT u):num")))),4,3,51;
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
(!(C:(A->bool)->num) (s:A->bool).
     (INFINITE:(A->bool)->bool) (s:A->bool) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
          ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
     ==> (?(t:A->bool) (c:num).
              (INFINITE:(A->bool)->bool) (t:A->bool) /\
              (t:A->bool) SUBSET (s:A->bool) /\
              ~(((@):(A->bool)->A) (s:A->bool) IN (t:A->bool)) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET (t:A->bool) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) (s:A->bool) INSERT
                        (u:A->bool)) =
                       (c:num))))
==> (!(C:(A->bool)->num) (s:A->bool).
         (INFINITE:(A->bool)->bool) (s:A->bool) /\
         (!(t:A->bool).
              (t:A->bool) SUBSET (s:A->bool) /\
              (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
              ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
         ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
                  (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
                  (!(n:num).
                       (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
                  (!(n:num).
                       (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                       (t:num->A->bool) (n:num)) /\
                  (!(n:num).
                       ~((x:num->A) (n:num) IN
                         (t:num->A->bool) (n:num))) /\
                  (!(n:num).
                       (x:num->A) ((SUC:num->num) (n:num)) IN
                       (t:num->A->bool) (n:num)) /\
                  (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
                  (!(n:num) (u:A->bool).
                       (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                       (u:A->bool) HAS_SIZE (N:num)
                       ==> (C:(A->bool)->num)
                           ((x:num->A) (n:num) INSERT (u:A->bool)) =
                           (col:num->num) (n:num)))) [1]
proof
  !(s:A->bool) (C:(A->bool)->num).
      (!(t:A->bool).
           (t:A->bool) SUBSET (s:A->bool) /\
           (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
      ==> (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(C:(A->bool)->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:A->bool) (c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (s:A->bool) /\
                        ~(((@):(A->bool)->A) (s:A->bool) IN
                          (t:A->bool)) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> (C:(A->bool)->num)
                                 (((@):(A->bool)->A) (s:A->bool) INSERT
                                  (u:A->bool)) =
                                 (c:num))))
      ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
               (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
               (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
               (!(n:num).
                    (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                    (t:num->A->bool) (n:num)) /\
               (!(n:num).
                    ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) IN
                    (t:num->A->bool) (n:num)) /\
               (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
               (!(n:num) (u:A->bool).
                    (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        ((x:num->A) (n:num) INSERT (u:A->bool)) =
                        (col:num->num) (n:num))) [2]
  proof
    let s be A->bool;
    let C be (A->bool)->num;
    assume !(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
               ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [3];
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
    assume !(C:(A->bool)->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:A->bool) (c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (s:A->bool) /\
                        ~(((@):(A->bool)->A) (s:A->bool) IN
                          (t:A->bool)) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> (C:(A->bool)->num)
                                 (((@):(A->bool)->A) (s:A->bool) INSERT
                                  (u:A->bool)) =
                                 (c:num))) [5];
    !(f:num->A->bool).
        (!(n:num).
             (f:num->A->bool) ((SUC:num->num) (n:num)) =
             (@(t:A->bool).
                  ?(c:num).
                      (INFINITE:(A->bool)->bool) (t:A->bool) /\
                      (t:A->bool) SUBSET (f:num->A->bool) (n:num) /\
                      ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                        (t:A->bool)) /\
                      (!(u:A->bool).
                           (u:A->bool) SUBSET (t:A->bool) /\
                           (u:A->bool) HAS_SIZE (N:num)
                           ==> (C:(A->bool)->num)
                               (((@):(A->bool)->A)
                                ((f:num->A->bool) (n:num)) INSERT
                                (u:A->bool)) =
                               (c:num))))
        ==> (f:num->A->bool) 0 = (s:A->bool)
        ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
                 (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
                 (!(n:num).
                      (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
                 (!(n:num).
                      (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                      (t:num->A->bool) (n:num)) /\
                 (!(n:num).
                      ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
                 (!(n:num).
                      (x:num->A) ((SUC:num->num) (n:num)) IN
                      (t:num->A->bool) (n:num)) /\
                 (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
                 (!(n:num) (u:A->bool).
                      (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                      (u:A->bool) HAS_SIZE (N:num)
                      ==> (C:(A->bool)->num)
                          ((x:num->A) (n:num) INSERT (u:A->bool)) =
                          (col:num->num) (n:num))) [6]
    proof
      let f be num->A->bool;
      assume !(n:num).
                 (f:num->A->bool) ((SUC:num->num) (n:num)) =
                 (@(t:A->bool).
                      ?(c:num).
                          (INFINITE:(A->bool)->bool) (t:A->bool) /\
                          (t:A->bool) SUBSET (f:num->A->bool) (n:num) /\
                          ~(((@):(A->bool)->A)
                            ((f:num->A->bool) (n:num)) IN
                            (t:A->bool)) /\
                          (!(u:A->bool).
                               (u:A->bool) SUBSET (t:A->bool) /\
                               (u:A->bool) HAS_SIZE (N:num)
                               ==> (C:(A->bool)->num)
                                   (((@):(A->bool)->A)
                                    ((f:num->A->bool) (n:num)) INSERT
                                    (u:A->bool)) =
                                   (c:num))) [7];
      assume (f:num->A->bool) 0 = (s:A->bool) [8];
      (f:num->A->bool) 0 SUBSET (s:A->bool) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),5,4,3,8,7;
      (INFINITE:(A->bool)->bool) ((f:num->A->bool) 0) /\
      (!(t:A->bool).
           (t:A->bool) SUBSET (f:num->A->bool) 0 /\
           (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7;
      ?(t:A->bool) (c:num).
          (INFINITE:(A->bool)->bool) (t:A->bool) /\
          (t:A->bool) SUBSET (f:num->A->bool) 0 /\
          ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN (t:A->bool)) /\
          (!(u:A->bool).
               (u:A->bool) SUBSET (t:A->bool) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                    (u:A->bool)) =
                   (c:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,10;
      ?(c:num).
          (INFINITE:(A->bool)->bool)
          (@(t:A->bool).
               ?(c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (f:num->A->bool) 0 /\
                   ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
                     (t:A->bool)) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (N:num)
                        ==> (C:(A->bool)->num)
                            (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                             (u:A->bool)) =
                            (c:num))) /\
          (@(t:A->bool).
               ?(c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (f:num->A->bool) 0 /\
                   ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
                     (t:A->bool)) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (N:num)
                        ==> (C:(A->bool)->num)
                            (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                             (u:A->bool)) =
                            (c:num))) SUBSET
          (f:num->A->bool) 0 /\
          ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
            (@(t:A->bool).
                 ?(c:num).
                     (INFINITE:(A->bool)->bool) (t:A->bool) /\
                     (t:A->bool) SUBSET (f:num->A->bool) 0 /\
                     ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
                       (t:A->bool)) /\
                     (!(u:A->bool).
                          (u:A->bool) SUBSET (t:A->bool) /\
                          (u:A->bool) HAS_SIZE (N:num)
                          ==> (C:(A->bool)->num)
                              (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                               (u:A->bool)) =
                              (c:num)))) /\
          (!(u:A->bool).
               (u:A->bool) SUBSET
               (@(t:A->bool).
                    ?(c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (f:num->A->bool) 0 /\
                        ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
                          (t:A->bool)) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> (C:(A->bool)->num)
                                 (((@):(A->bool)->A)
                                  ((f:num->A->bool) 0) INSERT
                                  (u:A->bool)) =
                                 (c:num))) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                    (u:A->bool)) =
                   (c:num)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,11;
      ?(c:num).
          (INFINITE:(A->bool)->bool)
          ((f:num->A->bool) ((SUC:num->num) 0)) /\
          (f:num->A->bool) ((SUC:num->num) 0) SUBSET (f:num->A->bool) 0 /\
          ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
            (f:num->A->bool) ((SUC:num->num) 0)) /\
          (!(u:A->bool).
               (u:A->bool) SUBSET (f:num->A->bool) ((SUC:num->num) 0) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                    (u:A->bool)) =
                   (c:num)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "0")))),5,4,3,8,7,12;
      !(c:num) (n:num).
          (!(u:A->bool).
               (u:A->bool) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num)) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                    (u:A->bool)) =
                   (c:num))
          ==> ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (f:num->A->bool) ((SUC:num->num) (n:num)))
          ==> (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
              (f:num->A->bool) (n:num)
          ==> (INFINITE:(A->bool)->bool)
              ((f:num->A->bool) ((SUC:num->num) (n:num)))
          ==> (f:num->A->bool) (n:num) SUBSET (s:A->bool)
          ==> (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
              (s:A->bool) [14]
      proof
        let c n be num;
        assume !(u:A->bool).
                   (u:A->bool) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                        (u:A->bool)) =
                       (c:num) [15];
        assume ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                 (f:num->A->bool) ((SUC:num->num) (n:num))) [16];
        assume (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (f:num->A->bool) (n:num) [17];
        assume (INFINITE:(A->bool)->bool)
               ((f:num->A->bool) ((SUC:num->num) (n:num))) [18];
        assume (f:num->A->bool) (n:num) SUBSET (s:A->bool) [19];
        (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
        (f:num->A->bool) (n:num) /\
        (f:num->A->bool) (n:num) SUBSET (s:A->bool) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,19,18,17,16,15,17,19;
        ?(t:A->bool).
            (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
            (t:A->bool) /\
            (t:A->bool) SUBSET (s:A->bool) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f(n:num):A->bool")),5,4,3,8,7,19,18,17,16,15,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),5,4,3,8,7,19,18,17,16,15,21;
      !(c:num) (n:num).
          (!(u:A->bool).
               (u:A->bool) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num)) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                    (u:A->bool)) =
                   (c:num))
          ==> ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (f:num->A->bool) ((SUC:num->num) (n:num)))
          ==> (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
              (f:num->A->bool) (n:num)
          ==> (INFINITE:(A->bool)->bool)
              ((f:num->A->bool) ((SUC:num->num) (n:num)))
          ==> (f:num->A->bool) (n:num) SUBSET (s:A->bool)
          ==> (?(c:num).
                   (INFINITE:(A->bool)->bool)
                   ((f:num->A->bool)
                   ((SUC:num->num) ((SUC:num->num) (n:num)))) /\
                   (f:num->A->bool)
                   ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                   ~(((@):(A->bool)->A)
                     ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                     (f:num->A->bool)
                     ((SUC:num->num) ((SUC:num->num) (n:num)))) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET
                        (f:num->A->bool)
                        ((SUC:num->num) ((SUC:num->num) (n:num))) /\
                        (u:A->bool) HAS_SIZE (N:num)
                        ==> (C:(A->bool)->num)
                            (((@):(A->bool)->A)
                             ((f:num->A->bool)
                             ((SUC:num->num) (n:num))) INSERT
                             (u:A->bool)) =
                            (c:num))) [22]
      proof
        let c n be num;
        assume !(u:A->bool).
                   (u:A->bool) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                        (u:A->bool)) =
                       (c:num) [23];
        assume ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                 (f:num->A->bool) ((SUC:num->num) (n:num))) [24];
        assume (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (f:num->A->bool) (n:num) [25];
        assume (INFINITE:(A->bool)->bool)
               ((f:num->A->bool) ((SUC:num->num) (n:num))) [26];
        assume (f:num->A->bool) (n:num) SUBSET (s:A->bool) [27];
        !(t:A->bool).
            (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
            ==> (t:A->bool) SUBSET
                (f:num->A->bool) ((SUC:num->num) (n:num))
            ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [28]
        proof
          let t be A->bool;
          assume (t:A->bool) HAS_SIZE (SUC:num->num) (N:num) [29];
          assume (t:A->bool) SUBSET
                 (f:num->A->bool) ((SUC:num->num) (n:num)) [30];
          (s:A->bool) SUBSET (s:A->bool) [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC SUBSET_REFL),5,4,3,8,7,27,26,25,24,23,30,29;
          (t:A->bool) SUBSET (s:A->bool) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (then_ (MATCH_MP_TAC SUBSET_TRANS)
     (FIRST_ASSUM
        (fun th ->
           thenl_ (then_ (EXISTS_TAC (rand (concl th))) CONJ_TAC)
             [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])))),5,4,3,8,7,27,26,25,24,23,30,29,31;
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) HAS_SIZE (SUC:num->num) (N:num) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,27,26,25,24,23,30,29,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,27,26,25,24,23,30,29,33;
        !(t:A->bool).
            (t:A->bool) SUBSET
            (f:num->A->bool) ((SUC:num->num) (n:num)) /\
            (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
            ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,8,7,27,26,25,24,23,28;
        (INFINITE:(A->bool)->bool)
        ((f:num->A->bool) ((SUC:num->num) (n:num))) /\
        (!(t:A->bool).
             (t:A->bool) SUBSET
             (f:num->A->bool) ((SUC:num->num) (n:num)) /\
             (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
             ==> (C:(A->bool)->num) (t:A->bool) <= (M:num)) [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,27,26,25,24,23,26,34;
        ?(t:A->bool) (c:num).
            (INFINITE:(A->bool)->bool) (t:A->bool) /\
            (t:A->bool) SUBSET
            (f:num->A->bool) ((SUC:num->num) (n:num)) /\
            ~(((@):(A->bool)->A)
              ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
              (t:A->bool)) /\
            (!(u:A->bool).
                 (u:A->bool) SUBSET (t:A->bool) /\
                 (u:A->bool) HAS_SIZE (N:num)
                 ==> (C:(A->bool)->num)
                     (((@):(A->bool)->A)
                      ((f:num->A->bool) ((SUC:num->num) (n:num))) INSERT
                      (u:A->bool)) =
                     (c:num)) [36]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,27,26,25,24,23,35;
        ?(c:num).
            (INFINITE:(A->bool)->bool)
            (@(t:A->bool).
                 ?(c:num).
                     (INFINITE:(A->bool)->bool) (t:A->bool) /\
                     (t:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     ~(((@):(A->bool)->A)
                       ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                       (t:A->bool)) /\
                     (!(u:A->bool).
                          (u:A->bool) SUBSET (t:A->bool) /\
                          (u:A->bool) HAS_SIZE (N:num)
                          ==> (C:(A->bool)->num)
                              (((@):(A->bool)->A)
                               ((f:num->A->bool)
                               ((SUC:num->num) (n:num))) INSERT
                               (u:A->bool)) =
                              (c:num))) /\
            (@(t:A->bool).
                 ?(c:num).
                     (INFINITE:(A->bool)->bool) (t:A->bool) /\
                     (t:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     ~(((@):(A->bool)->A)
                       ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                       (t:A->bool)) /\
                     (!(u:A->bool).
                          (u:A->bool) SUBSET (t:A->bool) /\
                          (u:A->bool) HAS_SIZE (N:num)
                          ==> (C:(A->bool)->num)
                              (((@):(A->bool)->A)
                               ((f:num->A->bool)
                               ((SUC:num->num) (n:num))) INSERT
                               (u:A->bool)) =
                              (c:num))) SUBSET
            (f:num->A->bool) ((SUC:num->num) (n:num)) /\
            ~(((@):(A->bool)->A)
              ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
              (@(t:A->bool).
                   ?(c:num).
                       (INFINITE:(A->bool)->bool) (t:A->bool) /\
                       (t:A->bool) SUBSET
                       (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                       ~(((@):(A->bool)->A)
                         ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                         (t:A->bool)) /\
                       (!(u:A->bool).
                            (u:A->bool) SUBSET (t:A->bool) /\
                            (u:A->bool) HAS_SIZE (N:num)
                            ==> (C:(A->bool)->num)
                                (((@):(A->bool)->A)
                                 ((f:num->A->bool)
                                 ((SUC:num->num) (n:num))) INSERT
                                 (u:A->bool)) =
                                (c:num)))) /\
            (!(u:A->bool).
                 (u:A->bool) SUBSET
                 (@(t:A->bool).
                      ?(c:num).
                          (INFINITE:(A->bool)->bool) (t:A->bool) /\
                          (t:A->bool) SUBSET
                          (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                          ~(((@):(A->bool)->A)
                            ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                            (t:A->bool)) /\
                          (!(u:A->bool).
                               (u:A->bool) SUBSET (t:A->bool) /\
                               (u:A->bool) HAS_SIZE (N:num)
                               ==> (C:(A->bool)->num)
                                   (((@):(A->bool)->A)
                                    ((f:num->A->bool)
                                    ((SUC:num->num) (n:num))) INSERT
                                    (u:A->bool)) =
                                   (c:num))) /\
                 (u:A->bool) HAS_SIZE (N:num)
                 ==> (C:(A->bool)->num)
                     (((@):(A->bool)->A)
                      ((f:num->A->bool) ((SUC:num->num) (n:num))) INSERT
                      (u:A->bool)) =
                     (c:num)) [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),5,4,3,8,7,27,26,25,24,23,36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "SUC n")))),5,4,3,8,7,27,26,25,24,23,37;
      ((f:num->A->bool) 0 SUBSET (s:A->bool) /\
       (?(c:num).
            (INFINITE:(A->bool)->bool)
            ((f:num->A->bool) ((SUC:num->num) 0)) /\
            (f:num->A->bool) ((SUC:num->num) 0) SUBSET
            (f:num->A->bool) 0 /\
            ~(((@):(A->bool)->A) ((f:num->A->bool) 0) IN
              (f:num->A->bool) ((SUC:num->num) 0)) /\
            (!(u:A->bool).
                 (u:A->bool) SUBSET (f:num->A->bool) ((SUC:num->num) 0) /\
                 (u:A->bool) HAS_SIZE (N:num)
                 ==> (C:(A->bool)->num)
                     (((@):(A->bool)->A) ((f:num->A->bool) 0) INSERT
                      (u:A->bool)) =
                     (c:num)))) /\
      (!(n:num).
           (f:num->A->bool) (n:num) SUBSET (s:A->bool) /\
           (?(c:num).
                (INFINITE:(A->bool)->bool)
                ((f:num->A->bool) ((SUC:num->num) (n:num))) /\
                (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                (f:num->A->bool) (n:num) /\
                ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                  (f:num->A->bool) ((SUC:num->num) (n:num))) /\
                (!(u:A->bool).
                     (u:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     (u:A->bool) HAS_SIZE (N:num)
                     ==> (C:(A->bool)->num)
                         (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                          (u:A->bool)) =
                         (c:num)))
           ==> (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (s:A->bool) /\
               (?(c:num).
                    (INFINITE:(A->bool)->bool)
                    ((f:num->A->bool)
                    ((SUC:num->num) ((SUC:num->num) (n:num)))) /\
                    (f:num->A->bool)
                    ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
                    (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                    ~(((@):(A->bool)->A)
                      ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                      (f:num->A->bool)
                      ((SUC:num->num) ((SUC:num->num) (n:num)))) /\
                    (!(u:A->bool).
                         (u:A->bool) SUBSET
                         (f:num->A->bool)
                         ((SUC:num->num) ((SUC:num->num) (n:num))) /\
                         (u:A->bool) HAS_SIZE (N:num)
                         ==> (C:(A->bool)->num)
                             (((@):(A->bool)->A)
                              ((f:num->A->bool)
                              ((SUC:num->num) (n:num))) INSERT
                              (u:A->bool)) =
                             (c:num)))) [38]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),5,4,3,8,7,9,13,14,22;
      !(n:num).
          (f:num->A->bool) (n:num) SUBSET (s:A->bool) /\
          (?(c:num).
               (INFINITE:(A->bool)->bool)
               ((f:num->A->bool) ((SUC:num->num) (n:num))) /\
               (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (f:num->A->bool) (n:num) /\
               ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                 (f:num->A->bool) ((SUC:num->num) (n:num))) /\
               (!(u:A->bool).
                    (u:A->bool) SUBSET
                    (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                         (u:A->bool)) =
                        (c:num))) [39]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),5,4,3,8,7,38;
      (!(n:num).
           ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
             (f:num->A->bool) ((SUC:num->num) (n:num))))
      ==> (!(n:num).
               (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (f:num->A->bool) (n:num))
      ==> (!(n:num).
               (INFINITE:(A->bool)->bool)
               ((f:num->A->bool) ((SUC:num->num) (n:num))))
      ==> (!(n:num). (f:num->A->bool) (n:num) SUBSET (s:A->bool))
      ==> (!(n:num).
               ?(c:num).
                   !(u:A->bool).
                       (u:A->bool) SUBSET
                       (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                       (u:A->bool) HAS_SIZE (N:num)
                       ==> (C:(A->bool)->num)
                           (((@):(A->bool)->A)
                            ((f:num->A->bool) (n:num)) INSERT
                            (u:A->bool)) =
                           (c:num))
      ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
               (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
               (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
               (!(n:num).
                    (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                    (t:num->A->bool) (n:num)) /\
               (!(n:num).
                    ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) IN
                    (t:num->A->bool) (n:num)) /\
               (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
               (!(n:num) (u:A->bool).
                    (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        ((x:num->A) (n:num) INSERT (u:A->bool)) =
                        (col:num->num) (n:num))) [40]
      proof
        assume !(n:num).
                   ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                     (f:num->A->bool) ((SUC:num->num) (n:num))) [41];
        assume !(n:num).
                   (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                   (f:num->A->bool) (n:num) [42];
        assume !(n:num).
                   (INFINITE:(A->bool)->bool)
                   ((f:num->A->bool) ((SUC:num->num) (n:num))) [43];
        assume !(n:num). (f:num->A->bool) (n:num) SUBSET (s:A->bool) [44];
        !(col:num->num).
            (!(n:num) (u:A->bool).
                 (u:A->bool) SUBSET
                 (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                 (u:A->bool) HAS_SIZE (N:num)
                 ==> (C:(A->bool)->num)
                     (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                      (u:A->bool)) =
                     (col:num->num) (n:num))
            ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
                     (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
                     (!(n:num).
                          (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
                     (!(n:num).
                          (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                          (t:num->A->bool) (n:num)) /\
                     (!(n:num).
                          ~((x:num->A) (n:num) IN
                            (t:num->A->bool) (n:num))) /\
                     (!(n:num).
                          (x:num->A) ((SUC:num->num) (n:num)) IN
                          (t:num->A->bool) (n:num)) /\
                     (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
                     (!(n:num) (u:A->bool).
                          (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                          (u:A->bool) HAS_SIZE (N:num)
                          ==> (C:(A->bool)->num)
                              ((x:num->A) (n:num) INSERT (u:A->bool)) =
                              (col:num->num) (n:num))) [45]
        proof
          let col be num->num;
          assume !(n:num) (u:A->bool).
                     (u:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     (u:A->bool) HAS_SIZE (N:num)
                     ==> (C:(A->bool)->num)
                         (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                          (u:A->bool)) =
                         (col:num->num) (n:num) [46];
          !(n:num). (col:num->num) (n:num) <= (M:num) [47]
          proof
            let n be num;
            !(t:A->bool).
                (t:A->bool) SUBSET
                (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                (t:A->bool) HAS_SIZE (N:num)
                ==> (col:num->num) (n:num) <= (M:num) [48]
            proof
              let t be A->bool;
              (t:A->bool) HAS_SIZE (N:num)
              ==> (t:A->bool) SUBSET
                  (f:num->A->bool) ((SUC:num->num) (n:num))
              ==> (C:(A->bool)->num)
                  (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                   (t:A->bool)) =
                  (col:num->num) (n:num)
              ==> (col:num->num) (n:num) <= (M:num) [49]
              proof
                assume (t:A->bool) HAS_SIZE (N:num) [50];
                assume (t:A->bool) SUBSET
                       (f:num->A->bool) ((SUC:num->num) (n:num)) [51];
                (INFINITE:(A->bool)->bool) ((f:num->A->bool) 0) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50;
                !(n':num).
                    (INFINITE:(A->bool)->bool)
                    ((f:num->A->bool) (n':num))
                    ==> (INFINITE:(A->bool)->bool)
                        ((f:num->A->bool) ((SUC:num->num) (n':num))) [53]
                proof
                  let n' be num;
                  assume (INFINITE:(A->bool)->bool) ((f:num->A->bool) (n':num)) [54];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46,51,50,54;
                !(n:num).
                    (INFINITE:(A->bool)->bool)
                    ((f:num->A->bool) (n:num)) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,8,7,44,43,42,41,46,51,50,52,53;
                (INFINITE:(A->bool)->bool) ((f:num->A->bool) (n:num)) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),5,4,3,8,7,44,43,42,41,46,51,50,55;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (f:num->A->bool) (n:num) [57]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,51,50,56;
                ?(n':num).
                    ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                    (f:num->A->bool) (n':num) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),5,4,3,8,7,44,43,42,41,46,51,50,57;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (s:A->bool) [59]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,41,46,51,50,58;
                (t:A->bool) SUBSET
                (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                (s:A->bool) [60]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50;
                ?(t':A->bool).
                    (t:A->bool) SUBSET (t':A->bool) /\
                    (t':A->bool) SUBSET (s:A->bool) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "f(SUC n):A->bool")),5,4,3,8,7,44,43,42,41,46,51,50,60;
                (t:A->bool) SUBSET (s:A->bool) [62]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),5,4,3,8,7,44,43,42,41,46,51,50,61;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (s:A->bool) /\
                (t:A->bool) SUBSET (s:A->bool) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,51,50,59,62;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                (t:A->bool) SUBSET
                (s:A->bool) [64]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INSERT_SUBSET]),5,4,3,8,7,44,43,42,41,46,51,50,63;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                (t:A->bool)
                ==> ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                    (f:num->A->bool) ((SUC:num->num) (n:num)) [65]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM ((o) MATCH_ACCEPT_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,46,51,50;
                ~ ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                    (t:A->bool))
                ==> ~ ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                        (f:num->A->bool) ((SUC:num->num) (n:num))) [66]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),5,4,3,8,7,44,43,42,46,51,50,65;
                ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                  (f:num->A->bool) ((SUC:num->num) (n:num)))
                ==> ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                      (t:A->bool)) [67]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),5,4,3,8,7,44,43,42,46,51,50,66;
                (!(n:num).
                     ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                       (f:num->A->bool) ((SUC:num->num) (n:num))))
                ==> ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                      (t:A->bool)) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),5,4,3,8,7,44,43,42,46,51,50,67;
                ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                  (t:A->bool)) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. ~(((@)(f n):A) IN (f(SUC n)))")),5,4,3,8,7,44,43,42,41,46,51,50,68;
                ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                  (t:A->bool)) /\
                (t:A->bool) HAS_SIZE (N:num) [70]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,51,50,69;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                (t:A->bool) HAS_SIZE
                (SUC:num->num) (N:num) [71]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_INSERT),5,4,3,8,7,44,43,42,41,46,51,50,70;
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                (t:A->bool) SUBSET
                (s:A->bool) /\
                ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                (t:A->bool) HAS_SIZE
                (SUC:num->num) (N:num) [72]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,51,50,64,71;
                (C:(A->bool)->num)
                (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                 (t:A->bool)) <=
                (M:num) [73]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),5,4,3,8,7,44,43,42,41,46,51,50,72;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,3,8,7,44,43,42,41,46,51,50,73;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (ANTE_RES_THEN MP_TAC th))),5,4,3,8,7,44,43,42,41,46,49;
            (!(n':num).
                 ?(t:A->bool).
                     (t:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     (t:A->bool) HAS_SIZE (n':num))
            ==> (col:num->num) (n:num) <= (M:num) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) (CHOOSE_THEN MP_TAC) (SPEC (parse_term "N:num")))),5,4,3,8,7,44,43,42,41,46,48;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (MATCH_MP INFINITE_FINITE_CHOICE))
     (SPEC (parse_term "n:num")))),5,4,3,8,7,44,43,42,41,46,74;
          !(n:num).
              (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
              (s:A->bool) [75]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46;
          !(n:num).
              (f:num->A->bool)
              ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
              (f:num->A->bool) ((SUC:num->num) (n:num)) [76]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY (FIRST_ASSUM MATCH_ACCEPT_TAC)),5,4,3,8,7,44,43,42,41,46;
          !(n:num).
              ((@):(A->bool)->A)
              ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
              (f:num->A->bool) ((SUC:num->num) (n:num)) [77]
          proof
            let n be num;
            (INFINITE:(A->bool)->bool)
            ((f:num->A->bool) ((SUC:num->num) (n:num))) [78]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,78;
          ((@):(A->bool)->A) (s:A->bool) IN (s:A->bool) [79]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,4;
          ((@):(A->bool)->A) ((f:num->A->bool) 0) IN (s:A->bool) [80]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,79;
          !(n:num).
              ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
              (s:A->bool)
              ==> ((@):(A->bool)->A)
                  ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                  (s:A->bool) [81]
          proof
            let n be num;
            assume ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                   (s:A->bool) [82];
            (INFINITE:(A->bool)->bool)
            ((f:num->A->bool) ((SUC:num->num) (n:num))) [83]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,8,7,44,43,42,41,46,82;
            ((@):(A->bool)->A)
            ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
            (f:num->A->bool) ((SUC:num->num) (n:num)) [84]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_CHOOSE),5,4,3,8,7,44,43,42,41,46,82,83;
            ?(n':num).
                ((@):(A->bool)->A)
                ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                (f:num->A->bool) (n':num) [85]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC n")),5,4,3,8,7,44,43,42,41,46,82,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [SUBSET]))),5,4,3,8,7,44,43,42,41,46,82,85;
          !(n:num).
              ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
              (s:A->bool) [86]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),5,4,3,8,7,44,43,42,41,46,80,81;
          (!(n:num).
               (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (s:A->bool)) /\
          (!(n:num).
               (f:num->A->bool)
               ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num))) /\
          (!(n:num).
               ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                 (f:num->A->bool) ((SUC:num->num) (n:num)))) /\
          (!(n:num).
               ((@):(A->bool)->A)
               ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
               (f:num->A->bool) ((SUC:num->num) (n:num))) /\
          (!(n:num).
               ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
               (s:A->bool)) /\
          (!(n:num) (u:A->bool).
               (u:A->bool) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num)) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                    (u:A->bool)) =
                   (col:num->num) (n:num)) [87]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),5,4,3,8,7,44,43,42,41,46,75,76,41,77,86,46;
          (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
          (!(n:num).
               (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
               (s:A->bool)) /\
          (!(n:num).
               (f:num->A->bool)
               ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num))) /\
          (!(n:num).
               ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                 (f:num->A->bool) ((SUC:num->num) (n:num)))) /\
          (!(n:num).
               ((@):(A->bool)->A)
               ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
               (f:num->A->bool) ((SUC:num->num) (n:num))) /\
          (!(n:num).
               ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
               (s:A->bool)) /\
          (!(n:num) (u:A->bool).
               (u:A->bool) SUBSET
               (f:num->A->bool) ((SUC:num->num) (n:num)) /\
               (u:A->bool) HAS_SIZE (N:num)
               ==> (C:(A->bool)->num)
                   (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                    (u:A->bool)) =
                   (col:num->num) (n:num)) [88]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,8,7,44,43,42,41,46,47,87;
          ?(col:num->num).
              (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
              (!(n:num).
                   (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                   (s:A->bool)) /\
              (!(n:num).
                   (f:num->A->bool)
                   ((SUC:num->num) ((SUC:num->num) (n:num))) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num))) /\
              (!(n:num).
                   ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                     (f:num->A->bool) ((SUC:num->num) (n:num)))) /\
              (!(n:num).
                   ((@):(A->bool)->A)
                   ((f:num->A->bool) ((SUC:num->num) (n:num))) IN
                   (f:num->A->bool) ((SUC:num->num) (n:num))) /\
              (!(n:num).
                   ((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                   (s:A->bool)) /\
              (!(n:num) (u:A->bool).
                   (u:A->bool) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                        (u:A->bool)) =
                       (col:num->num) (n:num)) [89]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "col:num->num")),5,4,3,8,7,44,43,42,41,46,88;
          ?(col:num->num).
              (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
              (!(n:num).
                   (\(n:num).
                        (f:num->A->bool) ((SUC:num->num) (n:num)))
                   (n:num) SUBSET
                   (s:A->bool)) /\
              (!(n:num).
                   (\(n:num).
                        (f:num->A->bool) ((SUC:num->num) (n:num)))
                   ((SUC:num->num) (n:num)) SUBSET
                   (\(n:num).
                        (f:num->A->bool) ((SUC:num->num) (n:num)))
                   (n:num)) /\
              (!(n:num).
                   ~((\(n:num).
                          ((@):(A->bool)->A) ((f:num->A->bool) (n:num)))
                     (n:num) IN
                     (\(n:num).
                          (f:num->A->bool) ((SUC:num->num) (n:num)))
                     (n:num))) /\
              (!(n:num).
                   (\(n:num).
                        ((@):(A->bool)->A) ((f:num->A->bool) (n:num)))
                   ((SUC:num->num) (n:num)) IN
                   (\(n:num).
                        (f:num->A->bool) ((SUC:num->num) (n:num)))
                   (n:num)) /\
              (!(n:num).
                   (\(n:num).
                        ((@):(A->bool)->A) ((f:num->A->bool) (n:num)))
                   (n:num) IN
                   (s:A->bool)) /\
              (!(n:num) (u:A->bool).
                   (u:A->bool) SUBSET
                   (\(n:num).
                        (f:num->A->bool) ((SUC:num->num) (n:num)))
                   (n:num) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       ((\(n:num).
                             ((@):(A->bool)->A)
                             ((f:num->A->bool) (n:num)))
                        (n:num) INSERT
                        (u:A->bool)) =
                       (col:num->num) (n:num)) [90]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),5,4,3,8,7,44,43,42,41,46,89;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "\\n:num. f(SUC n):A->bool"; parse_term "\\n:num. (@)(f n):A"]),5,4,3,8,7,44,43,42,41,46,90;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_TAC (parse_term "col:num->num")) (CONV_RULE SKOLEM_CONV))),5,4,3,8,7,44,43,42,41,45;
      (!(n:num). (f:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
      (!(n:num).
           (INFINITE:(A->bool)->bool)
           ((f:num->A->bool) ((SUC:num->num) (n:num)))) /\
      (!(n:num).
           (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
           (f:num->A->bool) (n:num)) /\
      (!(n:num).
           ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
             (f:num->A->bool) ((SUC:num->num) (n:num)))) /\
      (!(n:num).
           ?(c:num).
               !(u:A->bool).
                   (u:A->bool) SUBSET
                   (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                        (u:A->bool)) =
                       (c:num))
      ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
               (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
               (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
               (!(n:num).
                    (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                    (t:num->A->bool) (n:num)) /\
               (!(n:num).
                    ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) IN
                    (t:num->A->bool) (n:num)) /\
               (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
               (!(n:num) (u:A->bool).
                    (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        ((x:num->A) (n:num) INSERT (u:A->bool)) =
                        (col:num->num) (n:num))) [91]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (REPEAT_TCL (CONJUNCTS_THEN2 ASSUME_TAC) MP_TAC)),5,4,3,8,7,40;
      (!(n:num).
           (f:num->A->bool) (n:num) SUBSET (s:A->bool) /\
           (?(c:num).
                (INFINITE:(A->bool)->bool)
                ((f:num->A->bool) ((SUC:num->num) (n:num))) /\
                (f:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                (f:num->A->bool) (n:num) /\
                ~(((@):(A->bool)->A) ((f:num->A->bool) (n:num)) IN
                  (f:num->A->bool) ((SUC:num->num) (n:num))) /\
                (!(u:A->bool).
                     (u:A->bool) SUBSET
                     (f:num->A->bool) ((SUC:num->num) (n:num)) /\
                     (u:A->bool) HAS_SIZE (N:num)
                     ==> (C:(A->bool)->num)
                         (((@):(A->bool)->A) ((f:num->A->bool) (n:num)) INSERT
                          (u:A->bool)) =
                         (c:num))))
      ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
               (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
               (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
               (!(n:num).
                    (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                    (t:num->A->bool) (n:num)) /\
               (!(n:num).
                    ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) IN
                    (t:num->A->bool) (n:num)) /\
               (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
               (!(n:num) (u:A->bool).
                    (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        ((x:num->A) (n:num) INSERT (u:A->bool)) =
                        (col:num->num) (n:num))) [92]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (PURE_REWRITE_TAC [LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; FORALL_AND_THM]),5,4,3,8,7,91;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. (f n) SUBSET (s:A->bool) /\\\n    ?c. INFINITE(f(SUC n)) /\\ f(SUC n) SUBSET (f n) /\\\n        ~(((@)(f n)) IN (f(SUC n))) /\\\n        !u. u SUBSET (f(SUC n)) /\\ u HAS_SIZE N ==>\n          (C(((@)(f n)) INSERT u) = c:num)")
  MP_TAC),5,4,3,8,7,39,92;
    (?(fn:num->A->bool).
         (fn:num->A->bool) 0 = (s:A->bool) /\
         (!(n:num).
              (fn:num->A->bool) ((SUC:num->num) (n:num)) =
              (@(t:A->bool).
                   ?(c:num).
                       (INFINITE:(A->bool)->bool) (t:A->bool) /\
                       (t:A->bool) SUBSET (fn:num->A->bool) (n:num) /\
                       ~(((@):(A->bool)->A) ((fn:num->A->bool) (n:num)) IN
                         (t:A->bool)) /\
                       (!(u:A->bool).
                            (u:A->bool) SUBSET (t:A->bool) /\
                            (u:A->bool) HAS_SIZE (N:num)
                            ==> (C:(A->bool)->num)
                                (((@):(A->bool)->A)
                                 ((fn:num->A->bool) (n:num)) INSERT
                                 (u:A->bool)) =
                                (c:num)))))
    ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
             (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
             (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
             (!(n:num).
                  (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                  (t:num->A->bool) (n:num)) /\
             (!(n:num).
                  ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
             (!(n:num).
                  (x:num->A) ((SUC:num->num) (n:num)) IN
                  (t:num->A->bool) (n:num)) /\
             (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
             (!(n:num) (u:A->bool).
                  (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      ((x:num->A) (n:num) INSERT (u:A->bool)) =
                      (col:num->num) (n:num))) [93]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "f:num->(A->bool)") STRIP_ASSUME_TAC)),5,4,3,6;
    (?!(fn:num->A->bool).
         (fn:num->A->bool) 0 = (s:A->bool) /\
         (!(n:num).
              (fn:num->A->bool) ((SUC:num->num) (n:num)) =
              (\(s:A->bool) (n:num).
                   @(t:A->bool).
                       ?(c:num).
                           (INFINITE:(A->bool)->bool) (t:A->bool) /\
                           (t:A->bool) SUBSET (s:A->bool) /\
                           ~(((@):(A->bool)->A) (s:A->bool) IN
                             (t:A->bool)) /\
                           (!(u:A->bool).
                                (u:A->bool) SUBSET (t:A->bool) /\
                                (u:A->bool) HAS_SIZE (N:num)
                                ==> (C:(A->bool)->num)
                                    (((@):(A->bool)->A) (s:A->bool) INSERT
                                     (u:A->bool)) =
                                    (c:num)))
              ((fn:num->A->bool) (n:num))
              (n:num)))
    ==> (?(t:num->A->bool) (x:num->A) (col:num->num).
             (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
             (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
             (!(n:num).
                  (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                  (t:num->A->bool) (n:num)) /\
             (!(n:num).
                  ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
             (!(n:num).
                  (x:num->A) ((SUC:num->num) (n:num)) IN
                  (t:num->A->bool) (n:num)) /\
             (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
             (!(n:num) (u:A->bool).
                  (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      ((x:num->A) (n:num) INSERT (u:A->bool)) =
                      (col:num->num) (n:num))) [94]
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
(!(C:(A->bool)->num) (s:A->bool).
     (INFINITE:(A->bool)->bool) (s:A->bool) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
          ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
     ==> (?(t:num->A->bool) (x:num->A) 
              (col:num->num).
              (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
              (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
              (!(n:num).
                   (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                   (t:num->A->bool) (n:num)) /\
              (!(n:num).
                   ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
              (!(n:num).
                   (x:num->A) ((SUC:num->num) (n:num)) IN
                   (t:num->A->bool) (n:num)) /\
              (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
              (!(n:num) (u:A->bool).
                   (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       ((x:num->A) (n:num) INSERT (u:A->bool)) =
                       (col:num->num) (n:num))))
==> (!(C:(A->bool)->num) (s:A->bool).
         (INFINITE:(A->bool)->bool) (s:A->bool) /\
         (!(t:A->bool).
              (t:A->bool) SUBSET (s:A->bool) /\
              (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
              ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
         ==> (?(t:A->bool) (c:num).
                  (INFINITE:(A->bool)->bool) (t:A->bool) /\
                  (t:A->bool) SUBSET (s:A->bool) /\
                  (!(u:A->bool).
                       (u:A->bool) SUBSET (t:A->bool) /\
                       (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                       ==> (C:(A->bool)->num) (u:A->bool) = (c:num)))) [1]
proof
  !(s:A->bool) (C:(A->bool)->num).
      (!(t:A->bool).
           (t:A->bool) SUBSET (s:A->bool) /\
           (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
      ==> (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(C:(A->bool)->num) 
               (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:num->A->bool) 
                        (x:num->A) 
                        (col:num->num).
                        (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
                        (!(n:num).
                             (t:num->A->bool) (n:num) SUBSET
                             (s:A->bool)) /\
                        (!(n:num).
                             (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                             (t:num->A->bool) (n:num)) /\
                        (!(n:num).
                             ~((x:num->A) (n:num) IN
                              (t:num->A->bool) (n:num))) /\
                        (!(n:num).
                             (x:num->A) ((SUC:num->num) (n:num)) IN
                             (t:num->A->bool) (n:num)) /\
                        (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
                        (!(n:num) 
                             (u:A->bool).
                             (u:A->bool) SUBSET
                             (t:num->A->bool) (n:num) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> 
                             (C:(A->bool)->num)
                             ((x:num->A) (n:num) INSERT (u:A->bool)) =
                             (col:num->num) (n:num))))
      ==> (?(t:A->bool) (c:num).
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (!(u:A->bool).
                    (u:A->bool) SUBSET (t:A->bool) /\
                    (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                    ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [2]
  proof
    let s be A->bool;
    let C be (A->bool)->num;
    assume !(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
               ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [3];
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
    !(t:num->A->bool).
        (?(x:num->A) (col:num->num).
             (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
             (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
             (!(n:num).
                  (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                  (t:num->A->bool) (n:num)) /\
             (!(n:num).
                  ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
             (!(n:num).
                  (x:num->A) ((SUC:num->num) (n:num)) IN
                  (t:num->A->bool) (n:num)) /\
             (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
             (!(n:num) (u:A->bool).
                  (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num)
                      ((x:num->A) (n:num) INSERT (u:A->bool)) =
                      (col:num->num) (n:num)))
        ==> (?(t:A->bool) (c:num).
                 (INFINITE:(A->bool)->bool) (t:A->bool) /\
                 (t:A->bool) SUBSET (s:A->bool) /\
                 (!(u:A->bool).
                      (u:A->bool) SUBSET (t:A->bool) /\
                      (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                      ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [5]
    proof
      let t be num->A->bool;
      !(x:num->A).
          (?(col:num->num).
               (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
               (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
               (!(n:num).
                    (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                    (t:num->A->bool) (n:num)) /\
               (!(n:num).
                    ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) IN
                    (t:num->A->bool) (n:num)) /\
               (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
               (!(n:num) (u:A->bool).
                    (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                    (u:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num)
                        ((x:num->A) (n:num) INSERT (u:A->bool)) =
                        (col:num->num) (n:num)))
          ==> (?(t:A->bool) (c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (s:A->bool) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                        ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [6]
      proof
        let x be num->A;
        !(col:num->num).
            (!(n:num) (u:A->bool).
                 (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                 (u:A->bool) HAS_SIZE (N:num)
                 ==> (C:(A->bool)->num)
                     ((x:num->A) (n:num) INSERT (u:A->bool)) =
                     (col:num->num) (n:num))
            ==> (!(n:num). (x:num->A) (n:num) IN (s:A->bool))
            ==> (!(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) IN
                     (t:num->A->bool) (n:num))
            ==> (!(n:num).
                     ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num)))
            ==> (!(n:num).
                     (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                     (t:num->A->bool) (n:num))
            ==> (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool))
            ==> (!(n:num). (col:num->num) (n:num) <= (M:num))
            ==> (?(t:A->bool) (c:num).
                     (INFINITE:(A->bool)->bool) (t:A->bool) /\
                     (t:A->bool) SUBSET (s:A->bool) /\
                     (!(u:A->bool).
                          (u:A->bool) SUBSET (t:A->bool) /\
                          (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                          ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [7]
        proof
          let col be num->num;
          assume !(n:num) (u:A->bool).
                     (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                     (u:A->bool) HAS_SIZE (N:num)
                     ==> (C:(A->bool)->num)
                         ((x:num->A) (n:num) INSERT (u:A->bool)) =
                         (col:num->num) (n:num) [8];
          assume !(n:num). (x:num->A) (n:num) IN (s:A->bool) [9];
          assume !(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) IN
                     (t:num->A->bool) (n:num) [10];
          assume !(n:num).
                     ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num)) [11];
          assume !(n:num).
                     (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                     (t:num->A->bool) (n:num) [12];
          assume !(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool) [13];
          assume !(n:num). (col:num->num) (n:num) <= (M:num) [14];
          !(c:num).
              (?(t:num->bool).
                   (t:num->bool) SUBSET (:num) /\
                   (INFINITE:(num->bool)->bool) (t:num->bool) /\
                   (!(n:num).
                        (n:num) IN (t:num->bool)
                        ==> (col:num->num) (n:num) = (c:num)))
              ==> (?(t:A->bool) (c:num).
                       (INFINITE:(A->bool)->bool) (t:A->bool) /\
                       (t:A->bool) SUBSET (s:A->bool) /\
                       (!(u:A->bool).
                            (u:A->bool) SUBSET (t:A->bool) /\
                            (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                            ==> (C:(A->bool)->num) (u:A->bool) =
                                (c:num))) [15]
          proof
            let c be num;
            !(t:num->bool).
                (!(n:num).
                     (n:num) IN (t:num->bool)
                     ==> (col:num->num) (n:num) = (c:num))
                ==> (INFINITE:(num->bool)->bool) (t:num->bool)
                ==> (t:num->bool) SUBSET (:num)
                ==> (?(t:A->bool) (c:num).
                         (INFINITE:(A->bool)->bool) (t:A->bool) /\
                         (t:A->bool) SUBSET (s:A->bool) /\
                         (!(u:A->bool).
                              (u:A->bool) SUBSET (t:A->bool) /\
                              (u:A->bool) HAS_SIZE
                              (SUC:num->num) (N:num)
                              ==> (C:(A->bool)->num) (u:A->bool) =
                                  (c:num))) [16]
            proof
              let t be num->bool;
              assume !(n:num).
                         (n:num) IN (t:num->bool)
                         ==> (col:num->num) (n:num) = (c:num) [17];
              assume (INFINITE:(num->bool)->bool) (t:num->bool) [18];
              assume (t:num->bool) SUBSET (:num) [19];
              !(n:num) (m:num).
                  (m:num) <= (n:num)
                  ==> (t:num->A->bool) (n:num) SUBSET
                      (t:num->A->bool) (m:num) [20]
              proof
                let n m be num;
                !(d:num).
                    (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                    (t:num->A->bool) (m:num) [21]
                proof
                  let d be num;
                  (t:num->A->bool) ((m:num) + 0) SUBSET
                  (t:num->A->bool) (m:num) [22]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL]),4,3,14,13,12,11,10,9,8,19,18,17;
                  !(d:num).
                      (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                      (t:num->A->bool) (m:num)
                      ==> (t:num->A->bool)
                          ((m:num) + (SUC:num->num) (d:num)) SUBSET
                          (t:num->A->bool) (m:num) [23]
                  proof
                    let d be num;
                    assume (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                           (t:num->A->bool) (m:num) [24];
                    (t:num->A->bool)
                    ((SUC:num->num) ((m:num) + (d:num))) SUBSET
                    (t:num->A->bool) ((m:num) + (d:num)) /\
                    (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                    (t:num->A->bool) (m:num) [25]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,24;
                    ?(t':A->bool).
                        (t:num->A->bool)
                        ((SUC:num->num) ((m:num) + (d:num))) SUBSET
                        (t':A->bool) /\
                        (t':A->bool) SUBSET (t:num->A->bool) (m:num) [26]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "t(m + d):A->bool")),4,3,14,13,12,11,10,9,8,19,18,17,24,25;
                    (t:num->A->bool)
                    ((SUC:num->num) ((m:num) + (d:num))) SUBSET
                    (t:num->A->bool) (m:num) [27]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,3,14,13,12,11,10,9,8,19,18,17,24,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; SUBSET_REFL]),4,3,14,13,12,11,10,9,8,19,18,17,24,27;
                  !(d:num).
                      (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                      (t:num->A->bool) (m:num) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,14,13,12,11,10,9,8,19,18,17,22,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "d:num"), (parse_term "d:num"))),4,3,14,13,12,11,10,9,8,19,18,17,28;
                (?(d:num). (n:num) = (m:num) + (d:num))
                ==> (t:num->A->bool) (n:num) SUBSET
                    (t:num->A->bool) (m:num) [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,21;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_EQ_EXISTS]),4,3,14,13,12,11,10,9,8,19,18,17,29;
              !(m:num) (n:num).
                  (m:num) <= (n:num)
                  ==> (t:num->A->bool) (n:num) SUBSET
                      (t:num->A->bool) (m:num) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,20;
              (!(m:num) (n:num).
                   (m:num) <= (n:num)
                   ==> (t:num->A->bool) (n:num) SUBSET
                       (t:num->A->bool) (m:num))
              ==> (INFINITE:(A->bool)->bool)
                  ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                  (t:num->bool)) /\
                  (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                  (t:num->bool) SUBSET
                  (s:A->bool) /\
                  (!(u:A->bool).
                       (u:A->bool) SUBSET
                       (IMAGE:(num->A)->(num->bool)->A->bool)
                       (x:num->A)
                       (t:num->bool) /\
                       (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                       ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [31]
              proof
                assume !(m:num) (n:num).
                           (m:num) <= (n:num)
                           ==> (t:num->A->bool) (n:num) SUBSET
                               (t:num->A->bool) (m:num) [32];
                !(n:num) (m:num).
                    (m:num) < (n:num)
                    ==> (x:num->A) (n:num) IN (t:num->A->bool) (m:num) [33]
                proof
                  let n m be num;
                  !(d:num).
                      (x:num->A) ((m:num) + (d:num) + 1) IN
                      (t:num->A->bool) (m:num) [34]
                  proof
                    let d be num;
                    (x:num->A) ((m:num) + (d:num) + 1) IN
                    (t:num->A->bool) ((m:num) + (d:num)) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM ADD1; ADD_CLAUSES]),4,3,14,13,12,11,10,9,8,19,18,17,32;
                    (!(x:A).
                         (x:A) IN (t:num->A->bool) ((m:num) + (d:num))
                         ==> (x:A) IN (t:num->A->bool) (m:num))
                    ==> (x:num->A) ((m:num) + (d:num) + 1) IN
                        (t:num->A->bool) (m:num) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,35;
                    ((m:num) <= (m:num) + (d:num)
                     ==> (t:num->A->bool) ((m:num) + (d:num)) SUBSET
                         (t:num->A->bool) (m:num))
                    ==> (x:num->A) ((m:num) + (d:num) + 1) IN
                        (t:num->A->bool) (m:num) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LESS_EQ_ADD; SUBSET]),4,3,14,13,12,11,10,9,8,19,18,17,32,36;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPECL [parse_term "m:num"; parse_term "m + d"]))),4,3,14,13,12,11,10,9,8,19,18,17,32,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "d:num") SUBST1_TAC) (MATCH_MP LESS_ADD_1))),4,3,14,13,12,11,10,9,8,19,18,17,32,34;
                !(m:num) (n:num).
                    (m:num) < (n:num)
                    ==> (x:num->A) (n:num) IN (t:num->A->bool) (m:num) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,33;
                (!(m:num) (n:num).
                     (m:num) < (n:num)
                     ==> (x:num->A) (n:num) IN (t:num->A->bool) (m:num))
                ==> (INFINITE:(A->bool)->bool)
                    ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool)) /\
                    (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool) SUBSET
                    (s:A->bool) /\
                    (!(u:A->bool).
                         (u:A->bool) SUBSET
                         (IMAGE:(num->A)->(num->bool)->A->bool)
                         (x:num->A)
                         (t:num->bool) /\
                         (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                         ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [39]
                proof
                  assume !(m:num) (n:num).
                             (m:num) < (n:num)
                             ==> (x:num->A) (n:num) IN
                                 (t:num->A->bool) (m:num) [40];
                  !(m:num) (n:num).
                      ((x:num->A) (m:num) = (x:num->A) (n:num)) =
                      (m:num) =
                      (n:num) [41]
                  proof
                    let m n be num;
                    (m:num) = (n:num)
                    ==> (x:num->A) (m:num) = (x:num->A) (n:num)
                    ==> (m:num) = (n:num) [42]
                    proof
                      assume (m:num) = (n:num) [43];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,43;
                    (m:num) < (n:num)
                    ==> (x:num->A) (m:num) = (x:num->A) (n:num)
                    ==> (m:num) = (n:num) [44]
                    proof
                      assume (m:num) < (n:num) [45];
                      (x:num->A) (m:num) = (x:num->A) (n:num)
                      ==> (m:num) = (n:num) [46]
                      proof
                        assume (x:num->A) (m:num) = (x:num->A) (n:num) [47];
                        (x:num->A) (m:num) IN (t:num->A->bool) (m:num)
                        ==> (m:num) = (n:num) [48]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45;
                        (x:num->A) (m:num) = (x:num->A) (n:num)
                        ==> (x:num->A) (n:num) IN
                            (t:num->A->bool) (m:num)
                        ==> (m:num) = (n:num) [49]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,48;
                        (x:num->A) (n:num) IN (t:num->A->bool) (m:num)
                        ==> (m:num) = (n:num) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_eq)) concl)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,47,49;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,47,50;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,45,46;
                    (n:num) < (m:num)
                    ==> (x:num->A) (m:num) = (x:num->A) (n:num)
                    ==> (m:num) = (n:num) [51]
                    proof
                      assume (n:num) < (m:num) [52];
                      (x:num->A) (m:num) = (x:num->A) (n:num)
                      ==> (m:num) = (n:num) [53]
                      proof
                        assume (x:num->A) (m:num) = (x:num->A) (n:num) [54];
                        (x:num->A) (m:num) IN (t:num->A->bool) (n:num)
                        ==> (m:num) = (n:num) [55]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,54;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,54,55;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,52,53;
                    (x:num->A) (m:num) = (x:num->A) (n:num)
                    ==> (m:num) = (n:num) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] LESS_LESS_CASES)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,42,44,51;
                    (x:num->A) (n:num) = (x:num->A) (n:num) [57]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REFL_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40;
                    (m:num) = (n:num)
                    ==> (x:num->A) (m:num) = (x:num->A) (n:num) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,56,58;
                  (!(m:num) (n:num).
                       ((x:num->A) (m:num) = (x:num->A) (n:num)) =
                       (m:num) =
                       (n:num))
                  ==> (INFINITE:(A->bool)->bool)
                      ((IMAGE:(num->A)->(num->bool)->A->bool)
                       (x:num->A)
                      (t:num->bool)) /\
                      (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                      (t:num->bool) SUBSET
                      (s:A->bool) /\
                      (!(u:A->bool).
                           (u:A->bool) SUBSET
                           (IMAGE:(num->A)->(num->bool)->A->bool)
                           (x:num->A)
                           (t:num->bool) /\
                           (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                           ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [59]
                  proof
                    assume !(m:num) (n:num).
                               ((x:num->A) (m:num) =
                                (x:num->A) (n:num)) =
                               (m:num) =
                               (n:num) [60];
                    !(x':num) (y:num).
                        (x:num->A) (x':num) = (x:num->A) (y:num)
                        ==> (x':num) = (y:num) [61]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,17,32,40,60;
                    (INFINITE:(num->bool)->bool) (t:num->bool)
                    ==> (INFINITE:(A->bool)->bool)
                        ((IMAGE:(num->A)->(num->bool)->A->bool)
                         (x:num->A)
                        (t:num->bool)) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INFINITE_IMAGE_INJ),4,3,14,13,12,11,10,9,8,19,17,32,40,60,61;
                    (INFINITE:(A->bool)->bool)
                    ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool)) [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "INFINITE(t:num->bool)")),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,62;
                    !(x':A).
                        (?(x'':num).
                             (x':A) = (x:num->A) (x'':num) /\
                             (x'':num) IN (t:num->bool))
                        ==> (x':A) IN (s:A->bool) [64]
                    proof
                      let x' be A;
                      !(x'':num). (x:num->A) (x'':num) IN (s:A->bool) [65]
                      proof
                        let x'' be num;
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN ((o) SUBST1_TAC CONJUNCT1))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,65;
                    !(x':A).
                        (?(x'':num).
                             (x':A) = (x:num->A) (x'':num) /\
                             (x'':num) IN (t:num->bool))
                        ==> (x':A) IN (s:A->bool) [66]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,64;
                    (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool) SUBSET
                    (s:A->bool) [67]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,66;
                    !(u:A->bool).
                        (u:A->bool) SUBSET
                        (IMAGE:(num->A)->(num->bool)->A->bool)
                        (x:num->A)
                        (t:num->bool) /\
                        (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                        ==> (C:(A->bool)->num) (u:A->bool) = (c:num) [68]
                    proof
                      let u be A->bool;
                      (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                      ==> (u:A->bool) SUBSET
                          (IMAGE:(num->A)->(num->bool)->A->bool)
                          (x:num->A)
                          (t:num->bool)
                      ==> (u:A->bool) SUBSET
                          (IMAGE:(num->A)->(num->bool)->A->bool)
                          (x:num->A)
                          (t:num->bool) /\
                          (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                      ==> (C:(A->bool)->num) (u:A->bool) = (c:num) [69]
                      proof
                        assume (u:A->bool) HAS_SIZE
                               (SUC:num->num) (N:num) [70];
                        assume (u:A->bool) SUBSET
                               (IMAGE:(num->A)->(num->bool)->A->bool)
                               (x:num->A)
                               (t:num->bool) [71];
                        !(v:A->bool) (n:num).
                            (u:A->bool) =
                            (x:num->A) (n:num) INSERT (v:A->bool) /\
                            (!(y:A).
                                 (y:A) IN (v:A->bool)
                                 ==> (?(m:num).
                                          (y:A) = (x:num->A) (m:num) /\
                                          (n:num) < (m:num)))
                            ==> (C:(A->bool)->num) (u:A->bool) =
                                (c:num) [72]
                        proof
                          let v be A->bool;
                          let n be num;
                          (!(y:A).
                               (y:A) IN (v:A->bool)
                               ==> (?(m:num).
                                        (y:A) = (x:num->A) (m:num) /\
                                        (n:num) < (m:num)))
                          ==> (u:A->bool) =
                              (x:num->A) (n:num) INSERT (v:A->bool)
                          ==> (C:(A->bool)->num) (u:A->bool) = (c:num) [73]
                          proof
                            assume !(y:A).
                                       (y:A) IN (v:A->bool)
                                       ==> (?(m:num).
                                                (y:A) =
                                                (x:num->A) (m:num) /\
                                                (n:num) < (m:num)) [74];
                            assume (u:A->bool) =
                                   (x:num->A) (n:num) INSERT
                                   (v:A->bool) [75];
                            !(x':num).
                                (x':num) IN (t:num->bool)
                                ==> (n:num) = (x':num)
                                ==> (n:num) IN (t:num->bool) [76]
                            proof
                              let x' be num;
                              assume (x':num) IN (t:num->bool) [77];
                              assume (n:num) = (x':num) [78];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,78,77;
                            (?(x:num).
                                 (n:num) = (x:num) /\
                                 (x:num) IN (t:num->bool))
                            ==> (n:num) IN (t:num->bool) [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,76;
                            ((x:num->A) (n:num) IN (u:A->bool)
                             ==> (?(x':num).
                                      (x:num->A) (n:num) =
                                      (x:num->A) (x':num) /\
                                      (x':num) IN (t:num->bool)))
                            ==> (n:num) IN (t:num->bool) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,79;
                            (!(x':A).
                                 (x':A) IN (u:A->bool)
                                 ==> (?(x'':num).
                                          (x':A) = (x:num->A) (x'':num) /\
                                          (x'':num) IN (t:num->bool)))
                            ==> (n:num) IN (t:num->bool) [81]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(x:num->A) n")))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,80;
                            (u:A->bool) SUBSET
                            (IMAGE:(num->A)->(num->bool)->A->bool)
                            (x:num->A)
                            (t:num->bool)
                            ==> (n:num) IN (t:num->bool) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_IMAGE]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,70,75,74,81;
                            (n:num) IN (t:num->bool) [83]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "u SUBSET (IMAGE (x:num->A) t)")),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,82;
                            (col:num->num) (n:num) = (c:num) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,83;
                            (c:num) = (col:num->num) (n:num) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,84;
                            !(x':A).
                                (x':A) IN (v:A->bool)
                                ==> (x':A) IN (t:num->A->bool) (n:num) [86]
                            proof
                              let x' be A;
                              !(m:num).
                                  (n:num) < (m:num)
                                  ==> (x':A) = (x:num->A) (m:num)
                                  ==> (x':A) IN
                                      (t:num->A->bool) (n:num) [87]
                              proof
                                let m be num;
                                assume (n:num) < (m:num) [88];
                                assume (x':A) = (x:num->A) (m:num) [89];
                                (x:num->A) (m:num) IN
                                (t:num->A->bool) (n:num) [90]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,89,88,88;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,89,88,90;
                              (?(m:num).
                                   (x':A) = (x:num->A) (m:num) /\
                                   (n:num) < (m:num))
                              ==> (x':A) IN (t:num->A->bool) (n:num) [91]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,87;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,91;
                            !(x:A).
                                (x:A) IN (v:A->bool)
                                ==> (x:A) IN (t:num->A->bool) (n:num) [92]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,86;
                            (v:A->bool) SUBSET (t:num->A->bool) (n:num) [93]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,92;
                            !(x':A).
                                (x':A) IN (v:A->bool)
                                ==> ~((x':A) = (x:num->A) (n:num)) [94]
                            proof
                              let x' be A;
                              !(m:num).
                                  (n:num) = (m:num)
                                  ==> (n:num) < (m:num)
                                  ==> (F:bool) [95]
                              proof
                                let m be num;
                                assume (n:num) = (m:num) [96];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LESS_REFL]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,96;
                              ~(?(m:num).
                                    (n:num) = (m:num) /\
                                    (n:num) < (m:num)) [97]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,95;
                              (?(m:num).
                                   (x:num->A) (n:num) =
                                   (x:num->A) (m:num) /\
                                   (n:num) < (m:num))
                              ==> (F:bool) [98]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,97;
                              ~((x:num->A) (n:num) IN (v:A->bool)) [99]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (ANTE_RES_THEN MP_TAC)),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,98;
                              (x':A) = (x:num->A) (n:num)
                              ==> ~((x':A) IN (v:A->bool)) [100]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,99;
                              ~ ~((x':A) = (x:num->A) (n:num))
                              ==> ~((x':A) IN (v:A->bool)) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,100;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC CONTRAPOS_CONV),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,101;
                            !(x':A).
                                (x':A) IN (v:A->bool)
                                ==> ~((x':A) = (x:num->A) (n:num)) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,94;
                            (v:A->bool) =
                            (v:A->bool) DELETE (x:num->A) (n:num) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION; IN_DELETE; TAUT (parse_term "(a <=> a /\\ b) <=> a ==> b")]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,102;
                            (v:A->bool) =
                            ((x:num->A) (n:num) INSERT (v:A->bool)) DELETE
                            (x:num->A) (n:num) [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DELETE_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,103;
                            (v:A->bool) =
                            (u:A->bool) DELETE (x:num->A) (n:num) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,104;
                            (x:num->A) (n:num) IN (u:A->bool) [106]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IN_INSERT]),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74;
                            (x:num->A) (n:num) IN (u:A->bool) /\
                            (u:A->bool) HAS_SIZE (SUC:num->num) (N:num) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,106,70;
                            (u:A->bool) DELETE (x:num->A) (n:num) HAS_SIZE
                            (N:num) [108]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SIZE_DELETE),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,107;
                            (v:A->bool) HAS_SIZE (N:num) [109]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "v = u DELETE ((x:num->A) n)") SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,105,108;
                            (v:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                            (v:A->bool) HAS_SIZE (N:num) [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,93,109;
                            (C:(A->bool)->num)
                            ((x:num->A) (n:num) INSERT (v:A->bool)) =
                            (col:num->num) (n:num) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,110;
                            (C:(A->bool)->num)
                            ((x:num->A) (n:num) INSERT (v:A->bool)) =
                            (c:num) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "c = (col:num->num) n") SUBST1_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,85,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,75,74,112;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN STRIP_ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,73;
                        (?(n:num) (v:A->bool).
                             (u:A->bool) =
                             (x:num->A) (n:num) INSERT (v:A->bool) /\
                             (!(y:A).
                                  (y:A) IN (v:A->bool)
                                  ==> (?(m:num).
                                           (y:A) = (x:num->A) (m:num) /\
                                           (n:num) < (m:num))))
                        ==> (C:(A->bool)->num) (u:A->bool) = (c:num) [113]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "n:num")
     (X_CHOOSE_THEN (parse_term "v:A->bool") MP_TAC))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,72;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP IMAGE_WOP_LEMMA))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,71,70,113;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (STRIP_ASSUME_TAC th) (MP_TAC th))),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,69;
                    (INFINITE:(A->bool)->bool)
                    ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool)) /\
                    (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                    (t:num->bool) SUBSET
                    (s:A->bool) /\
                    (!(u:A->bool).
                         (u:A->bool) SUBSET
                         (IMAGE:(num->A)->(num->bool)->A->bool)
                         (x:num->A)
                         (t:num->bool) /\
                         (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                         ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [114]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,63,67,68;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,60,114;
                  (INFINITE:(A->bool)->bool)
                  ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                  (t:num->bool)) /\
                  (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                  (t:num->bool) SUBSET
                  (s:A->bool) /\
                  (!(u:A->bool).
                       (u:A->bool) SUBSET
                       (IMAGE:(num->A)->(num->bool)->A->bool)
                       (x:num->A)
                       (t:num->bool) /\
                       (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                       ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [115]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. ((x:num->A) m = x n) <=> (m = n)") ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,41,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,40,115;
                (INFINITE:(A->bool)->bool)
                ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                (t:num->bool)) /\
                (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                (t:num->bool) SUBSET
                (s:A->bool) /\
                (!(u:A->bool).
                     (u:A->bool) SUBSET
                     (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                     (t:num->bool) /\
                     (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                     ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> (x n:A) IN (t m)") ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,38,39;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,3,14,13,12,11,10,9,8,19,18,17,32,116;
              (INFINITE:(A->bool)->bool)
              ((IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
              (t:num->bool)) /\
              (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
              (t:num->bool) SUBSET
              (s:A->bool) /\
              (!(u:A->bool).
                   (u:A->bool) SUBSET
                   (IMAGE:(num->A)->(num->bool)->A->bool) (x:num->A)
                   (t:num->bool) /\
                   (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                   ==> (C:(A->bool)->num) (u:A->bool) = (c:num)) [117] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> (t n:A->bool) SUBSET (t m)")
  ASSUME_TAC),4,3,14,13,12,11,10,9,8,19,18,17,30,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "IMAGE (x:num->A) t"; parse_term "c:num"]),4,3,14,13,12,11,10,9,8,19,18,17,117;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->bool") STRIP_ASSUME_TAC)),4,3,14,13,12,11,10,9,8,16;
          (?(c:num) (t:num->bool).
               (t:num->bool) SUBSET (:num) /\
               (INFINITE:(num->bool)->bool) (t:num->bool) /\
               (!(n:num).
                    (n:num) IN (t:num->bool)
                    ==> (col:num->num) (n:num) = (c:num)))
          ==> (?(t:A->bool) (c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (s:A->bool) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                        ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [118]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "c:num") MP_TAC)),4,3,14,13,12,11,10,9,8,15;
          ((INFINITE:(num->bool)->bool) (:num) /\
           (!(n:num).
                (n:num) IN (:num) ==> (col:num->num) (n:num) <= (M:num))
           ==> (?(c:num) (t:num->bool).
                    (t:num->bool) SUBSET (:num) /\
                    (INFINITE:(num->bool)->bool) (t:num->bool) /\
                    (!(n:num).
                         (n:num) IN (t:num->bool)
                         ==> (col:num->num) (n:num) = (c:num))))
          ==> (?(t:A->bool) (c:num).
                   (INFINITE:(A->bool)->bool) (t:A->bool) /\
                   (t:A->bool) SUBSET (s:A->bool) /\
                   (!(u:A->bool).
                        (u:A->bool) SUBSET (t:A->bool) /\
                        (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                        ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [119]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [num_INFINITE]),4,3,14,13,12,11,10,9,8,118;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "M:num";
     parse_term "col:num->num";
     parse_term "UNIV:num->bool"] COLOURING_LEMMA)),4,3,14,13,12,11,10,9,8,119;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "col:num->num") STRIP_ASSUME_TAC)),4,3,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num->A") MP_TAC)),4,3,6;
    (?(t:num->A->bool) (x:num->A) 
         (col:num->num).
         (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
         (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
         (!(n:num).
              (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
              (t:num->A->bool) (n:num)) /\
         (!(n:num). ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
         (!(n:num).
              (x:num->A) ((SUC:num->num) (n:num)) IN
              (t:num->A->bool) (n:num)) /\
         (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
         (!(n:num) (u:A->bool).
              (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
              (u:A->bool) HAS_SIZE (N:num)
              ==> (C:(A->bool)->num)
                  ((x:num->A) (n:num) INSERT (u:A->bool)) =
                  (col:num->num) (n:num)))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                  ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [120]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->(A->bool)") MP_TAC)),4,3,5;
    ((INFINITE:(A->bool)->bool) (s:A->bool) /\
     (!(t:A->bool).
          (t:A->bool) SUBSET (s:A->bool) /\
          (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
          ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
     ==> (?(t:num->A->bool) (x:num->A) 
              (col:num->num).
              (!(n:num). (col:num->num) (n:num) <= (M:num)) /\
              (!(n:num). (t:num->A->bool) (n:num) SUBSET (s:A->bool)) /\
              (!(n:num).
                   (t:num->A->bool) ((SUC:num->num) (n:num)) SUBSET
                   (t:num->A->bool) (n:num)) /\
              (!(n:num).
                   ~((x:num->A) (n:num) IN (t:num->A->bool) (n:num))) /\
              (!(n:num).
                   (x:num->A) ((SUC:num->num) (n:num)) IN
                   (t:num->A->bool) (n:num)) /\
              (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) /\
              (!(n:num) (u:A->bool).
                   (u:A->bool) SUBSET (t:num->A->bool) (n:num) /\
                   (u:A->bool) HAS_SIZE (N:num)
                   ==> (C:(A->bool)->num)
                       ((x:num->A) (n:num) INSERT (u:A->bool)) =
                       (col:num->num) (n:num))))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                  ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [121]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,120;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "C:(A->bool)->num"; parse_term "s:A->bool"]))),4,3,121;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) (then_ (REPEAT STRIP_TAC)) MP_TAC)),2;
|miz}));;

let RAMSEY = Miz3_inline.prove(
  `!M N C s.
        INFINITE(s:A->bool) /\
        (!t. t SUBSET s /\ t HAS_SIZE N ==> C(t) <= M)
        ==> ?t c. INFINITE(t) /\ t SUBSET s /\
                  (!u. u SUBSET t /\ u HAS_SIZE N ==> (C(u) = c))`,
  ("@binding:100/ramsey.ml:1266:4:RAMSEY:0", {miz|!(M:num) (N:num) (C:(A->bool)->num) (s:A->bool).
    (INFINITE:(A->bool)->bool) (s:A->bool) /\
    (!(t:A->bool).
         (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE (N:num)
         ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
    ==> (?(t:A->bool) (c:num).
             (INFINITE:(A->bool)->bool) (t:A->bool) /\
             (t:A->bool) SUBSET (s:A->bool) /\
             (!(u:A->bool).
                  (u:A->bool) SUBSET (t:A->bool) /\
                  (u:A->bool) HAS_SIZE (N:num)
                  ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [1]
proof
  let M be num;
  !(s:A->bool) (C:(A->bool)->num).
      (!(t:A->bool).
           (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
      ==> (INFINITE:(A->bool)->bool) (s:A->bool)
      ==> (?(t:A->bool) (c:num).
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (!(u:A->bool).
                    (u:A->bool) SUBSET (t:A->bool) /\
                    (u:A->bool) HAS_SIZE 0
                    ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [2]
  proof
    let s be A->bool;
    let C be (A->bool)->num;
    assume !(t:A->bool).
               (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0
               ==> (C:(A->bool)->num) (t:A->bool) <= (M:num) [3];
    assume (INFINITE:(A->bool)->bool) (s:A->bool) [4];
    (s:A->bool) SUBSET (s:A->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),4,3;
    !(u:A->bool).
        (u:A->bool) = {}
        ==> (u:A->bool) SUBSET (s:A->bool)
        ==> (C:(A->bool)->num) (u:A->bool) = (C:(A->bool)->num) {} [6]
    proof
      let u be A->bool;
      assume (u:A->bool) = {} [7];
      assume (u:A->bool) SUBSET (s:A->bool) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [SUBSET_REFL]),4,3,8,7;
    (s:A->bool) SUBSET (s:A->bool) /\
    (!(u:A->bool).
         (u:A->bool) SUBSET (s:A->bool) /\ (u:A->bool) = {}
         ==> (C:(A->bool)->num) (u:A->bool) = (C:(A->bool)->num) {}) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,3,5,6;
    (INFINITE:(A->bool)->bool) (s:A->bool) /\
    (s:A->bool) SUBSET (s:A->bool) /\
    (!(u:A->bool).
         (u:A->bool) SUBSET (s:A->bool) /\ (u:A->bool) HAS_SIZE 0
         ==> (C:(A->bool)->num) (u:A->bool) = (C:(A->bool)->num) {}) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [HAS_SIZE_0]),4,3,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "s:A->bool"; parse_term "(C:(A->bool)->num) {}"]),4,3,10;
  !(C:(A->bool)->num) (s:A->bool).
      (INFINITE:(A->bool)->bool) (s:A->bool) /\
      (!(t:A->bool).
           (t:A->bool) SUBSET (s:A->bool) /\ (t:A->bool) HAS_SIZE 0
           ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
      ==> (?(t:A->bool) (c:num).
               (INFINITE:(A->bool)->bool) (t:A->bool) /\
               (t:A->bool) SUBSET (s:A->bool) /\
               (!(u:A->bool).
                    (u:A->bool) SUBSET (t:A->bool) /\
                    (u:A->bool) HAS_SIZE 0
                    ==> (C:(A->bool)->num) (u:A->bool) = (c:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(N:num).
      (!(C:(A->bool)->num) (s:A->bool).
           (INFINITE:(A->bool)->bool) (s:A->bool) /\
           (!(t:A->bool).
                (t:A->bool) SUBSET (s:A->bool) /\
                (t:A->bool) HAS_SIZE (N:num)
                ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
           ==> (?(t:A->bool) (c:num).
                    (INFINITE:(A->bool)->bool) (t:A->bool) /\
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (!(u:A->bool).
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (u:A->bool) HAS_SIZE (N:num)
                         ==> (C:(A->bool)->num) (u:A->bool) = (c:num))))
      ==> (!(C:(A->bool)->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (SUC:num->num) (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:A->bool) (c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE
                             (SUC:num->num) (N:num)
                             ==> (C:(A->bool)->num) (u:A->bool) =
                                 (c:num)))) [12]
  proof
    let N be num;
    assume !(C:(A->bool)->num) (s:A->bool).
               (INFINITE:(A->bool)->bool) (s:A->bool) /\
               (!(t:A->bool).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (N:num)
                    ==> (C:(A->bool)->num) (t:A->bool) <= (M:num))
               ==> (?(t:A->bool) (c:num).
                        (INFINITE:(A->bool)->bool) (t:A->bool) /\
                        (t:A->bool) SUBSET (s:A->bool) /\
                        (!(u:A->bool).
                             (u:A->bool) SUBSET (t:A->bool) /\
                             (u:A->bool) HAS_SIZE (N:num)
                             ==> (C:(A->bool)->num) (u:A->bool) =
                                 (c:num))) [13];
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY MATCH_MP_TAC [RAMSEY_LEMMA3; RAMSEY_LEMMA2; RAMSEY_LEMMA1]),13,13;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),11,12;
|miz}));;

(* ========================================================================= *)
(* Generic-length analog of bit-blasting using automata.                     *)
(* ========================================================================= *)

needs "Library/rstc.ml";;
needs "Library/words.ml";;

(* ------------------------------------------------------------------------- *)
(* Use reachable states (or any overapproximation) to verify reachability.   *)
(* ------------------------------------------------------------------------- *)

let OVERAPPROXIMATE_REACHABLE = Miz3_inline.prove
 (`!init step final invariant.
        (!s. init s ==> invariant s) /\
        (!s s'. invariant s /\ step s s' ==> invariant s') /\
        (!s. invariant s ==> final s)
        ==> (!s s':S. init s /\ RTC step s s' ==> final s')`,
  ("@binding:Library/word_automata.ml:12:4:OVERAPPROXIMATE_REACHABLE:0", {miz|!(init:S->bool) (step:S->S->bool) (final:S->bool) (invariant:S->bool).
    (!(s:S). (init:S->bool) (s:S) ==> (invariant:S->bool) (s:S)) /\
    (!(s:S) (s':S).
         (invariant:S->bool) (s:S) /\ (step:S->S->bool) (s:S) (s':S)
         ==> (invariant:S->bool) (s':S)) /\
    (!(s:S). (invariant:S->bool) (s:S) ==> (final:S->bool) (s:S))
    ==> (!(s:S) (s':S).
             (init:S->bool) (s:S) /\
             (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
             (s':S)
             ==> (final:S->bool) (s':S)) [1]
proof
  !(invariant:S->bool) (init:S->bool) (final:S->bool) 
      (step:S->S->bool).
      (!(s:S). (init:S->bool) (s:S) ==> (invariant:S->bool) (s:S)) /\
      (!(s:S) (s':S).
           (invariant:S->bool) (s:S) /\ (step:S->S->bool) (s:S) (s':S)
           ==> (invariant:S->bool) (s':S)) /\
      (!(s:S). (invariant:S->bool) (s:S) ==> (final:S->bool) (s:S))
      ==> (!(s:S) (s':S).
               (init:S->bool) (s:S) /\
               (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
               (s':S)
               ==> (final:S->bool) (s':S)) [2]
  proof
    let invariant init final be S->bool;
    let step be S->S->bool;
    (!(s:S). (invariant:S->bool) (s:S) ==> (final:S->bool) (s:S))
    ==> (!(s:S) (s':S).
             (invariant:S->bool) (s:S) /\
             (step:S->S->bool) (s:S) (s':S)
             ==> (invariant:S->bool) (s':S))
    ==> (!(s:S). (init:S->bool) (s:S) ==> (invariant:S->bool) (s:S))
    ==> (!(s:S) (s':S).
             (init:S->bool) (s:S) /\
             (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
             (s':S)
             ==> (final:S->bool) (s':S)) [3]
    proof
      assume !(s:S).
                 (invariant:S->bool) (s:S) ==> (final:S->bool) (s:S) [4];
      assume !(s:S) (s':S).
                 (invariant:S->bool) (s:S) /\
                 (step:S->S->bool) (s:S) (s':S)
                 ==> (invariant:S->bool) (s':S) [5];
      assume !(s:S). (init:S->bool) (s:S) ==> (invariant:S->bool) (s:S) [6];
      (!(s:S). (init:S->bool) (s:S) ==> (invariant:S->bool) (s:S)) /\
      (!(s:S) (s':S) (z:S).
           ((init:S->bool) (s:S) ==> (invariant:S->bool) (s':S)) /\
           (step:S->S->bool) (s':S) (z:S)
           ==> (init:S->bool) (s:S)
           ==> (invariant:S->bool) (z:S)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,4;
      !(s:S) (s':S).
          (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S) (s':S)
          ==> (init:S->bool) (s:S)
          ==> (invariant:S->bool) (s':S) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC RTC_INDUCT_L),6,5,4,7;
      !(s:S) (s':S).
          (init:S->bool) (s:S) /\
          (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S) (s':S)
          ==> (invariant:S->bool) (s':S) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM]),6,5,4,8;
      (!(s:S) (s':S).
           (init:S->bool) (s:S) /\
           (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
           (s':S)
           ==> (invariant:S->bool) (s':S))
      ==> (!(s:S) (s':S).
               (init:S->bool) (s:S) /\
               (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
               (s':S)
               ==> (final:S->bool) (s':S)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,4;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!s s':S. init s /\\ RTC step s s' ==> invariant s'") MP_TAC),6,5,4,9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Classic "model checking" forward reachability fixpoint loop with BDDs.    *)
(*                                                                           *)
(* The states P_k reachable in <= k steps from the initial state P are       *)
(*                                                                           *)
(*       P_0 s <=> P s                                                       *)
(*   P_{k+1} s <=> P_k s \/ ?s'. P_k s' /\ R s' s                            *)
(*                                                                           *)
(* To avoid additional renaming, which is fiddlier with inference-based      *)
(* BDDs, we derive pairs (P_k s,P_k s') in the main recursion step.          *)
(* ------------------------------------------------------------------------- *)

let REACHABLE_STATE_TAC ((asl,w) as gl) =
  let istm,ftm = dest_imp(snd(strip_forall w)) in
  let itm,stm = dest_conj istm in
  let pinit = rator itm
  and ptrans = lhand(rator stm)
  and pfinal' = rator ftm in
  let k = length(striplist dest_pair(fst(dest_gabs(rator itm)))) in
  let _ = remark("State space size 2^" ^ string_of_int k ^
                 " = " ^ string_of_num(pow2 k)) in
  let [tup;tup'],trans = strip_gabs ptrans in
  let tup'',init = dest_gabs pinit in
  let _ = if tup <> tup'' then failwith "inconsistent variables" else () in
  let tup''',final' = dest_gabs pfinal' in
  let _ = if tup' <> tup''' then failwith "inconsistent variables" else () in
  let vars = striplist dest_pair tup and vars' = striplist dest_pair tup' in
  let vt = mk_vtable (length vars + length vars')
  and ut = mk_utable() and ct = mk_ctable() in
  let bddstate = (vt,ut,ct) in
  let bddvars = itlist (fun (a,b) c -> a::b::c) (zip vars vars') [] in
  let _ = do_list (ignore o BDD_VAR bddstate) bddvars in
  let bdd_trans = BDD_OF_TERM undefined bddstate trans
  and bdd_init = BDD_OF_TERM undefined bddstate init in
  let twizzle = vsubst (zip vars vars' @ zip vars' vars) in
  let trans' = twizzle trans
  and init' = twizzle init
  and final = twizzle final' in
  let bdd_trans' = BDD_OF_TERM undefined bddstate trans'
  and bdd_init' = BDD_OF_TERM undefined bddstate init' in
  let step (pk,pk') =
    (BDD_OR bddstate
            (pk,itlist (BDD_EXISTS bddstate) vars'
                       (BDD_AND bddstate (pk',bdd_trans'))),
     BDD_OR bddstate
            (pk',itlist (BDD_EXISTS bddstate) vars
                       (BDD_AND bddstate (pk,bdd_trans)))) in
  let reachedfix before after =
    let ok = fst(fst before) = fst(fst after)
    and ok' = fst(snd before) = fst(snd after) in
    if ok <> ok' then failwith "reachedfix: sanify check"
    else ok in
  let fixpoint =
    let rec aux n p =
      let p' = step p in
      if reachedfix p p' then
        (report
          ("Fixpoint reached after "^string_of_int n^" iteration"^
           (if n = 1 then "" else "s"));
         (p,p'))
      else
        (remark ("No fixpoint after iteration "^string_of_int n);
         aux (n + 1) p') in
    aux 1 in
  let p0 = (bdd_init,bdd_init') in
  let (pk,pk'),(pl,pl') = fixpoint p0 in
  let bdd_final = BDD_OF_TERM undefined bddstate final in
  let th_init = EQT_ELIM(snd(BDD_IMP bddstate (bdd_init,pk)))
  and th_fix = TRANS (snd pl) (SYM(snd pk))
  and th_final = EQT_ELIM(snd(BDD_IMP bddstate (pk,bdd_final))) in
  let th_init' = GENL vars th_init
  and th_fix' =
    GENL (vars @ vars')
         (SPECL (vars' @ vars)
     (GENL vars
      (funpow (length vars) (PURE_ONCE_REWRITE_RULE[LEFT_IMP_EXISTS_THM])
           (MATCH_MP(TAUT `(p \/ q <=> r) ==> q ==> r`) th_fix))))
  and th_final = GENL vars th_final in
  let vtm = mk_gabs(tup,lhand(concl(snd pk))) in
  let pva = mk_var("P",rev_itlist mk_fun_ty (map type_of vars) aty) in
  let rth = GEN_BETA_CONV(mk_comb(mk_gabs(tup,list_mk_comb(pva,vars)),tup)) in
  (MATCH_MP_TAC OVERAPPROXIMATE_REACHABLE THEN
   PURE_REWRITE_TAC[FORALL_PAIR_THM] THEN EXISTS_TAC vtm THEN
   PURE_REWRITE_TAC[rth] THEN
   CONJ_TAC THENL [ACCEPT_TAC th_init'; ALL_TAC] THEN
   CONJ_TAC THENL [ACCEPT_TAC th_fix'; ACCEPT_TAC th_final]) gl;;

(* ------------------------------------------------------------------------- *)
(* Expand multi-bit shifts into repeated 1-bit shifts.                       *)
(* ------------------------------------------------------------------------- *)

let EXPAND_SHIFT_CONV =
  let pth = Miz3_inline.prove
   (`(!x n. word_shl x (SUC n):N word = word_shl (word_shl x 1) n) /\
     (!x n. word_ushr x (SUC n):N word = word_ushr (word_ushr x 1) n) /\
     (!x n. word_ishr x (SUC n):N word = word_ishr (word_ishr x 1) n)`,
    ("@binding:Library/word_automata.ml:115:12:__miz3_local_5498:0", {miz|(!(x:(N)word) (n:num).
     (word_shl:(N)word->num->(N)word) (x:(N)word)
     ((SUC:num->num) (n:num)) =
     (word_shl:(N)word->num->(N)word)
     ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
     (n:num)) /\
(!(x:(N)word) (n:num).
     (word_ushr:(N)word->num->(N)word) (x:(N)word)
     ((SUC:num->num) (n:num)) =
     (word_ushr:(N)word->num->(N)word)
     ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1)
     (n:num)) /\
(!(x:(N)word) (n:num).
     (word_ishr:(N)word->num->(N)word) (x:(N)word)
     ((SUC:num->num) (n:num)) =
     (word_ishr:(N)word->num->(N)word)
     ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1)
     (n:num)) [1]
proof
  (!(x:(N)word) (n:num).
       (word_shl:(N)word->num->(N)word) (x:(N)word)
       ((SUC:num->num) (n:num)) =
       (word_shl:(N)word->num->(N)word) (x:(N)word) (1 + (n:num))) /\
  (!(x:(N)word) (n:num).
       (word_ushr:(N)word->num->(N)word) (x:(N)word)
       ((SUC:num->num) (n:num)) =
       (word_ushr:(N)word->num->(N)word) (x:(N)word) (1 + (n:num))) /\
  (!(x:(N)word) (n:num).
       (word_ishr:(N)word->num->(N)word) (x:(N)word)
       ((SUC:num->num) (n:num)) =
       (word_ishr:(N)word->num->(N)word) (x:(N)word) (1 + (n:num))) [2]
    by REWRITE_TAC [ADD1; ADD_SYM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_SHL_COMPOSE; WORD_USHR_COMPOSE; WORD_ISHR_COMPOSE]),2;
|miz})) in
  let baseconv = GEN_REWRITE_CONV I
    [WORD_SHL_ZERO; WORD_USHR_ZERO; WORD_ISHR_ZERO]
  and stepconv = GEN_REWRITE_CONV I [pth] in
  let rec conv tm =
    match tm with
      Comb(Comb(_,_),ntm) ->
        let n = dest_small_numeral ntm in
        if n = 0 then baseconv tm
        else if n = 1 then REFL tm
        else (RAND_CONV num_CONV THENC stepconv THENC conv) tm
    | _ -> failwith "EXPAND_SHIFT_CONV: inapplicable" in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_shl",_),x),ntm)
    | Comb(Comb(Const("word_ushr",_),x),ntm)
    | Comb(Comb(Const("word_ishr",_),x),ntm) ->
        if is_numeral ntm && not(dest_small_numeral ntm = 1) then conv tm
        else failwith "EXPAND_SHIFT_CONV: inapplicable"
    | _ -> failwith "EXPAND_SHIFT_CONV: inapplicable";;

(* ------------------------------------------------------------------------- *)
(* A useful operation for both shifts and specific numerals.                 *)
(* ------------------------------------------------------------------------- *)

let word_shladd = define
 `word_shladd (x:N word) b = word_or (word_shl x 1) (word(bitval b))`;;

let WORD_SHLADD = Miz3_inline.prove
 (`!(x:N word) b.
        word_shladd (x:N word) b = word_add (word_shl x 1) (word(bitval b))`,
  ("@binding:Library/word_automata.ml:148:4:WORD_SHLADD:0", {miz|!(x:(N)word) (b:bool).
    (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
    (word_add:(N)word->(N)word->(N)word)
    ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
    ((word:num->(N)word) ((bitval:bool->num) (b:bool))) [1]
proof
  let x be (N)word;
  let b be bool;
  (b:bool)
  ==> (word_and:(N)word->(N)word->(N)word)
      ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 1) =
      (word:num->(N)word) 0 [2]
  proof
    assume (b:bool) [3];
    (if 1 <= 0 /\
        0 < (dimindex:(N->bool)->num) (:N) /\
        (bit:num->(N)word->bool) (0 - 1) (x:(N)word)
     then (word:num->(N)word) 1
     else (word:num->(N)word) 0) =
    (word:num->(N)word) 0 [4]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC NUM_REDUCE_CONV),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [WORD_AND_0; WORD_AND_1; BIT_WORD_SHL]),3,4;
  ~(b:bool)
  ==> (word_and:(N)word->(N)word->(N)word)
      ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 0) =
      (word:num->(N)word) 0 [5]
  proof
    assume ~(b:bool) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [WORD_AND_0; WORD_AND_1; BIT_WORD_SHL]),6;
  (word_and:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) (if (b:bool) then 1 else 0)) =
  (word:num->(N)word) 0 [7]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
  (word_and:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) ((bitval:bool->num) (b:bool))) =
  (word:num->(N)word) 0 [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [bitval]),7;
  (word_add:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) ((bitval:bool->num) (b:bool))) =
  (word_or:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) ((bitval:bool->num) (b:bool))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WORD_ADD_OR),8;
  (word_or:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) ((bitval:bool->num) (b:bool))) =
  (word_add:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
  ((word:num->(N)word) ((bitval:bool->num) (b:bool))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd]),10;
|miz}));;

let BIT_WORD_SHLADD = Miz3_inline.prove
 (`(!(x:N word) b. bit 0 (word_shladd x b) <=> b) /\
   (!(x:N word) b i. bit (i + 1) (word_shladd x b) <=>
                     i + 1 < dimindex(:N) /\ bit i x)`,
  ("@binding:Library/word_automata.ml:157:4:BIT_WORD_SHLADD:0", {miz|(!(x:(N)word) (b:bool).
     (bit:num->(N)word->bool) 0
     ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool)) =
     (b:bool)) /\
(!(x:(N)word) (b:bool) (i:num).
     (bit:num->(N)word->bool) ((i:num) + 1)
     ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool)) =
     ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
      (bit:num->(N)word->bool) (i:num) (x:(N)word))) [1]
proof
  !(x:(N)word) (i:num).
      ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
       (i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
       (bit:num->(N)word->bool) (i:num) (x:(N)word)) =
      ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
       (bit:num->(N)word->bool) (i:num) (x:(N)word)) [2]
    by REWRITE_TAC [CONJ_ACI];
  (!(x:(N)word) (b:bool).
       (1 <= 0 /\ (bit:num->(N)word->bool) (0 - 1) (x:(N)word) \/
        (b:bool)) =
       (b:bool)) /\
  (!(x:(N)word) (i:num).
       ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
        (i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
        (bit:num->(N)word->bool) (i:num) (x:(N)word)) =
       ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
        (bit:num->(N)word->bool) (i:num) (x:(N)word))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),2;
  (!(x:(N)word) (b:bool).
       (0 < (dimindex:(N->bool)->num) (:N) /\
        (1 <= 0 /\
         0 < (dimindex:(N->bool)->num) (:N) /\
         (bit:num->(N)word->bool) (0 - 1) (x:(N)word) \/
         (b:bool))) =
       (b:bool)) /\
  (!(x:(N)word) (b:bool) (i:num).
       ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
        (1 <= (i:num) + 1 /\
         (i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
         (bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) \/
         (i:num) + 1 = 0 /\ (b:bool))) =
       ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
        (bit:num->(N)word->bool) (i:num) (x:(N)word))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ADD_EQ_0; LE_1; ADD_SUB; ARITH_EQ; DIMINDEX_NONZERO]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd; BIT_WORD_OR; BIT_WORD_SHL; BIT_WORD_BITVAL]),4;
|miz}));;

let WORD_SHLADD_0 = Miz3_inline.prove
 (`!x:N word. word_shladd x F = word_shl x 1`,
  ("@binding:Library/word_automata.ml:165:4:WORD_SHLADD_0:0", {miz|!(x:(N)word).
    (word_shladd:(N)word->bool->(N)word) (x:(N)word) (F:bool) =
    (word_shl:(N)word->num->(N)word) (x:(N)word) 1 [1] by REWRITE_TAC [word_shladd; BITVAL_CLAUSES; WORD_OR_0];
|miz}));;

let WORD_NUMERAL_SHLADD = Miz3_inline.prove
 (`word(NUMERAL(BIT0 n)):N word = word_shladd (word(NUMERAL n)) F /\
   word(NUMERAL(BIT1 n)):N word = word_shladd (word(NUMERAL n)) T`,
  ("@binding:Library/word_automata.ml:169:4:WORD_NUMERAL_SHLADD:0", {miz|parameter n be num;
(word:num->(N)word) ((NUMERAL:num->num) ((BIT0:num->num) (n:num))) =
(word_shladd:(N)word->bool->(N)word)
((word:num->(N)word) ((NUMERAL:num->num) (n:num)))
(F:bool) /\
(word:num->(N)word) ((NUMERAL:num->num) ((BIT1:num->num) (n:num))) =
(word_shladd:(N)word->bool->(N)word)
((word:num->(N)word) ((NUMERAL:num->num) (n:num)))
(T:bool) [1]
proof
  (word:num->(N)word) ((n:num) + (n:num)) =
  (word_add:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) ((word:num->(N)word) (n:num)) 1)
  ((word:num->(N)word) 0) [2] by CONV_TAC WORD_RULE;
  (word:num->(N)word) ((n:num) + (n:num)) =
  (word_shladd:(N)word->bool->(N)word) ((word:num->(N)word) (n:num))
  (F:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_SHLADD; BITVAL_CLAUSES; WORD_OR_0; ADD1]),2;
  (word:num->(N)word) ((NUMERAL:num->num) ((BIT0:num->num) (n:num))) =
  (word_shladd:(N)word->bool->(N)word)
  ((word:num->(N)word) ((NUMERAL:num->num) (n:num)))
  (F:bool) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMERAL; BIT0; BIT1]),3;
  (word:num->(N)word) (((n:num) + (n:num)) + 1) =
  (word_add:(N)word->(N)word->(N)word)
  ((word_shl:(N)word->num->(N)word) ((word:num->(N)word) (n:num)) 1)
  ((word:num->(N)word) 1) [5] from CONV_TAC WORD_RULE;
  (word:num->(N)word) ((SUC:num->num) ((n:num) + (n:num))) =
  (word_shladd:(N)word->bool->(N)word) ((word:num->(N)word) (n:num))
  (T:bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_SHLADD; BITVAL_CLAUSES; WORD_OR_0; ADD1]),5;
  (word:num->(N)word) ((NUMERAL:num->num) ((BIT1:num->num) (n:num))) =
  (word_shladd:(N)word->bool->(N)word)
  ((word:num->(N)word) ((NUMERAL:num->num) (n:num)))
  (T:bool) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMERAL; BIT0; BIT1]),6;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),4,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expressing right shifts in terms of left, and characterizing top bit.     *)
(* ------------------------------------------------------------------------- *)

let WORD_USHR_SHLADD,WORD_ISHR_SHLADD = ((Miz3_inline.theorem "@binding:Library/word_automata.ml:180:4:WORD_USHR_SHLADD:0" {miz|!(x:(N)word) (y:(N)word).
    ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
    ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
     (y:(N)word) =
     (word:num->(N)word) 0 /\
     (word_shladd:(N)word->bool->(N)word) (y:(N)word)
     ((bit:num->(N)word->bool) 0 (x:(N)word)) =
     (x:(N)word)) [1]
proof
  !(y:(N)word) (x:(N)word).
      ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
      ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (y:(N)word) =
       (word:num->(N)word) 0 /\
       (word_shladd:(N)word->bool->(N)word) (y:(N)word)
       ((bit:num->(N)word->bool) 0 (x:(N)word)) =
       (x:(N)word)) [2]
  proof
    let y x be (N)word;
    (!(i:num).
     (i:num) < (dimindex:(N->bool)->num) (:N) - 1
     ==> (bit:num->(N)word->bool) ((SUC:num->num) (i:num)) (x:(N)word) =
         (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
     (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
     ==> (bit:num->(N)word->bool) (i:num) (y:(N)word) =
         (bit:num->(N)word->bool) ((SUC:num->num) (i:num)) (x:(N)word)) [3]
      by MESON_TAC [ARITH_RULE (parse_term "i < n - 1 <=> SUC i < n")];
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((0 < (dimindex:(N->bool)->num) (:N)
      ==> (1 <= 0 /\ (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
           0 = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
          (bit:num->(N)word->bool) 0 (x:(N)word)) /\
     (!(i:num).
          (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (SUC:num->num) (i:num) /\
               (bit:num->(N)word->bool) ((SUC:num->num) (i:num) - 1)
               (y:(N)word) \/
               (SUC:num->num) (i:num) = 0 /\
               (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
              (x:(N)word))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NOT_SUC; LE_1; ARITH_LE; ARITH_LT; SUC_SUB1; GSYM ADD1]),3;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (1 <= (i:num) /\
              (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
              (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (x:(N)word)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [MESON [num_CASES] (parse_term "(!i. P i) <=> P 0 /\\ (!i. P(SUC i))")]),4;
    ((!(i:num).
          (i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> ~(bit:num->(N)word->bool)
               ((dimindex:(N->bool)->num) (:N) - 1)
               (y:(N)word)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [6] by MIZ3_HOL_BRANCHES [] 1 (thenl_ BINOP_TAC
  [MESON_TAC
     [DIMINDEX_NONZERO; ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)")];
  ALL_TAC]),5;
    (!(i:num).
         ((i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> ~(bit:num->(N)word->bool)
               ((dimindex:(N->bool)->num) (:N) - 1)
               (y:(N)word)) /\
         ((i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),6;
    (!(i:num).
         (i:num) = (dimindex:(N->bool)->num) (:N) - 1 \/
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (~((i:num) = (dimindex:(N->bool)->num) (:N) - 1) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [LT_IMP_NE; TAUT (parse_term "p \\/ q ==> r <=> (p ==> r) /\\ (q ==> r)")]),7;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (~((i:num) = (dimindex:(N->bool)->num) (:N) - 1) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (LAND_CONV
     (SIMP_CONV
        [DIMINDEX_NONZERO;
        ARITH_RULE
          (parse_term "~(n = 0) ==> (i < n <=> i = n - 1 \\/ i < n - 1)")]))),8;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             ((i:num) < (dimindex:(N->bool)->num) (:N) /\
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (i + 1 < n <=> ~(i = n - 1))")]),9;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [BIT_GUARD]),10;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               ((bit:num->(N)word->bool) (i:num)
                ((word_shl:(N)word->num->(N)word) (y:(N)word) 1) \/
                (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [BIT_WORD_SHL; BIT_WORD_USHR; BIT_WORD_ISHR; BIT_WORD_0]),11;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) (i:num)
              ((word_shladd:(N)word->bool->(N)word) (y:(N)word)
              ((bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd; BIT_WORD_OR; BIT_WORD_BITVAL]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_INT_MIN]),13;
  !(y:(N)word) (x:(N)word).
      ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
      ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (y:(N)word) =
       (word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (x:(N)word) /\
       (word_shladd:(N)word->bool->(N)word) (y:(N)word)
       ((bit:num->(N)word->bool) 0 (x:(N)word)) =
       (x:(N)word)) [14]
  proof
    let y x be (N)word;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
             (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num) (y:(N)word) =
             (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
             (x:(N)word)) [15]
      from MESON_TAC [ARITH_RULE (parse_term "i < n - 1 <=> SUC i < n")];
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((0 < (dimindex:(N->bool)->num) (:N)
      ==> (1 <= 0 /\ (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
           0 = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
          (bit:num->(N)word->bool) 0 (x:(N)word)) /\
     (!(i:num).
          (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (SUC:num->num) (i:num) /\
               (bit:num->(N)word->bool) ((SUC:num->num) (i:num) - 1)
               (y:(N)word) \/
               (SUC:num->num) (i:num) = 0 /\
               (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
              (x:(N)word))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NOT_SUC; LE_1; ARITH_LE; ARITH_LT; SUC_SUB1; GSYM ADD1]),15;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (1 <= (i:num) /\
              (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
              (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (x:(N)word)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [MESON [num_CASES] (parse_term "(!i. P i) <=> P 0 /\\ (!i. P(SUC i))")]),16;
    ((!(i:num).
          (i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (x:(N)word) =
              (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (y:(N)word)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [18] by MIZ3_HOL_BRANCHES [] 1 (thenl_ BINOP_TAC
  [MESON_TAC
     [DIMINDEX_NONZERO; ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)")];
  ALL_TAC]),17;
    (!(i:num).
         ((i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (x:(N)word) =
              (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (y:(N)word)) /\
         ((i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),18;
    (!(i:num).
         (i:num) = (dimindex:(N->bool)->num) (:N) - 1 \/
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (if ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [LT_IMP_NE; TAUT (parse_term "p \\/ q ==> r <=> (p ==> r) /\\ (q ==> r)")]),19;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (if ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (LAND_CONV
     (SIMP_CONV
        [DIMINDEX_NONZERO;
        ARITH_RULE
          (parse_term "~(n = 0) ==> (i < n <=> i = n - 1 \\/ i < n - 1)")]))),20;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (if (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [22]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (i + 1 < n <=> ~(i = n - 1))")]),21;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               ((bit:num->(N)word->bool) (i:num)
                ((word_shl:(N)word->num->(N)word) (y:(N)word) 1) \/
                (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [BIT_WORD_SHL; BIT_WORD_USHR; BIT_WORD_ISHR; BIT_WORD_0]),22;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) (i:num)
              ((word_shladd:(N)word->bool->(N)word) (y:(N)word)
              ((bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd; BIT_WORD_OR; BIT_WORD_BITVAL]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_INT_MIN]),24;
  (!(x:(N)word) (y:(N)word).
       ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
       ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (y:(N)word) =
        (word:num->(N)word) 0 /\
        (word_shladd:(N)word->bool->(N)word) (y:(N)word)
        ((bit:num->(N)word->bool) 0 (x:(N)word)) =
        (x:(N)word))) /\
  (!(x:(N)word) (y:(N)word).
       ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
       ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (y:(N)word) =
        (word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (x:(N)word) /\
        (word_shladd:(N)word->bool->(N)word) (y:(N)word)
        ((bit:num->(N)word->bool) 0 (x:(N)word)) =
        (x:(N)word))) [25]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x y:N word.\n        word_ushr x 1 = y <=>\n        word_and word_INT_MIN y = word 0 /\\\n        word_shladd y (bit 0 x) = x) /\\\n   (!x y:N word.\n        word_ishr x 1 = y <=>\n        word_and word_INT_MIN y = word_and word_INT_MIN x /\\\n        word_shladd y (bit 0 x) = x)") (ACCEPT_TAC o CONJUNCT1)),25;
|miz}),(Miz3_inline.theorem "@binding:Library/word_automata.ml:180:21:WORD_ISHR_SHLADD:0" {miz|!(x:(N)word) (y:(N)word).
    ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
    ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
     (y:(N)word) =
     (word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
     (x:(N)word) /\
     (word_shladd:(N)word->bool->(N)word) (y:(N)word)
     ((bit:num->(N)word->bool) 0 (x:(N)word)) =
     (x:(N)word)) [1]
proof
  !(y:(N)word) (x:(N)word).
      ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
      ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (y:(N)word) =
       (word:num->(N)word) 0 /\
       (word_shladd:(N)word->bool->(N)word) (y:(N)word)
       ((bit:num->(N)word->bool) 0 (x:(N)word)) =
       (x:(N)word)) [2]
  proof
    let y x be (N)word;
    (!(i:num).
     (i:num) < (dimindex:(N->bool)->num) (:N) - 1
     ==> (bit:num->(N)word->bool) ((SUC:num->num) (i:num)) (x:(N)word) =
         (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
     (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
     ==> (bit:num->(N)word->bool) (i:num) (y:(N)word) =
         (bit:num->(N)word->bool) ((SUC:num->num) (i:num)) (x:(N)word)) [3]
      by MESON_TAC [ARITH_RULE (parse_term "i < n - 1 <=> SUC i < n")];
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((0 < (dimindex:(N->bool)->num) (:N)
      ==> (1 <= 0 /\ (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
           0 = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
          (bit:num->(N)word->bool) 0 (x:(N)word)) /\
     (!(i:num).
          (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (SUC:num->num) (i:num) /\
               (bit:num->(N)word->bool) ((SUC:num->num) (i:num) - 1)
               (y:(N)word) \/
               (SUC:num->num) (i:num) = 0 /\
               (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
              (x:(N)word))) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NOT_SUC; LE_1; ARITH_LE; ARITH_LT; SUC_SUB1; GSYM ADD1]),3;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (1 <= (i:num) /\
              (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
              (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (x:(N)word)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [MESON [num_CASES] (parse_term "(!i. P i) <=> P 0 /\\ (!i. P(SUC i))")]),4;
    ((!(i:num).
          (i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> ~(bit:num->(N)word->bool)
               ((dimindex:(N->bool)->num) (:N) - 1)
               (y:(N)word)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [6] by MIZ3_HOL_BRANCHES [] 1 (thenl_ BINOP_TAC
  [MESON_TAC
     [DIMINDEX_NONZERO; ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)")];
  ALL_TAC]),5;
    (!(i:num).
         ((i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> ~(bit:num->(N)word->bool)
               ((dimindex:(N->bool)->num) (:N) - 1)
               (y:(N)word)) /\
         ((i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),6;
    (!(i:num).
         (i:num) = (dimindex:(N->bool)->num) (:N) - 1 \/
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (~((i:num) = (dimindex:(N->bool)->num) (:N) - 1) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [LT_IMP_NE; TAUT (parse_term "p \\/ q ==> r <=> (p ==> r) /\\ (q ==> r)")]),7;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (~((i:num) = (dimindex:(N->bool)->num) (:N) - 1) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (LAND_CONV
     (SIMP_CONV
        [DIMINDEX_NONZERO;
        ARITH_RULE
          (parse_term "~(n = 0) ==> (i < n <=> i = n - 1 \\/ i < n - 1)")]))),8;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)) =
             ((i:num) < (dimindex:(N->bool)->num) (:N) /\
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (i + 1 < n <=> ~(i = n - 1))")]),9;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
                (bit:num->(N)word->bool) (i:num) (y:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [11]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [BIT_GUARD]),10;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               ((bit:num->(N)word->bool) (i:num)
                ((word_shl:(N)word->num->(N)word) (y:(N)word) 1) \/
                (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [BIT_WORD_SHL; BIT_WORD_USHR; BIT_WORD_ISHR; BIT_WORD_0]),11;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) (i:num)
              ((word_shladd:(N)word->bool->(N)word) (y:(N)word)
              ((bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd; BIT_WORD_OR; BIT_WORD_BITVAL]),12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_INT_MIN]),13;
  !(y:(N)word) (x:(N)word).
      ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
      ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (y:(N)word) =
       (word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
       (x:(N)word) /\
       (word_shladd:(N)word->bool->(N)word) (y:(N)word)
       ((bit:num->(N)word->bool) 0 (x:(N)word)) =
       (x:(N)word)) [14]
  proof
    let y x be (N)word;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
             (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num) (y:(N)word) =
             (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
             (x:(N)word)) [15]
      from MESON_TAC [ARITH_RULE (parse_term "i < n - 1 <=> SUC i < n")];
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((0 < (dimindex:(N->bool)->num) (:N)
      ==> (1 <= 0 /\ (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
           0 = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
          (bit:num->(N)word->bool) 0 (x:(N)word)) /\
     (!(i:num).
          (SUC:num->num) (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (SUC:num->num) (i:num) /\
               (bit:num->(N)word->bool) ((SUC:num->num) (i:num) - 1)
               (y:(N)word) \/
               (SUC:num->num) (i:num) = 0 /\
               (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) ((SUC:num->num) (i:num))
              (x:(N)word))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [NOT_SUC; LE_1; ARITH_LE; ARITH_LT; SUC_SUB1; GSYM ADD1]),15;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (1 <= (i:num) /\
              (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
              (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (x:(N)word)) [17]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV
  [MESON [num_CASES] (parse_term "(!i. P i) <=> P 0 /\\ (!i. P(SUC i))")]),16;
    ((!(i:num).
          (i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (x:(N)word) =
              (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (y:(N)word)) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [18] by MIZ3_HOL_BRANCHES [] 1 (thenl_ BINOP_TAC
  [MESON_TAC
     [DIMINDEX_NONZERO; ARITH_RULE (parse_term "n - 1 < n <=> ~(n = 0)")];
  ALL_TAC]),17;
    (!(i:num).
         ((i:num) = (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (x:(N)word) =
              (bit:num->(N)word->bool)
              ((dimindex:(N->bool)->num) (:N) - 1)
              (y:(N)word)) /\
         ((i:num) < (dimindex:(N->bool)->num) (:N) - 1
          ==> (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (bit:num->(N)word->bool) (i:num) (y:(N)word))) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [19]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),18;
    (!(i:num).
         (i:num) = (dimindex:(N->bool)->num) (:N) - 1 \/
         (i:num) < (dimindex:(N->bool)->num) (:N) - 1
         ==> (if ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [LT_IMP_NE; TAUT (parse_term "p \\/ q ==> r <=> (p ==> r) /\\ (q ==> r)")]),19;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (if ~((i:num) = (dimindex:(N->bool)->num) (:N) - 1)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [21]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC
  (LAND_CONV
     (SIMP_CONV
        [DIMINDEX_NONZERO;
        ARITH_RULE
          (parse_term "~(n = 0) ==> (i < n <=> i = n - 1 \\/ i < n - 1)")]))),20;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (if (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              then (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word)
              else (bit:num->(N)word->bool)
                   ((dimindex:(N->bool)->num) (:N) - 1)
                   (x:(N)word)) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (1 <= (i:num) /\
               (bit:num->(N)word->bool) ((i:num) - 1) (y:(N)word) \/
               (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [22]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [ARITH_RULE (parse_term "i < n ==> (i + 1 < n <=> ~(i = n - 1))")]),21;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               ((bit:num->(N)word->bool) (i:num)
                ((word_shl:(N)word->num->(N)word) (y:(N)word) 1) \/
                (i:num) = 0 /\ (bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [BIT_WORD_SHL; BIT_WORD_USHR; BIT_WORD_ISHR; BIT_WORD_0]),22;
    (!(i:num).
         (i:num) < (dimindex:(N->bool)->num) (:N)
         ==> (bit:num->(N)word->bool) (i:num)
             ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1) =
             (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
    ((!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word)) =
              ((i:num) < (dimindex:(N->bool)->num) (:N) /\
               (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
               (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
     (!(i:num).
          (i:num) < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) (i:num)
              ((word_shladd:(N)word->bool->(N)word) (y:(N)word)
              ((bit:num->(N)word->bool) 0 (x:(N)word))) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [word_shladd; BIT_WORD_OR; BIT_WORD_BITVAL]),23;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_INT_MIN]),24;
  (!(x:(N)word) (y:(N)word).
       ((word_ushr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
       ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (y:(N)word) =
        (word:num->(N)word) 0 /\
        (word_shladd:(N)word->bool->(N)word) (y:(N)word)
        ((bit:num->(N)word->bool) 0 (x:(N)word)) =
        (x:(N)word))) /\
  (!(x:(N)word) (y:(N)word).
       ((word_ishr:(N)word->num->(N)word) (x:(N)word) 1 = (y:(N)word)) =
       ((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (y:(N)word) =
        (word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
        (x:(N)word) /\
        (word_shladd:(N)word->bool->(N)word) (y:(N)word)
        ((bit:num->(N)word->bool) 0 (x:(N)word)) =
        (x:(N)word))) [25]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,14;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!x y:N word.\n        word_ushr x 1 = y <=>\n        word_and word_INT_MIN y = word 0 /\\\n        word_shladd y (bit 0 x) = x) /\\\n   (!x y:N word.\n        word_ishr x 1 = y <=>\n        word_and word_INT_MIN y = word_and word_INT_MIN x /\\\n        word_shladd y (bit 0 x) = x)") (ACCEPT_TAC o CONJUNCT2)),25;
|miz}));;

let DEFINE_WORD_INT_MIN = Miz3_inline.prove
 (`~(word_INT_MIN:N word = word 0) /\
   word_shladd word_INT_MIN F :N word = word 0`,
  ("@binding:Library/word_automata.ml:207:4:DEFINE_WORD_INT_MIN:0", {miz|~((word_INT_MIN:(N)word) = (word:num->(N)word) 0) /\
(word_shladd:(N)word->bool->(N)word) (word_INT_MIN:(N)word) (F:bool) =
(word:num->(N)word) 0 [1]
proof
  ~((dimindex:(N->bool)->num) (:N) <=
    (dimindex:(N->bool)->num) (:N) - 1) [2] by REWRITE_TAC
  [DIMINDEX_NONZERO; ARITH_RULE (parse_term "n <= n - 1 <=> n = 0")];
  2 EXP (dimindex:(N->bool)->num) (:N) <=
  2 EXP ((dimindex:(N->bool)->num) (:N) - 1) \/
  2 EXP ((dimindex:(N->bool)->num) (:N) - 1) = 0
  ==> (F:bool) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXP; EXP_EQ_0; ARITH_EQ]),2;
  ~(num_divides:num->num->bool) (2 EXP (dimindex:(N->bool)->num) (:N))
   (2 EXP ((dimindex:(N->bool)->num) (:N) - 1)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),3;
  ~(num_divides:num->num->bool) (2 EXP (dimindex:(N->bool)->num) (:N))
   (2 EXP ((dimindex:(N->bool)->num) (:N) - 1)) /\
  (num_divides:num->num->bool) (2 EXP (dimindex:(N->bool)->num) (:N))
  (2 EXP (dimindex:(N->bool)->num) (:N)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMBER_RULE (parse_term "(n:num) divides n")]),4;
  ~(int_divides:int->int->bool)
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N)))
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N) - 1)) /\
  (int_divides:int->int->bool)
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N)))
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [INT_OF_NUM_CLAUSES; GSYM num_divides]),5;
  ~(int_divides:int->int->bool)
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N)))
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N) - 1)) /\
  (int_divides:int->int->bool)
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N)))
  ((int_mul:int->int->int) ((int_of_num:num->int)2)
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N) - 1))) [7] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [GSYM (CONJUNCT2 INT_POW);
  DIMINDEX_NONZERO;
  ARITH_RULE (parse_term "~(n = 0) ==> SUC(n - 1) = n")]),6;
  ~((int_neg:int->int)
    ((int_pow:int->num->int) ((int_of_num:num->int)2)
    ((dimindex:(N->bool)->num) (:N) - 1)) ==
    (int_of_num:num->int)0)
   ((int_mod:int->int->int->bool)
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N)))) /\
  ((int_neg:int->int)
   ((int_mul:int->int->int) ((int_of_num:num->int)2)
   ((int_pow:int->num->int) ((int_of_num:num->int)2)
   ((dimindex:(N->bool)->num) (:N) - 1))) ==
   (int_of_num:num->int)0)
  ((int_mod:int->int->int->bool)
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N)))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [INTEGER_RULE (parse_term "(--x:int == &0) (mod n) <=> n divides x")]),7;
  ~((iword:int->(N)word)
    ((int_neg:int->int)
    ((int_pow:int->num->int) ((int_of_num:num->int)2)
    ((dimindex:(N->bool)->num) (:N) - 1))) =
    (word:num->(N)word) 0) /\
  (iword:int->(N)word)
  ((int_mul:int->int->int) ((int_of_num:num->int)2)
  ((int_neg:int->int)
  ((int_pow:int->num->int) ((int_of_num:num->int)2)
  ((dimindex:(N->bool)->num) (:N) - 1)))) =
  (word:num->(N)word) 0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_IWORD; IWORD_EQ; INT_MUL_RNEG]),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [WORD_SHLADD_0;
  word_INT_MIN;
  WORD_RULE (parse_term "word_shl (iword x) 1 = iword(&2 * x)")]),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Expressing inequalities in terms of the top bit.                          *)
(* ------------------------------------------------------------------------- *)

let VAL_LT_ELIM_THM = Miz3_inline.prove
 (`!x y:N word.
        val x < val y <=>
        ~(word_and word_INT_MIN
                   (word_or (word_and (word_not x) y)
                            (word_and (word_or (word_not x) y)
                                      (word_sub x y))) =
          word 0)`,
  ("@binding:Library/word_automata.ml:226:4:VAL_LT_ELIM_THM:0", {miz|!(x:(N)word) (y:(N)word).
    ((val:(N)word->num) (x:(N)word) < (val:(N)word->num) (y:(N)word)) =
    ~((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
      ((word_or:(N)word->(N)word->(N)word)
       ((word_and:(N)word->(N)word->(N)word)
        ((word_not:(N)word->(N)word) (x:(N)word))
       (y:(N)word))
      ((word_and:(N)word->(N)word->(N)word)
       ((word_or:(N)word->(N)word->(N)word)
        ((word_not:(N)word->(N)word) (x:(N)word))
       (y:(N)word))
      ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)))) =
      (word:num->(N)word) 0) [1]
proof
  !(x:(N)word) (y:(N)word).
      ((val:(N)word->num) (x:(N)word) < (val:(N)word->num) (y:(N)word)) =
      ~((dimindex:(N->bool)->num) (:N) - 1 <
        (dimindex:(N->bool)->num) (:N)
        ==> ~(bit:num->(N)word->bool)
             ((dimindex:(N->bool)->num) (:N) - 1)
             ((word_or:(N)word->(N)word->(N)word)
              ((word_and:(N)word->(N)word->(N)word)
               ((word_not:(N)word->(N)word) (x:(N)word))
              (y:(N)word))
             ((word_and:(N)word->(N)word->(N)word)
              ((word_or:(N)word->(N)word->(N)word)
               ((word_not:(N)word->(N)word) (x:(N)word))
              (y:(N)word))
             ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word))))) [2] by CONV_TAC WORD_ARITH;
  !(x:(N)word) (y:(N)word).
      ((val:(N)word->num) (x:(N)word) < (val:(N)word->num) (y:(N)word)) =
      ~(!(i:num).
            ~((i:num) < (dimindex:(N->bool)->num) (:N) /\
              (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
              (bit:num->(N)word->bool) (i:num)
              ((word_or:(N)word->(N)word->(N)word)
               ((word_and:(N)word->(N)word->(N)word)
                ((word_not:(N)word->(N)word) (x:(N)word))
               (y:(N)word))
              ((word_and:(N)word->(N)word->(N)word)
               ((word_or:(N)word->(N)word->(N)word)
                ((word_not:(N)word->(N)word) (x:(N)word))
               (y:(N)word))
              ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word)))))) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_UNWIND_THM2;
  TAUT (parse_term "~(p /\\ q /\\ r) <=> q ==> p ==> ~r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS; BIT_WORD_AND; BIT_WORD_INT_MIN; BIT_WORD_0]),3;
|miz}));;

let IVAL_LT_ELIM_THM = Miz3_inline.prove
 (`!x y:N word.
        ival x < ival y <=>
        ~(word_and word_INT_MIN
                   (word_or (word_and x (word_not y))
                            (word_and (word_not(word_xor x y))
                                      (word_sub x y))) =
          word 0)`,
  ("@binding:Library/word_automata.ml:238:4:IVAL_LT_ELIM_THM:0", {miz|!(x:(N)word) (y:(N)word).
    (int_lt:int->int->bool) ((ival:(N)word->int) (x:(N)word))
    ((ival:(N)word->int) (y:(N)word)) =
    ~((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
      ((word_or:(N)word->(N)word->(N)word)
       ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
       ((word_not:(N)word->(N)word) (y:(N)word)))
      ((word_and:(N)word->(N)word->(N)word)
       ((word_not:(N)word->(N)word)
       ((word_xor:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)))
      ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)))) =
      (word:num->(N)word) 0) [1]
proof
  !(x:(N)word) (y:(N)word).
      (int_lt:int->int->bool) ((ival:(N)word->int) (x:(N)word))
      ((ival:(N)word->int) (y:(N)word)) =
      ~((dimindex:(N->bool)->num) (:N) - 1 <
        (dimindex:(N->bool)->num) (:N)
        ==> ~(bit:num->(N)word->bool)
             ((dimindex:(N->bool)->num) (:N) - 1)
             ((word_or:(N)word->(N)word->(N)word)
              ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
              ((word_not:(N)word->(N)word) (y:(N)word)))
             ((word_and:(N)word->(N)word->(N)word)
              ((word_not:(N)word->(N)word)
              ((word_xor:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word)))
             ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word))))) [2] by CONV_TAC WORD_ARITH;
  !(x:(N)word) (y:(N)word).
      (int_lt:int->int->bool) ((ival:(N)word->int) (x:(N)word))
      ((ival:(N)word->int) (y:(N)word)) =
      ~(!(i:num).
            ~((i:num) < (dimindex:(N->bool)->num) (:N) /\
              (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
              (bit:num->(N)word->bool) (i:num)
              ((word_or:(N)word->(N)word->(N)word)
               ((word_and:(N)word->(N)word->(N)word) (x:(N)word)
               ((word_not:(N)word->(N)word) (y:(N)word)))
              ((word_and:(N)word->(N)word->(N)word)
               ((word_not:(N)word->(N)word)
               ((word_xor:(N)word->(N)word->(N)word) (x:(N)word)
               (y:(N)word)))
              ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word)))))) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_UNWIND_THM2;
  TAUT (parse_term "~(p /\\ q /\\ r) <=> q ==> p ==> ~r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_EQ_BITS; BIT_WORD_AND; BIT_WORD_INT_MIN; BIT_WORD_0]),3;
|miz}));;

let IVAL_LT_0_ELIM_THM = Miz3_inline.prove
 (`!x:N word.
        ival x < &0 <=> ~(word_and word_INT_MIN x = word 0)`,
  ("@binding:Library/word_automata.ml:250:4:IVAL_LT_0_ELIM_THM:0", {miz|!(x:(N)word).
    (int_lt:int->int->bool) ((ival:(N)word->int) (x:(N)word))
    ((int_of_num:num->int)0) =
    ~((word_and:(N)word->(N)word->(N)word) (word_INT_MIN:(N)word)
      (x:(N)word) =
      (word:num->(N)word) 0) [1]
proof
  !(x:(N)word).
      (bit:num->(N)word->bool) ((dimindex:(N->bool)->num) (:N) - 1)
      (x:(N)word) =
      ~((dimindex:(N->bool)->num) (:N) - 1 <
        (dimindex:(N->bool)->num) (:N)
        ==> ~(bit:num->(N)word->bool)
             ((dimindex:(N->bool)->num) (:N) - 1)
             (x:(N)word)) [2] by CONV_TAC WORD_ARITH;
  !(x:(N)word).
      (bit:num->(N)word->bool) ((dimindex:(N->bool)->num) (:N) - 1)
      (x:(N)word) =
      ~(!(i:num).
            ~((i:num) < (dimindex:(N->bool)->num) (:N) /\
              (i:num) = (dimindex:(N->bool)->num) (:N) - 1 /\
              (bit:num->(N)word->bool) (i:num) (x:(N)word))) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FORALL_UNWIND_THM2;
  TAUT (parse_term "~(p /\\ q /\\ r) <=> q ==> p ==> ~r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [GSYM MSB_IVAL; WORD_EQ_BITS; BIT_WORD_AND; BIT_WORD_INT_MIN; BIT_WORD_0]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful to reduce to the Horn case.                                        *)
(* ------------------------------------------------------------------------- *)

let CONJ_WORD_EQ_0 = (Miz3_inline.theorem "@binding:Library/word_automata.ml:262:4:CONJ_WORD_EQ_0:0" {miz|!(x:(N)word) (y:(N)word).
    ((x:(N)word) = (word:num->(N)word) 0 /\
     (y:(N)word) = (word:num->(N)word) 0) =
    (word_or:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
    (word:num->(N)word) 0 [1] by ACCEPT_TAC (GSYM WORD_OR_EQ_0);
|miz});;

let DISJ_WORD_EQ_0 = Miz3_inline.prove
 (`!x y:N word.
        x = word 0 \/ y = word 0 <=>
        word_and (word_or x (word_neg x)) (word_or y (word_neg y)) = word 0`,
  ("@binding:Library/word_automata.ml:264:4:DISJ_WORD_EQ_0:0", {miz|!(x:(N)word) (y:(N)word).
    ((x:(N)word) = (word:num->(N)word) 0 \/
     (y:(N)word) = (word:num->(N)word) 0) =
    (word_and:(N)word->(N)word->(N)word)
    ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
    ((word_neg:(N)word->(N)word) (x:(N)word)))
    ((word_or:(N)word->(N)word->(N)word) (y:(N)word)
    ((word_neg:(N)word->(N)word) (y:(N)word))) =
    (word:num->(N)word) 0 [1]
proof
  let x y be (N)word;
  ((!(i:num).
        (i:num) < (dimindex:(N->bool)->num) (:N)
        ==> ~(bit:num->(N)word->bool) (i:num) (x:(N)word)) \/
   (!(i:num).
        (i:num) < (dimindex:(N->bool)->num) (:N)
        ==> ~(bit:num->(N)word->bool) (i:num) (y:(N)word))) =
  (!(i:num).
       (i:num) < (dimindex:(N->bool)->num) (:N)
       ==> ~((?(j:num).
                  (j:num) <= (i:num) /\
                  (bit:num->(N)word->bool) (j:num) (x:(N)word)) /\
             (?(j:num).
                  (j:num) <= (i:num) /\
                  (bit:num->(N)word->bool) (j:num) (y:(N)word)))) [2]
    by MESON_TAC [LE_CASES; LET_TRANS];
  ((!(i:num).
        (i:num) < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) (i:num) (x:(N)word) =
            (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) \/
   (!(i:num).
        (i:num) < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) (i:num) (y:(N)word) =
            (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0))) =
  (!(i:num).
       (i:num) < (dimindex:(N->bool)->num) (:N)
       ==> (bit:num->(N)word->bool) (i:num)
           ((word_and:(N)word->(N)word->(N)word)
            ((word_or:(N)word->(N)word->(N)word) (x:(N)word)
            ((word_neg:(N)word->(N)word) (x:(N)word)))
           ((word_or:(N)word->(N)word->(N)word) (y:(N)word)
           ((word_neg:(N)word->(N)word) (y:(N)word)))) =
           (bit:num->(N)word->bool) (i:num) ((word:num->(N)word) 0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [BIT_WORD_AND; BIT_WORD_OR_NEG; BIT_WORD_0]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [WORD_EQ_BITS_ALT]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Identify shift-right terms, and terms involving carry from bit i to i + 1 *)
(* ------------------------------------------------------------------------- *)

let is_shr tm =
  match tm with
    Comb(Comb(Const("word_ushr",_),_),_) -> true
  | Comb(Comb(Const("word_ishr",_),_),_) -> true
  | _ -> false;;

let carrying tm =
  match tm with
    Comb(Comb(Const("word_add",_),_),_) -> true
  | Comb(Comb(Const("word_sub",_),_),_) -> true
  | Comb(Comb(Const("word_shladd",_),_),_) -> true
  | Comb(Const("word_neg",_),
         Comb(Const("word",_),
              Comb(Const("bitval",_),_))) -> false
  | Comb(Const("word_neg",_),_) -> true
  | _ -> false;;

(* ------------------------------------------------------------------------- *)
(* Convert canonical goal into Boolean reachability.                         *)
(* ------------------------------------------------------------------------- *)

let WORD_AUTO_TRANSIFY_TAC =
  let pth = Miz3_inline.prove
   (`!step init final b n.
          (!s s':S. init s /\ RTC step s s' ==> final s')
          ==> init(b 0)
              ==> (!i. i + 1 < n ==> step (b i) (b(i+1)))
                  ==> !i. i < n ==> final(b i)`,
    ("@binding:Library/word_automata.ml:298:12:__miz3_local_13563:0", {miz|!(step:S->S->bool) (init:S->bool) (final:S->bool) (b:num->S) 
    (n:num).
    (!(s:S) (s':S).
         (init:S->bool) (s:S) /\
         (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S) (s':S)
         ==> (final:S->bool) (s':S))
    ==> (init:S->bool) ((b:num->S) 0)
    ==> (!(i:num).
             (i:num) + 1 < (n:num)
             ==> (step:S->S->bool) ((b:num->S) (i:num))
                 ((b:num->S) ((i:num) + 1)))
    ==> (!(i:num).
             (i:num) < (n:num) ==> (final:S->bool) ((b:num->S) (i:num))) [1]
proof
  !(init:S->bool) (final:S->bool) (step:S->S->bool) (n:num) 
      (b:num->S).
      (!(s:S) (s':S).
           (init:S->bool) (s:S) /\
           (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
           (s':S)
           ==> (final:S->bool) (s':S))
      ==> (init:S->bool) ((b:num->S) 0)
      ==> (!(i:num).
               (i:num) + 1 < (n:num)
               ==> (step:S->S->bool) ((b:num->S) (i:num))
                   ((b:num->S) ((i:num) + 1)))
      ==> (!(i:num).
               (i:num) < (n:num)
               ==> (final:S->bool) ((b:num->S) (i:num))) [2]
  proof
    let init final be S->bool;
    let step be S->S->bool;
    let n be num;
    let b be num->S;
    (!(i:num).
         (i:num) + 1 < (n:num)
         ==> (step:S->S->bool) ((b:num->S) (i:num))
             ((b:num->S) ((i:num) + 1)))
    ==> (init:S->bool) ((b:num->S) 0)
    ==> (!(s:S) (s':S).
             (init:S->bool) (s:S) /\
             (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
             (s':S)
             ==> (final:S->bool) (s':S))
    ==> (!(i:num).
             (i:num) < (n:num) ==> (final:S->bool) ((b:num->S) (i:num))) [3]
    proof
      assume !(i:num).
                 (i:num) + 1 < (n:num)
                 ==> (step:S->S->bool) ((b:num->S) (i:num))
                     ((b:num->S) ((i:num) + 1)) [4];
      assume (init:S->bool) ((b:num->S) 0) [5];
      assume !(s:S) (s':S).
                 (init:S->bool) (s:S) /\
                 (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool) (s:S)
                 (s':S)
                 ==> (final:S->bool) (s':S) [6];
      (0 < (n:num)
       ==> (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool)
           ((b:num->S) 0)
           ((b:num->S) 0)) /\
      (!(i:num).
           ((i:num) < (n:num)
            ==> (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool)
                ((b:num->S) 0)
                ((b:num->S) (i:num)))
           ==> (SUC:num->num) (i:num) < (n:num)
           ==> (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool)
               ((b:num->S) 0)
               ((b:num->S) ((SUC:num->num) (i:num)))) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [RTC_RULES; ADD1; ARITH_RULE (parse_term "i + 1 < n ==> i < n")]),6,5,4;
      !(i:num).
          (i:num) < (n:num)
          ==> (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool)
              ((b:num->S) 0)
              ((b:num->S) (i:num)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),6,5,4,7;
      (!(i:num).
           (i:num) < (n:num)
           ==> (RTC:(S->S->bool)->S->S->bool) (step:S->S->bool)
               ((b:num->S) 0)
               ((b:num->S) (i:num)))
      ==> (!(i:num).
               (i:num) < (n:num)
               ==> (final:S->bool) ((b:num->S) (i:num))) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,4;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!i. i < n ==> RTC step ((b:num->S) 0) (b i)")
  MP_TAC),6,5,4,8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz})) in
  let n_ty = `:N` and plus = `(+):num->num->num` and one_tm = `1` in
  let has_word_ty tm =
    match type_of tm with
      Tyapp("word",[_]) -> true
    | _ -> false
  and boolify tm =
    match tm with
      Var(s,t) -> mk_var(s,bool_ty)
    | _ -> failwith "boolify"
  and mk_bit itm tm =
    match type_of tm with
      Tyapp("word",[nty]) -> mk_comb(mk_comb(mk_const("bit",[nty,n_ty]),itm),tm)
    | _ -> failwith "mk_bit"
  and plus1 itm = mk_comb(mk_comb(plus,itm),one_tm) in
  fun (asl,w as gl) ->
    let wvs = filter has_word_ty (frees w) in
    let bvs = variants (frees w) (map boolify wvs) in
    let bvs' = variants (bvs @ frees w) bvs in
    let btup = end_itlist (curry mk_pair) bvs
    and btup' = end_itlist (curry mk_pair) bvs' in
    let init,stepconc = dest_imp w in
    let init' =
      mk_gabs(btup,subst (zip bvs (map (mk_bit `0`) wvs)) init) in
    let step,conc = dest_imp stepconc in
    let itm,stepimp = dest_forall step in
    let step' = list_mk_gabs([btup;btup'],
                             subst (zip bvs (map (mk_bit itm) wvs) @
                                    zip bvs' (map (mk_bit (plus1 itm)) wvs))
                                   (rand stepimp)) in
    let jtm,finalimp = dest_forall conc in
    let final' = mk_gabs(btup',
                    subst (zip bvs' (map (mk_bit jtm) wvs)) (rand finalimp)) in
    let th1 = ISPECL [step';init';final'] pth in
    let th2 = REWRITE_RULE[FORALL_PAIR_FUN_THM] th1 in
    let th3 = SPECL (map (curry mk_abs itm o mk_bit itm) wvs) th2 in
    let th4 = CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV) th3 in
    MATCH_MP_TAC th4 gl;;

(* ------------------------------------------------------------------------- *)
(* Basic tactic for special Horn s = 0 ==> t = 0 case.                       *)
(* ------------------------------------------------------------------------- *)

let LSB_CARRYING = Miz3_inline.prove
 (`(!x z:N word. word_neg x = z ==> (bit 0 z <=> bit 0 x)) /\
   (!x y z:N word. word_add x y = z ==> (bit 0 z <=> ~(bit 0 x <=> bit 0 y))) /\
   (!x y z:N word. word_sub x y = z ==> (bit 0 z <=> ~(bit 0 x <=> bit 0 y))) /\
   (!x (z:N word) b. word_shladd x b = z ==> (bit 0 z <=> b)) /\
   (!a b:N word. a = b ==> (bit 0 a <=> bit 0 b))`,
  ("@binding:Library/word_automata.ml:350:4:LSB_CARRYING:0", {miz|(!(x:(N)word) (z:(N)word).
     (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
     ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
         (bit:num->(N)word->bool) 0 (x:(N)word)) /\
(!(x:(N)word) (y:(N)word) (z:(N)word).
     (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
     (z:(N)word)
     ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
         ~((bit:num->(N)word->bool) 0 (x:(N)word) =
           (bit:num->(N)word->bool) 0 (y:(N)word))) /\
(!(x:(N)word) (y:(N)word) (z:(N)word).
     (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
     (z:(N)word)
     ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
         ~((bit:num->(N)word->bool) 0 (x:(N)word) =
           (bit:num->(N)word->bool) 0 (y:(N)word))) /\
(!(x:(N)word) (z:(N)word) (b:bool).
     (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
     (z:(N)word)
     ==> (bit:num->(N)word->bool) 0 (z:(N)word) = (b:bool)) /\
(!(a:(N)word) (b:(N)word).
     (a:(N)word) = (b:(N)word)
     ==> (bit:num->(N)word->bool) 0 (a:(N)word) =
         (bit:num->(N)word->bool) 0 (b:(N)word)) [1]
proof
  !(z:(N)word) (x:(N)word).
      (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          (bit:num->(N)word->bool) 0 (x:(N)word) [2]
  proof
    let z x be (N)word;
    (0 < (dimindex:(N->bool)->num) (:N) /\
    (bit:num->(N)word->bool) 0 (x:(N)word)) =
    (bit:num->(N)word->bool) 0 (x:(N)word) [3]
      by SIMP_TAC [LE_1; DIMINDEX_NONZERO];
    (0 < (dimindex:(N->bool)->num) (:N) /\
     (bit:num->(N)word->bool) 0 (x:(N)word) =
     (0 = 0 \/
      ~(bit:num->(N)word->bool) (0 - 1) (x:(N)word) /\
      ~(bit:num->(N)word->bool) (0 - 1)
       ((word_neg:(N)word->(N)word) (x:(N)word)))) =
    (bit:num->(N)word->bool) 0 (x:(N)word) [4]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),3;
    (bit:num->(N)word->bool) 0
    ((word_neg:(N)word->(N)word) (x:(N)word)) =
    (bit:num->(N)word->bool) 0 (x:(N)word) [5]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5;
  !(x:(N)word) (z:(N)word).
      (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          (bit:num->(N)word->bool) 0 (x:(N)word) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(z:(N)word) (x:(N)word) (y:(N)word).
      (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          ~((bit:num->(N)word->bool) 0 (x:(N)word) =
            (bit:num->(N)word->bool) 0 (y:(N)word)) [7]
  proof
    let z x y be (N)word;
    (0 < (dimindex:(N->bool)->num) (:N) /\
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
     (bit:num->(N)word->bool) 0 (y:(N)word))) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
    (bit:num->(N)word->bool) 0 (y:(N)word)) [8]
      from SIMP_TAC [LE_1; DIMINDEX_NONZERO];
    (0 < (dimindex:(N->bool)->num) (:N) /\
     ((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) =
     (~(0 = 0) /\
      ((bit:num->(N)word->bool) (0 - 1) (x:(N)word) /\
       (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
       ((bit:num->(N)word->bool) (0 - 1) (x:(N)word) \/
        (bit:num->(N)word->bool) (0 - 1) (y:(N)word)) /\
       ~(bit:num->(N)word->bool) (0 - 1)
        ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))))) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),8;
    (bit:num->(N)word->bool) 0
    ((word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),10;
  !(x:(N)word) (y:(N)word) (z:(N)word).
      (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          ~((bit:num->(N)word->bool) 0 (x:(N)word) =
            (bit:num->(N)word->bool) 0 (y:(N)word)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),7;
  !(z:(N)word) (x:(N)word) (y:(N)word).
      (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          ~((bit:num->(N)word->bool) 0 (x:(N)word) =
            (bit:num->(N)word->bool) 0 (y:(N)word)) [12]
  proof
    let z x y be (N)word;
    (0 < (dimindex:(N->bool)->num) (:N) /\
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
     (bit:num->(N)word->bool) 0 (y:(N)word))) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
    (bit:num->(N)word->bool) 0 (y:(N)word)) [13]
      from SIMP_TAC [LE_1; DIMINDEX_NONZERO];
    (0 < (dimindex:(N->bool)->num) (:N) /\
     ((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) =
     (~(0 = 0) /\
      (~(bit:num->(N)word->bool) (0 - 1) (x:(N)word) /\
       (bit:num->(N)word->bool) (0 - 1) (y:(N)word) \/
       (~(bit:num->(N)word->bool) (0 - 1) (x:(N)word) \/
        (bit:num->(N)word->bool) (0 - 1) (y:(N)word)) /\
       (bit:num->(N)word->bool) (0 - 1)
       ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))))) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC NUM_REDUCE_CONV),13;
    (bit:num->(N)word->bool) 0
    ((word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word)) =
    ~((bit:num->(N)word->bool) 0 (x:(N)word) =
      (bit:num->(N)word->bool) 0 (y:(N)word)) [15]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),14;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),15;
  !(x:(N)word) (y:(N)word) (z:(N)word).
      (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) =
          ~((bit:num->(N)word->bool) 0 (x:(N)word) =
            (bit:num->(N)word->bool) 0 (y:(N)word)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),12;
  !(x:(N)word) (z:(N)word) (b:bool).
      (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
      (z:(N)word)
      ==> (bit:num->(N)word->bool) 0 (z:(N)word) = (b:bool) [17]
  proof
    let x z be (N)word;
    let b be bool;
    (b:bool) = (b:bool) [18] from CONV_TAC NUM_REDUCE_CONV;
    (bit:num->(N)word->bool) 0
    ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool)) =
    (b:bool) [19]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),18;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),19;
  !(a:(N)word) (b:(N)word).
      (a:(N)word) = (b:(N)word)
      ==> (bit:num->(N)word->bool) 0 (a:(N)word) =
          (bit:num->(N)word->bool) 0 (b:(N)word) [20]
  proof
    let a b be (N)word;
    (bit:num->(N)word->bool) 0 (a:(N)word) =
    (bit:num->(N)word->bool) 0 (a:(N)word) [21] from REWRITE_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),21;
qed by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),6,11,16,17,20;
|miz}));;

let XSB_CARRYING = Miz3_inline.prove
 (`(!x z:N word.
        word_neg x = z
        ==> !i. i + 1 < dimindex(:N)
                ==> (bit (i + 1) z <=>
                     (bit (i + 1) x <=> ~bit i x /\ ~bit i z))) /\
   (!x y z:N word.
        word_add x y = z
        ==> !i. i + 1 < dimindex(:N)
                ==> (bit (i + 1) z <=>
                     ((bit (i + 1) x <=> bit (i + 1) y) <=>
                      bit i x /\ bit i y \/
                      (bit i x \/ bit i y) /\ ~bit i z))) /\
   (!x y z:N word.
        word_sub x y = z
        ==> !i. i + 1 < dimindex(:N)
                ==> (bit (i + 1) z <=>
                     ((bit (i + 1) x <=> bit (i + 1) y) <=>
                      ~bit i x /\ bit i y \/
                      (~bit i x \/ bit i y) /\ bit i z))) /\
   (!x (z:N word) b.
        word_shladd x b = z
        ==> !i. i + 1 < dimindex(:N) ==> (bit (i + 1) z <=> bit i x)) /\
   (!a b:N word.
        a = b
        ==> !i. i + 1 < dimindex(:N) ==> (bit (i + 1) a = bit (i + 1) b))`,
  ("@binding:Library/word_automata.ml:362:4:XSB_CARRYING:0", {miz|(!(x:(N)word) (z:(N)word).
     (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
     ==> (!(i:num).
              (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                  (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                  (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                   ~(bit:num->(N)word->bool) (i:num) (z:(N)word)))) /\
(!(x:(N)word) (y:(N)word) (z:(N)word).
     (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
     (z:(N)word)
     ==> (!(i:num).
              (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                  ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                   (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                  ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                   (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                   ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                    (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                   ~(bit:num->(N)word->bool) (i:num) (z:(N)word)))) /\
(!(x:(N)word) (y:(N)word) (z:(N)word).
     (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
     (z:(N)word)
     ==> (!(i:num).
              (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                  ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                   (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                  (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                   (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                   (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                    (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                   (bit:num->(N)word->bool) (i:num) (z:(N)word)))) /\
(!(x:(N)word) (z:(N)word) (b:bool).
     (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
     (z:(N)word)
     ==> (!(i:num).
              (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                  (bit:num->(N)word->bool) (i:num) (x:(N)word))) /\
(!(a:(N)word) (b:(N)word).
     (a:(N)word) = (b:(N)word)
     ==> (!(i:num).
              (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
              ==> (bit:num->(N)word->bool) ((i:num) + 1) (a:(N)word) =
                  (bit:num->(N)word->bool) ((i:num) + 1) (b:(N)word))) [1]
proof
  !(x:(N)word) (z:(N)word).
      (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                   (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                   (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                    ~(bit:num->(N)word->bool) (i:num) (z:(N)word))) [2]
  proof
    let x z be (N)word;
    (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word)
    ==> (!(i:num).
             (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
             ==> (bit:num->(N)word->bool) ((i:num) + 1)
                 ((word_neg:(N)word->(N)word) (x:(N)word)) =
                 (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                 (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                  ~(bit:num->(N)word->bool) (i:num)
                   ((word_neg:(N)word->(N)word) (x:(N)word)))) [3]
    proof
      assume (word_neg:(N)word->(N)word) (x:(N)word) = (z:(N)word) [4];
      !(i:num).
          (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) ((i:num) + 1)
              ((word_neg:(N)word->(N)word) (x:(N)word)) =
              (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
              (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
               ~(bit:num->(N)word->bool) (i:num)
                ((word_neg:(N)word->(N)word) (x:(N)word))) [5]
      proof
        let i be num;
        (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) ((i:num) + 1)
            ((word_neg:(N)word->(N)word) (x:(N)word)) =
            (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
            (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
             ~(bit:num->(N)word->bool) (i:num)
              ((word_neg:(N)word->(N)word) (x:(N)word))) [6]
        proof
          assume (i:num) + 1 < (dimindex:(N->bool)->num) (:N) [7];
          ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
           (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
           ((i:num) + 1 = 0 \/
            ~(bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) /\
            ~(bit:num->(N)word->bool) (((i:num) + 1) - 1)
             ((word_neg:(N)word->(N)word) (x:(N)word)))) =
          (bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
          (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
           ~(bit:num->(N)word->bool) (i:num)
            ((word_neg:(N)word->(N)word) (x:(N)word))) [8] by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [ADD_SUB; ARITH_RULE (parse_term "~(i + 1 = 0) /\\ 1 <= i + 1")]),4,7;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),4,7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (SUBST1_TAC (SYM th)))),3;
  !(x:(N)word) (y:(N)word) (z:(N)word).
      (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                   ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                    (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                   ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                    (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                    ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                     (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                    ~(bit:num->(N)word->bool) (i:num) (z:(N)word))) [9]
  proof
    let x y z be (N)word;
    (word_add:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
    (z:(N)word)
    ==> (!(i:num).
             (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
             ==> (bit:num->(N)word->bool) ((i:num) + 1)
                 ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
                 (y:(N)word)) =
                 ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                  (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                 ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                  (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                  ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                   (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                  ~(bit:num->(N)word->bool) (i:num)
                   ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
                   (y:(N)word)))) [10]
    proof
      assume (word_add:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word) =
             (z:(N)word) [11];
      !(i:num).
          (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) ((i:num) + 1)
              ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word)) =
              ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
               (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
              ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
               ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
               ~(bit:num->(N)word->bool) (i:num)
                ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
                (y:(N)word))) [12]
      proof
        let i be num;
        (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) ((i:num) + 1)
            ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
            (y:(N)word)) =
            ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
            ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
             (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
             ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
              (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
             ~(bit:num->(N)word->bool) (i:num)
              ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word))) [13]
        proof
          assume (i:num) + 1 < (dimindex:(N->bool)->num) (:N) [14];
          ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
           ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
            (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
           (~((i:num) + 1 = 0) /\
            ((bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) /\
             (bit:num->(N)word->bool) (((i:num) + 1) - 1) (y:(N)word) \/
             ((bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) \/
              (bit:num->(N)word->bool) (((i:num) + 1) - 1) (y:(N)word)) /\
             ~(bit:num->(N)word->bool) (((i:num) + 1) - 1)
              ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word))))) =
          ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
           (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
          ((bit:num->(N)word->bool) (i:num) (x:(N)word) /\
           (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
           ((bit:num->(N)word->bool) (i:num) (x:(N)word) \/
            (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
           ~(bit:num->(N)word->bool) (i:num)
            ((word_add:(N)word->(N)word->(N)word) (x:(N)word)
            (y:(N)word))) [15]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [ADD_SUB; ARITH_RULE (parse_term "~(i + 1 = 0) /\\ 1 <= i + 1")]),11,14;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),11,14,15;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),11,13;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),11,12;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (SUBST1_TAC (SYM th)))),10;
  !(x:(N)word) (y:(N)word) (z:(N)word).
      (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
      (z:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                   ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                    (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                   (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                    (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                    (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                     (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                    (bit:num->(N)word->bool) (i:num) (z:(N)word))) [16]
  proof
    let x y z be (N)word;
    (word_sub:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word) =
    (z:(N)word)
    ==> (!(i:num).
             (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
             ==> (bit:num->(N)word->bool) ((i:num) + 1)
                 ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
                 (y:(N)word)) =
                 ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
                  (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
                 (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
                  (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
                  (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                   (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
                  (bit:num->(N)word->bool) (i:num)
                  ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
                  (y:(N)word)))) [17]
    proof
      assume (word_sub:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word) =
             (z:(N)word) [18];
      !(i:num).
          (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) ((i:num) + 1)
              ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
              (y:(N)word)) =
              ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
               (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
              (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
               (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
               (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
                (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
               (bit:num->(N)word->bool) (i:num)
               ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
               (y:(N)word))) [19]
      proof
        let i be num;
        (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) ((i:num) + 1)
            ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
            (y:(N)word)) =
            ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
             (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
            (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
             (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
             (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
              (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
             (bit:num->(N)word->bool) (i:num)
             ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word))) [20]
        proof
          assume (i:num) + 1 < (dimindex:(N->bool)->num) (:N) [21];
          ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
           ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
            (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
           (~((i:num) + 1 = 0) /\
            (~(bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) /\
             (bit:num->(N)word->bool) (((i:num) + 1) - 1) (y:(N)word) \/
             (~(bit:num->(N)word->bool) (((i:num) + 1) - 1) (x:(N)word) \/
              (bit:num->(N)word->bool) (((i:num) + 1) - 1) (y:(N)word)) /\
             (bit:num->(N)word->bool) (((i:num) + 1) - 1)
             ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
             (y:(N)word))))) =
          ((bit:num->(N)word->bool) ((i:num) + 1) (x:(N)word) =
           (bit:num->(N)word->bool) ((i:num) + 1) (y:(N)word)) =
          (~(bit:num->(N)word->bool) (i:num) (x:(N)word) /\
           (bit:num->(N)word->bool) (i:num) (y:(N)word) \/
           (~(bit:num->(N)word->bool) (i:num) (x:(N)word) \/
            (bit:num->(N)word->bool) (i:num) (y:(N)word)) /\
           (bit:num->(N)word->bool) (i:num)
           ((word_sub:(N)word->(N)word->(N)word) (x:(N)word)
           (y:(N)word))) [22]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [ADD_SUB; ARITH_RULE (parse_term "~(i + 1 = 0) /\\ 1 <= i + 1")]),18,21;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),18,21,22;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),18,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),18,19;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (SUBST1_TAC (SYM th)))),17;
  !(b:bool) (z:(N)word) (x:(N)word).
      (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
      (z:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                   (bit:num->(N)word->bool) (i:num) (x:(N)word)) [23]
  proof
    let b be bool;
    let z x be (N)word;
    (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
    (z:(N)word)
    ==> (!(i:num).
             (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
             ==> (bit:num->(N)word->bool) ((i:num) + 1)
                 ((word_shladd:(N)word->bool->(N)word) (x:(N)word)
                 (b:bool)) =
                 (bit:num->(N)word->bool) (i:num) (x:(N)word)) [24]
    proof
      assume (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
             (z:(N)word) [25];
      !(i:num).
          (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
          ==> (bit:num->(N)word->bool) ((i:num) + 1)
              ((word_shladd:(N)word->bool->(N)word) (x:(N)word)
              (b:bool)) =
              (bit:num->(N)word->bool) (i:num) (x:(N)word) [26]
      proof
        let i be num;
        (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
        ==> (bit:num->(N)word->bool) ((i:num) + 1)
            ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool)) =
            (bit:num->(N)word->bool) (i:num) (x:(N)word) [27]
        proof
          assume (i:num) + 1 < (dimindex:(N->bool)->num) (:N) [28];
          ((i:num) + 1 < (dimindex:(N->bool)->num) (:N) /\
           (bit:num->(N)word->bool) (i:num) (x:(N)word)) =
          (bit:num->(N)word->bool) (i:num) (x:(N)word) [29]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC
  [ADD_SUB; ARITH_RULE (parse_term "~(i + 1 = 0) /\\ 1 <= i + 1")]),25,28;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV
  [BIT_WORD_NEG; BIT_WORD_ADD; BIT_WORD_SUB; BIT_WORD_SHLADD]),25,28,29;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),25,27;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),25,26;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (SUBST1_TAC (SYM th)))),24;
  !(x:(N)word) (z:(N)word) (b:bool).
      (word_shladd:(N)word->bool->(N)word) (x:(N)word) (b:bool) =
      (z:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (z:(N)word) =
                   (bit:num->(N)word->bool) (i:num) (x:(N)word)) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),23;
  !(a:(N)word) (b:(N)word).
      (a:(N)word) = (b:(N)word)
      ==> (!(i:num).
               (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
               ==> (bit:num->(N)word->bool) ((i:num) + 1) (a:(N)word) =
                   (bit:num->(N)word->bool) ((i:num) + 1) (b:(N)word)) [31]
  proof
    let a b be (N)word;
    (a:(N)word) = (b:(N)word)
    ==> (!(i:num).
             (i:num) + 1 < (dimindex:(N->bool)->num) (:N)
             ==> (bit:num->(N)word->bool) ((i:num) + 1) (a:(N)word) =
                 (bit:num->(N)word->bool) ((i:num) + 1) (a:(N)word)) [32]
    proof
      assume (a:(N)word) = (b:(N)word) [33];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),33;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun th -> then_ (ASSUME_TAC th) (SUBST1_TAC (SYM th)))),32;
qed by MIZ3_HOL_BRANCHES [] 5 (REPEAT CONJ_TAC),2,9,16,30,31;
|miz}));;

let ABBREVIATE_SHR_TAC ((asl,w) as gl) =
   match sort free_in (find_terms is_shr w) with
     t::_ -> ABBREV_TAC(mk_eq(genvar(type_of t),t)) gl
   | _ -> failwith "ABBREVIATE_SHR_TAC: No word_ushr/word_ishr subterms";;

let ABBREVIATE_CARRYING_TAC ((asl,w) as gl) =
   match sort free_in (find_terms carrying w) with
     t::_ -> ABBREV_TAC(mk_eq(genvar(type_of t),t)) gl
   | _ -> failwith "ABBREVIATE_CARRYING_TAC: No carrying constructs";;

let LSB_CARRY_RULE =
  let rules = map MATCH_MP (CONJUNCTS LSB_CARRYING) in
  fun x -> tryfind (fun f -> f x) rules;;

let XSB_CARRY_RULE =
  let rules = map MATCH_MP (CONJUNCTS XSB_CARRYING) in
  fun x -> tryfind (fun f -> f x) rules;;

let BIT_PUSH_CONV =
  GEN_REWRITE_CONV TOP_DEPTH_CONV
   [BIT_WORD_OR; BIT_WORD_AND; BIT_WORD_XOR; BIT_WORD_NOT; BIT_WORD_0];;

let LSB_SIMP_CONV =
  BIT_PUSH_CONV THENC
  REWRITE_CONV[MESON[LE_1; DIMINDEX_NONZERO] `0 < dimindex(:N)`];;

let MSB_SIMP_CONV =
  BIT_PUSH_CONV THENC
  REWRITE_CONV[AND_FORALL_THM; TAUT
    `(i + 1 < n ==> p) /\ (i + 1 < n ==> q) <=> (i + 1 < n ==> p /\ q)`] THENC
  SIMP_CONV[ARITH_RULE `i + 1 < dimindex(:N) ==> i < dimindex(:N)`];;

let HORN_WORD_AUTO_TAC =
  REPEAT ABBREVIATE_CARRYING_TAC THEN
  DISCH_THEN(fun th -> if is_eq(concl th) then ASSUME_TAC th else ALL_TAC) THEN
  TRY(GEN_REWRITE_TAC I [WORD_EQ_BITS_ALT] THEN
      CONV_TAC BIT_PUSH_CONV THEN SIMP_TAC[]) THEN
  ASSUM_LIST (MP_TAC o CONV_RULE MSB_SIMP_CONV o
              end_itlist CONJ o map XSB_CARRY_RULE) THEN
  POP_ASSUM_LIST (MP_TAC o CONV_RULE LSB_SIMP_CONV o
                  end_itlist CONJ o map LSB_CARRY_RULE) THEN
  WORD_AUTO_TRANSIFY_TAC THEN REACHABLE_STATE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Turn clause into the special s = 0 ==> t = 0 Horn clause and call the     *)
(* basic Horn prover (use T ==> t = 0 or s = 0 ==> F if no neg/pos lits).    *)
(* ------------------------------------------------------------------------- *)

let CORE_WORD_AUTO_TAC =
  let true_tm = `T` and false_tm = `F`
  and DEIMP_CONV =
    (GEN_REWRITE_CONV I [TAUT `T ==> p <=> p`; TAUT `p ==> F <=> ~p`] ORELSEC
     GEN_REWRITE_CONV I [TAUT `p ==> q <=> ~p \/ q`]) THENC
    GEN_REWRITE_CONV TOP_SWEEP_CONV [DE_MORGAN_THM]
  and MERGE_CONV =
    GEN_REWRITE_CONV DEPTH_CONV [CONJ_WORD_EQ_0; DISJ_WORD_EQ_0] in
  fun ((asl,w) as gl) ->
    let ndj,pdj = partition is_neg (disjuncts w) in
    let t = mk_imp((if ndj = [] then true_tm else list_mk_conj (map rand ndj)),
                   (if pdj = [] then false_tm else list_mk_disj pdj)) in
    let th1 = TRANS (SYM(DEIMP_CONV t)) (MERGE_CONV t) in
    let th2 = TRANS (DISJ_ACI_RULE(mk_eq(w,lhand(concl th1)))) th1 in
    (CONV_TAC(K th2) THEN HORN_WORD_AUTO_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* Overall: prenormalize and split up then call the basic tactic.            *)
(* ------------------------------------------------------------------------- *)

let WORD_MUL_SHLADD = Miz3_inline.prove
 (`!x y:N word.
    word_mul (word_shladd x T) y = word_add (word_shladd (word_mul x y) F) y /\
    word_mul y (word_shladd x T) = word_add (word_shladd (word_mul y x) F) y /\
    word_mul (word_shladd x F) y = word_shladd (word_mul x y) F /\
    word_mul y (word_shladd x F) = word_shladd (word_mul y x) F`,
  ("@binding:Library/word_automata.ml:463:4:WORD_MUL_SHLADD:0", {miz|!(x:(N)word) (y:(N)word).
    (word_mul:(N)word->(N)word->(N)word)
    ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (T:bool))
    (y:(N)word) =
    (word_add:(N)word->(N)word->(N)word)
    ((word_shladd:(N)word->bool->(N)word)
     ((word_mul:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    (F:bool))
    (y:(N)word) /\
    (word_mul:(N)word->(N)word->(N)word) (y:(N)word)
    ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (T:bool)) =
    (word_add:(N)word->(N)word->(N)word)
    ((word_shladd:(N)word->bool->(N)word)
     ((word_mul:(N)word->(N)word->(N)word) (y:(N)word) (x:(N)word))
    (F:bool))
    (y:(N)word) /\
    (word_mul:(N)word->(N)word->(N)word)
    ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (F:bool))
    (y:(N)word) =
    (word_shladd:(N)word->bool->(N)word)
    ((word_mul:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
    (F:bool) /\
    (word_mul:(N)word->(N)word->(N)word) (y:(N)word)
    ((word_shladd:(N)word->bool->(N)word) (x:(N)word) (F:bool)) =
    (word_shladd:(N)word->bool->(N)word)
    ((word_mul:(N)word->(N)word->(N)word) (y:(N)word) (x:(N)word))
    (F:bool) [1]
proof
  !(x:(N)word) (y:(N)word).
      (word_mul:(N)word->(N)word->(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 1))
      (y:(N)word) =
      (word_add:(N)word->(N)word->(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word)
        ((word_mul:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
       1)
      ((word:num->(N)word) 0))
      (y:(N)word) /\
      (word_mul:(N)word->(N)word->(N)word) (y:(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 1)) =
      (word_add:(N)word->(N)word->(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word)
        ((word_mul:(N)word->(N)word->(N)word) (y:(N)word) (x:(N)word))
       1)
      ((word:num->(N)word) 0))
      (y:(N)word) /\
      (word_mul:(N)word->(N)word->(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 0))
      (y:(N)word) =
      (word_add:(N)word->(N)word->(N)word)
      ((word_shl:(N)word->num->(N)word)
       ((word_mul:(N)word->(N)word->(N)word) (x:(N)word) (y:(N)word))
      1)
      ((word:num->(N)word) 0) /\
      (word_mul:(N)word->(N)word->(N)word) (y:(N)word)
      ((word_add:(N)word->(N)word->(N)word)
       ((word_shl:(N)word->num->(N)word) (x:(N)word) 1)
      ((word:num->(N)word) 0)) =
      (word_add:(N)word->(N)word->(N)word)
      ((word_shl:(N)word->num->(N)word)
       ((word_mul:(N)word->(N)word->(N)word) (y:(N)word) (x:(N)word))
      1)
      ((word:num->(N)word) 0) [2] by CONV_TAC WORD_RULE;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WORD_SHLADD; BITVAL_CLAUSES]),2;
|miz}));;

let CHARACTERIZE_INT_MIN_TAC =
  let is_intmin tm = match tm with
    Const("word_INT_MIN",_) -> true
  | _ -> false
  and n_ty = `:N` in
  fun (asl,w) ->
    let tms = find_terms is_intmin w in
    MAP_EVERY (fun tm ->
      let ty = hd(snd(dest_type(type_of tm))) in
      MP_TAC(INST_TYPE[ty,n_ty] DEFINE_WORD_INT_MIN) THEN
      SPEC_TAC(tm,genvar(type_of tm)) THEN GEN_TAC) tms (asl,w);;

let PURE_WORD_AUTO_TAC =
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[word_ile; word_ilt; word_ige; word_igt; irelational2;
              word_ule; word_ult; word_ige; word_ugt; relational2;
              INT_GT; INT_GE; GSYM INT_NOT_LT; GT; GE; GSYM NOT_LT;
              VAL_LT_ELIM_THM; IVAL_LT_ELIM_THM; IVAL_LT_0_ELIM_THM] THEN
  GEN_REWRITE_TAC TOP_DEPTH_CONV [WORD_NUMERAL_SHLADD] THEN
  GEN_REWRITE_TAC TOP_DEPTH_CONV [WORD_MUL_SHLADD; WORD_MUL_0] THEN
  CONV_TAC NNFC_CONV THEN CONV_TAC PRENEX_CONV THEN REPEAT GEN_TAC THEN
  CONV_TAC(DEPTH_CONV EXPAND_SHIFT_CONV) THEN
  REPEAT ABBREVIATE_SHR_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [WORD_USHR_SHLADD; WORD_ISHR_SHLADD])) THEN
  CHARACTERIZE_INT_MIN_TAC THEN
  CONV_TAC NNFC_CONV THEN
  CONV_TAC CNF_CONV THEN REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC DEPTH_CONV [GSYM WORD_SHLADD_0] THEN
  GEN_REWRITE_TAC ONCE_DEPTH_CONV [GSYM WORD_XOR_EQ_0] THEN
  GEN_REWRITE_TAC DEPTH_CONV [WORD_XOR_0; WORD_AND_0; WORD_OR_0] THEN
  CORE_WORD_AUTO_TAC;;

let PURE_WORD_AUTO_RULE tm = prove(tm,PURE_WORD_AUTO_TAC);;

(* ------------------------------------------------------------------------- *)
(* Version with an initial sanity check on specific size 4 when there        *)
(* is a single type variable, and defaulting to trying bit-blasting first    *)
(* for the case of no type variables.                                        *)
(* ------------------------------------------------------------------------- *)

let (WORD_AUTO_TAC:tactic) =
  let nty = `:4` in
  fun (asl,w as gl) ->
    match type_vars_in_term w with
      [] -> (BITBLAST_TAC ORELSE PURE_WORD_AUTO_TAC) gl
    | [n] -> let w' = inst[nty,n] w in
             if try concl(BITBLAST_RULE w') = w' with Failure _ -> false
             then (remark "Sanity check for size 4 OK"; PURE_WORD_AUTO_TAC gl)
             else failwith "WORD_AUTO_TAC: Sanity check for size 4 failed!"
    | _ -> failwith "WORD_AUTO_TAC: Multiple generic types not supported";;

let WORD_AUTO_RULE tm = prove(tm,WORD_AUTO_TAC);;

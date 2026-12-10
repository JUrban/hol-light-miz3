(* ========================================================================= *)
(* The axiom of infinity; construction of the natural numbers.               *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "compute.ml";;

(* ------------------------------------------------------------------------- *)
(* Declare a new type "ind" of individuals.                                  *)
(* ------------------------------------------------------------------------- *)

new_type ("ind",0);;

(* ------------------------------------------------------------------------- *)
(* We assert the axiom of infinity as in HOL88, but then we can forget it!   *)
(* ------------------------------------------------------------------------- *)

let ONE_ONE = new_definition
  `ONE_ONE(f:A->B) = !x1 x2. (f x1 = f x2) ==> (x1 = x2)`;;

let ONTO = new_definition
  `ONTO(f:A->B) = !y. ?x. y = f x`;;

let INFINITY_AX = new_axiom
  `?f:ind->ind. ONE_ONE f /\ ~(ONTO f)`;;

(* ------------------------------------------------------------------------- *)
(* Actually introduce constants.                                             *)
(* ------------------------------------------------------------------------- *)

let IND_SUC_0_EXISTS = Miz3_inline.prove
 (`?(f:ind->ind) z. (!x1 x2. (f x1 = f x2) = (x1 = x2)) /\ (!x. ~(f x = z))`,
  ("@binding:nums.ml:35:4:IND_SUC_0_EXISTS:0", {miz|(((?) :((ind->ind)->bool)->bool)
 (\(f :ind->ind).
  (((?) :(ind->bool)->bool)
   (\(z :ind).
    ((((/\) :bool->bool->bool)
      (((!) :(ind->bool)->bool)
       (\(x1 :ind).
        (((!) :(ind->bool)->bool)
         (\(x2 :ind).
          ((((=) :bool->bool->bool)
            ((((=) :ind->ind->bool) ((f :ind->ind) (x1 :ind)))
             ((f :ind->ind) (x2 :ind))))
           ((((=) :ind->ind->bool) (x1 :ind)) (x2 :ind))))))))
     (((!) :(ind->bool)->bool)
      (\(x :ind).
       (((~) :bool->bool)
        ((((=) :ind->ind->bool) ((f :ind->ind) (x :ind))) (z :ind))))))))))
proof
  now [sufficient]
    let f be ind->ind;
    assume ONE_ONE f /\ ~ONTO f [hyp];
    thus (((?) :((ind->ind)->bool)->bool)
     (\(f :ind->ind).
      (((?) :(ind->bool)->bool)
       (\(z :ind).
        ((((/\) :bool->bool->bool)
          (((!) :(ind->bool)->bool)
           (\(x1 :ind).
            (((!) :(ind->bool)->bool)
             (\(x2 :ind).
              ((((=) :bool->bool->bool)
                ((((=) :ind->ind->bool) ((f :ind->ind) (x1 :ind)))
                 ((f :ind->ind) (x2 :ind))))
               ((((=) :ind->ind->bool) (x1 :ind)) (x2 :ind))))))))
         (((!) :(ind->bool)->bool)
          (\(x :ind).
           (((~) :bool->bool)
            ((((=) :ind->ind->bool) ((f :ind->ind) (x :ind))) (z :ind))))))))))
    proof
      ONE_ONE f /\ ~ONTO f
      ==> (exists z.
               (forall x1 x2. f x1 = f x2 <=> x1 = x2) /\
               (forall x. ~(f x = z))) [sufficient3] by (REWRITE_TAC [ONE_ONE; ONTO] THEN MESON_TAC []);
      exists z.
          (forall x1 x2. f x1 = f x2 <=> x1 = x2) /\ (forall x. ~(f x = z)) [sufficient2] by MATCH_MP_TAC, sufficient3, hyp;
    qed by EXISTS_TAC (parse_term "f:ind->ind"), hyp, sufficient2;
  end;
qed by X_CHOOSE_TAC (parse_term "f:ind->ind") INFINITY_AX, sufficient;
|miz}));;

let IND_SUC_SPEC =
  let th1 = new_definition
   `IND_SUC = @f:ind->ind. ?z. (!x1 x2. (f x1 = f x2) = (x1 = x2)) /\
                                (!x. ~(f x = z))` in
  let th2 = REWRITE_RULE[GSYM th1] (SELECT_RULE IND_SUC_0_EXISTS) in
  let th3 = new_definition
   `IND_0 = @z:ind. (!x1 x2. IND_SUC x1 = IND_SUC x2 <=> x1 = x2) /\
                    (!x. ~(IND_SUC x = z))` in
  REWRITE_RULE[GSYM th3] (SELECT_RULE th2);;

let IND_SUC_INJ,IND_SUC_0 = ((Miz3_inline.theorem "@binding:nums.ml:50:4:IND_SUC_INJ:0" {miz|!(x1:ind) (x2:ind).
    ((IND_SUC:ind->ind) (x1:ind) = (IND_SUC:ind->ind) (x2:ind)) =
    (x1:ind) =
    (x2:ind) [1] by exec_tactic "ACCEPT_TAC (fst (CONJ_PAIR IND_SUC_SPEC))";
|miz}),(Miz3_inline.theorem "@binding:nums.ml:50:16:IND_SUC_0:0" {miz|!(x:ind). ~((IND_SUC:ind->ind) (x:ind) = (IND_0:ind)) [1] by exec_tactic "ACCEPT_TAC (snd (CONJ_PAIR IND_SUC_SPEC))";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Carve out the natural numbers inductively.                                *)
(* ------------------------------------------------------------------------- *)

let NUM_REP_RULES,NUM_REP_INDUCT,NUM_REP_CASES =
  new_inductive_definition
   `NUM_REP IND_0 /\
    (!i. NUM_REP i ==> NUM_REP (IND_SUC i))`;;

let num_tydef = new_basic_type_definition
  "num" ("mk_num","dest_num")
    (CONJUNCT1 NUM_REP_RULES);;

let ZERO_DEF = new_definition
 `_0 = mk_num IND_0`;;

let SUC_DEF = new_definition
 `SUC n = mk_num(IND_SUC(dest_num n))`;;

(* ------------------------------------------------------------------------- *)
(* Distinctness and injectivity of constructors.                             *)
(* ------------------------------------------------------------------------- *)

let NOT_SUC = Miz3_inline.prove
 (`!n. ~(SUC n = _0)`,
  ("@binding:nums.ml:75:4:NOT_SUC:0", {miz|forall n. ~(SUC n = _0) by (REWRITE_TAC [SUC_DEF; ZERO_DEF] THEN MESON_TAC [NUM_REP_RULES; fst num_tydef; snd num_tydef; IND_SUC_0]);
|miz}));;

let SUC_INJ = Miz3_inline.prove
 (`!m n. SUC m = SUC n <=> m = n`,
  ("@binding:nums.ml:80:4:SUC_INJ:0", {miz|!(m:num) (n:num).
    ((SUC:num->num) (m:num) = (SUC:num->num) (n:num)) =
    (m:num) =
    (n:num) [1]
proof
  let m n be num;
  (mk_num:ind->num) ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num))) =
  (mk_num:ind->num) ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num)))
  ==> (m:num) = (n:num) [2]
  proof
    assume (mk_num:ind->num)
           ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num))) =
           (mk_num:ind->num)
           ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))) [3];
    !(p:num).
        (NUM_REP:ind->bool)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (p:num))) [4]
    proof
      let p be num;
      (NUM_REP:ind->bool) ((dest_num:num->ind) (p:num)) [5]
        from REWRITE_TAC [fst num_tydef; snd num_tydef];
    qed
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (CONJUNCT2 NUM_REP_RULES)),5;
    (!(p:num).
         (dest_num:num->ind)
         ((mk_num:ind->num)
         ((IND_SUC:ind->ind) ((dest_num:num->ind) (p:num)))) =
         (IND_SUC:ind->ind) ((dest_num:num->ind) (p:num)))
    ==> (dest_num:num->ind)
        ((mk_num:ind->num)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num)))) =
        (dest_num:num->ind)
        ((mk_num:ind->num)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))))
    ==> (m:num) = (n:num) [6]
    proof
      assume !(p:num).
                 (dest_num:num->ind)
                 ((mk_num:ind->num)
                 ((IND_SUC:ind->ind) ((dest_num:num->ind) (p:num)))) =
                 (IND_SUC:ind->ind) ((dest_num:num->ind) (p:num)) [7];
      (mk_num:ind->num) ((dest_num:num->ind) (m:num)) =
      (mk_num:ind->num) ((dest_num:num->ind) (n:num))
      ==> (m:num) = (n:num) [8]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [fst num_tydef]),7;
      (dest_num:num->ind) (m:num) = (dest_num:num->ind) (n:num)
      ==> (m:num) = (n:num) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "mk_num")))),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IND_SUC_INJ]),7,9;
    (!(p:num).
         (NUM_REP:ind->bool)
         ((IND_SUC:ind->ind) ((dest_num:num->ind) (p:num))))
    ==> (dest_num:num->ind)
        ((mk_num:ind->num)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num)))) =
        (dest_num:num->ind)
        ((mk_num:ind->num)
        ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))))
    ==> (m:num) = (n:num) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [fst num_tydef; snd num_tydef]),6;
    (dest_num:num->ind)
    ((mk_num:ind->num)
    ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num)))) =
    (dest_num:num->ind)
    ((mk_num:ind->num)
    ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))))
    ==> (m:num) = (n:num) [11]
      by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN (parse_term "!p. NUM_REP (IND_SUC (dest_num p))") MP_TAC),4,10;
    (m:num) = (n:num) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (AP_TERM (parse_term "dest_num")))),3,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,12;
  (m:num) = (n:num)
  ==> (mk_num:ind->num)
      ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num))) =
      (mk_num:ind->num)
      ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num))) [13]
  proof
    assume (m:num) = (n:num) [14];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),14;
  ((mk_num:ind->num) ((IND_SUC:ind->ind) ((dest_num:num->ind) (m:num))) =
   (mk_num:ind->num) ((IND_SUC:ind->ind) ((dest_num:num->ind) (n:num)))) =
  (m:num) =
  (n:num) [15] by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_DEF]),15;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Induction.                                                                *)
(* ------------------------------------------------------------------------- *)

let num_INDUCTION = Miz3_inline.prove
 (`!P. P(_0) /\ (!n. P(n) ==> P(SUC n)) ==> !n. P n`,
  ("@binding:nums.ml:96:4:num_INDUCTION:0", {miz|!(P:num->bool).
    (P:num->bool) (_0:num) /\
    (!(n:num).
         (P:num->bool) (n:num)
         ==> (P:num->bool) ((SUC:num->num) (n:num)))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  !(P:num->bool) (n:num).
      (!(n:num).
           (P:num->bool) (n:num)
           ==> (P:num->bool) ((SUC:num->num) (n:num)))
      ==> (P:num->bool) (_0:num)
      ==> (P:num->bool) (n:num) [2]
  proof
    let P be num->bool;
    let n be num;
    assume !(n:num).
               (P:num->bool) (n:num)
               ==> (P:num->bool) ((SUC:num->num) (n:num)) [3];
    assume (P:num->bool) (_0:num) [4];
    !(i:ind).
        (P:num->bool) ((mk_num:ind->num) (i:ind))
        ==> (NUM_REP:ind->bool) (i:ind)
        ==> (NUM_REP:ind->bool) ((IND_SUC:ind->ind) (i:ind)) [5]
    proof
      let i be ind;
      assume (P:num->bool) ((mk_num:ind->num) (i:ind)) [6];
      assume (NUM_REP:ind->bool) (i:ind) [7];
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (CONJUNCT2 NUM_REP_RULES)),4,3,7,6,7;
    !(i:ind).
        (P:num->bool) ((mk_num:ind->num) (i:ind))
        ==> (NUM_REP:ind->bool) (i:ind)
        ==> (P:num->bool)
            ((mk_num:ind->num) ((IND_SUC:ind->ind) (i:ind))) [8]
    proof
      let i be ind;
      assume (P:num->bool) ((mk_num:ind->num) (i:ind)) [9];
      assume (NUM_REP:ind->bool) (i:ind) [10];
      (dest_num:num->ind) ((mk_num:ind->num) (i:ind)) = (i:ind) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (snd num_tydef)]),4,3,10,9,10;
      (i:ind) = (dest_num:num->ind) ((mk_num:ind->num) (i:ind)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC SYM_CONV),4,3,10,9,11;
      (mk_num:ind->num) ((IND_SUC:ind->ind) (i:ind)) =
      (mk_num:ind->num)
      ((IND_SUC:ind->ind)
      ((dest_num:num->ind) ((mk_num:ind->num) (i:ind)))) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT AP_TERM_TAC),4,3,10,9,12;
      (mk_num:ind->num) ((IND_SUC:ind->ind) (i:ind)) =
      (SUC:num->num) ((mk_num:ind->num) (i:ind)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUC_DEF]),4,3,10,9,13;
      (P:num->bool) ((SUC:num->num) ((mk_num:ind->num) (i:ind))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,10,9,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "mk_num(IND_SUC i) = SUC(mk_num i)") SUBST1_TAC),4,3,10,9,14,15;
    !(i:ind).
        (NUM_REP:ind->bool) (i:ind) /\
        (P:num->bool) ((mk_num:ind->num) (i:ind))
        ==> (NUM_REP:ind->bool) ((IND_SUC:ind->ind) (i:ind)) /\
            (P:num->bool)
            ((mk_num:ind->num) ((IND_SUC:ind->ind) (i:ind))) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (REPEAT STRIP_TAC),4,3,5,8;
    ((NUM_REP:ind->bool) ((dest_num:num->ind) (n:num))
     ==> (NUM_REP:ind->bool) ((dest_num:num->ind) (n:num)) /\
         (P:num->bool)
         ((mk_num:ind->num) ((dest_num:num->ind) (n:num))))
    ==> (P:num->bool) (n:num) [17]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [fst num_tydef; snd num_tydef]),4,3;
    (!(a:ind).
         (NUM_REP:ind->bool) (a:ind)
         ==> (NUM_REP:ind->bool) (a:ind) /\
             (P:num->bool) ((mk_num:ind->num) (a:ind)))
    ==> (P:num->bool) (n:num) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "dest_num n")))),4,3,17;
    ((!(i:ind).
          (NUM_REP:ind->bool) (i:ind) /\
          (P:num->bool) ((mk_num:ind->num) (i:ind))
          ==> (NUM_REP:ind->bool) ((IND_SUC:ind->ind) (i:ind)) /\
              (P:num->bool)
              ((mk_num:ind->num) ((IND_SUC:ind->ind) (i:ind))))
     ==> (!(a:ind).
              (NUM_REP:ind->bool) (a:ind)
              ==> (NUM_REP:ind->bool) (a:ind) /\
                  (P:num->bool) ((mk_num:ind->num) (a:ind))))
    ==> (P:num->bool) (n:num) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (W
  ((o) ((o) (C SUBGOAL_THEN (fun t -> REWRITE_TAC [t])) (funpow 2 lhand)) snd)),4,3,16,18;
    ((\(i:ind).
          (NUM_REP:ind->bool) (i:ind) /\
          (P:num->bool) ((mk_num:ind->num) (i:ind)))
     (IND_0:ind) /\
     (!(i:ind).
          (\(i:ind).
               (NUM_REP:ind->bool) (i:ind) /\
               (P:num->bool) ((mk_num:ind->num) (i:ind)))
          (i:ind)
          ==> (\(i:ind).
                   (NUM_REP:ind->bool) (i:ind) /\
                   (P:num->bool) ((mk_num:ind->num) (i:ind)))
              ((IND_SUC:ind->ind) (i:ind)))
     ==> (!(a:ind).
              (NUM_REP:ind->bool) (a:ind)
              ==> (\(i:ind).
                       (NUM_REP:ind->bool) (i:ind) /\
                       (P:num->bool) ((mk_num:ind->num) (i:ind)))
                  (a:ind)))
    ==> (P:num->bool) (n:num) [20]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GSYM ZERO_DEF; NUM_REP_RULES])),4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPEC (parse_term "\\i. NUM_REP i /\\ P(mk_num i):bool") NUM_REP_INDUCT)),4,3,20;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recursion.                                                                *)
(* ------------------------------------------------------------------------- *)

let num_Axiom = Miz3_inline.prove
 (`!(e:A) f. ?!fn. (fn _0 = e) /\
                   (!n. fn (SUC n) = f (fn n) n)`,
  ("@binding:nums.ml:116:4:num_Axiom:0", {miz|!(e:A) f. (existsunique fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n))
proof
  let e be A;
  let f be A->num->A;
  (exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) /\
  (forall fn x'.
       (fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) /\
       x' _0 = e /\
       (forall n. x' (SUC n) = f (x' n) n)
       ==> fn = x') [sufficient]
  proof
    thus exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)
    proof
      (exists PRG.
           (PRG _0 e /\ (forall b n. PRG n b ==> PRG (SUC n) (f b n))) /\
           (forall PRG'.
                PRG' _0 e /\ (forall b n. PRG' n b ==> PRG' (SUC n) (f b n))
                ==> (forall a0 a1. PRG a0 a1 ==> PRG' a0 a1)) /\
           (forall a0 a1.
                PRG a0 a1 <=>
                a0 = _0 /\ a1 = e \/
                (exists b n. a0 = SUC n /\ a1 = f b n /\ PRG n b)))
      ==> (exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) [sufficient5]
      proof
        now [sufficient6]
          let PRG be num->A->bool;
          assume PRG _0 e /\ (forall b n. PRG n b ==> PRG (SUC n) (f b n)) [hyp3];
          thus (forall PRG'.
               PRG' _0 e /\ (forall b n. PRG' n b ==> PRG' (SUC n) (f b n))
               ==> (forall a0 a1. PRG a0 a1 ==> PRG' a0 a1)) /\
          (forall a0 a1.
               PRG a0 a1 <=>
               a0 = _0 /\ a1 = e \/
               (exists b n. a0 = SUC n /\ a1 = f b n /\ PRG n b))
          ==> (exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n))
          proof
            now [sufficient7]
              assume forall PRG'.
                  PRG' _0 e /\ (forall b n. PRG' n b ==> PRG' (SUC n) (f b n))
                  ==> (forall a0 a1. PRG a0 a1 ==> PRG' a0 a1) [hyp4];
              assume forall a0 a1.
                  a0 = _0 /\ a1 = e \/
                  (exists b n. a0 = SUC n /\ a1 = f b n /\ PRG n b) <=>
                  PRG a0 a1 [hyp5];
              thus exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)
              proof
                forall n. existsunique y. PRG n y [first]
                proof
                  (existsunique y. PRG _0 y) /\
                  (forall n.
                       (existsunique y. PRG n y) ==> (existsunique y. PRG (SUC n) y)) [sufficient8]
                  proof
                    existsunique y. PRG _0 y [first2]
                    proof
                      existsunique y.
                          _0 = _0 /\ y = e \/
                          (exists b n. _0 = SUC n /\ y = f b n /\ PRG n b) [sufficient9] by REWRITE_TAC
                        [GSYM (Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0");
                        Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0";
                        SUC_INJ;
                        EXISTS_UNIQUE_REFL];
                    qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC BINDER_CONV [GSYM th]), hyp3, hyp4, hyp5, sufficient9;
                    now [second]
                      let n be num;
                      assume existsunique y. PRG n y [hyp6];
                      thus existsunique y. PRG (SUC n) y
                      proof
                        existsunique y.
                            SUC n = _0 /\ y = e \/
                            (exists b n'. SUC n = SUC n' /\ y = f b n' /\ PRG n' b) [sufficient10]
                        proof
                          existsunique y. exists b n'. n = n' /\ y = f b n' /\ PRG n' b [sufficient11]
                          proof
                            existsunique y. exists b. y = f b n /\ PRG n b [sufficient12]
                            proof
                              (existsunique y. PRG n y)
                              ==> (existsunique y. exists b. y = f b n /\ PRG n b) [sufficient13]
                              proof
                                (exists y. PRG n y) /\ (forall y x'. PRG n y /\ PRG n x' ==> y = x')
                                ==> (exists y b. y = f b n /\ PRG n b) /\
                                    (forall y x'.
                                         (exists b. y = f b n /\ PRG n b) /\
                                         (exists b. x' = f b n /\ PRG n b)
                                         ==> y = x') [sufficient14]
                                proof
                                  assume (exists y. PRG n y) /\ (forall y x'. PRG n y /\ PRG n x' ==> y = x') [given2];
                                  consider y such that PRG n y [given_fact2] by MESON_TAC, given2;
                                  forall y x'. PRG n y /\ PRG n x' ==> y = x' [given_fact3] by MESON_TAC, given2;
                                  exists y b. y = f b n /\ PRG n b [first3] by (MAP_EVERY EXISTS_TAC [parse_term "(f:A->num->A) y n"; parse_term "y:A"] THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, given_fact2, given_fact3;
                                  now [second2]
                                    let b' b y' x' be A;
                                    assume y' = f b n [hyp7];
                                    assume PRG n b [hyp8];
                                    assume x' = f b' n [hyp9];
                                    assume PRG n b' [hyp10];
                                    thus y' = x'
                                    proof
                                      b = b' [sufficient17] by (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []), hyp3, hyp4, hyp5, given_fact2, given_fact3, hyp7, hyp8, hyp9, hyp10;
                                      f b = f b' [sufficient16] by AP_TERM_TAC, sufficient17;
                                      f b n = f b' n [sufficient15] by AP_THM_TAC, hyp3, hyp4, hyp5, given_fact2, given_fact3, hyp7, hyp8, hyp9, hyp10, sufficient16;
                                    qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, given_fact2, given_fact3, hyp7, hyp8, hyp9, hyp10, sufficient15;
                                  end;
                                qed by REPEAT STRIP_TAC, hyp3, hyp4, hyp5, given_fact2, given_fact3, first3, second2;
                              qed by REWRITE_TAC [EXISTS_UNIQUE_THM], sufficient14;
                            qed by MATCH_MP_TAC, sufficient13, hyp6;
                          qed by REWRITE_TAC [UNWIND_THM1], sufficient12;
                        qed by REWRITE_TAC
                          [GSYM (Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0");
                          Miz3_import_facts.get "@binding:nums.ml:75:4:NOT_SUC:0";
                          SUC_INJ;
                          EXISTS_UNIQUE_REFL], sufficient11;
                      qed by FIRST_ASSUM (fun th -> GEN_REWRITE_TAC BINDER_CONV [GSYM th]), hyp3, hyp4, hyp5, hyp6, sufficient10;
                    end;
                  qed by REPEAT STRIP_TAC, hyp3, hyp4, hyp5, first2, second;
                qed by MATCH_MP_TAC (Miz3_import_facts.get "@binding:nums.ml:96:4:num_INDUCTION:0"), sufficient8;
                (forall n. existsunique y. PRG n y)
                ==> (exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) [second3]
                proof
                  (exists f. forall n y. PRG n y <=> f n = y)
                  ==> (exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) [sufficient18]
                  proof
                    now [sufficient19]
                      let fn be num->A;
                      assume forall n y. fn n = y <=> PRG n y [hyp11];
                      thus exists fn. fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)
                      proof
                        fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n) [sufficient20]
                        proof
                          forall n. PRG (SUC n) (f (fn n) n) [sufficient21]
                          proof
                            let n be num;
                            PRG n (fn n) [sufficient22] by (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN REFL_TAC), hyp3, hyp4, hyp5, hyp11;
                          qed by FIRST_ASSUM ((o) MATCH_MP_TAC CONJUNCT2), hyp3, hyp4, hyp5, hyp11, sufficient22;
                        qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp11, sufficient21;
                      qed by EXISTS_TAC (parse_term "fn:num->A"), hyp3, hyp4, hyp5, hyp11, sufficient20;
                    end;
                  qed by DISCH_THEN (X_CHOOSE_THEN (parse_term "fn:num->A") ((o) ASSUME_TAC GSYM)), hyp3, hyp4, hyp5, sufficient19;
                qed by REWRITE_TAC [UNIQUE_SKOLEM_ALT], sufficient18;
              qed by SUBGOAL_THEN (parse_term "!n:num. ?!y:A. PRG n y") MP_TAC, hyp3, hyp4, hyp5, first, second3;
            end;
          qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ((o) ASSUME_TAC GSYM)), hyp3, sufficient7;
        end;
      qed by DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient6;
    qed by (o) MP_TAC prove_inductive_relations_exist
      (parse_term "PRG _0 e /\\ (!b:A n:num. PRG n b ==> PRG (SUC n) (f b n))"), sufficient5;
    thus forall fn x'.
        (fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) /\
        x' _0 = e /\
        (forall n. x' (SUC n) = f (x' n) n)
        ==> fn = x'
    proof
      let fn x' be num->A;
      assume (fn _0 = e /\ (forall n. fn (SUC n) = f (fn n) n)) /\
      x' _0 = e /\
      (forall n. x' (SUC n) = f (x' n) n) [hyp];
      forall x. fn x = x' x [sufficient2]
      proof
        fn _0 = x' _0 /\ (forall x. fn x = x' x ==> fn (SUC x) = x' (SUC x)) [sufficient3]
        proof
          forall x. fn x = x' x ==> f (fn x) x = f (x' x) x [sufficient4]
          proof
            let x be num;
            assume fn x = x' x [hyp2];
          qed by ASM_REWRITE_TAC [], hyp2;
        qed by ASM_REWRITE_TAC [], hyp, sufficient4;
      qed by MATCH_MP_TAC (Miz3_import_facts.get "@binding:nums.ml:96:4:num_INDUCTION:0"), sufficient3;
    qed by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient2;
  end;
qed by ONCE_REWRITE_TAC [EXISTS_UNIQUE_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The basic numeral tag; rewrite existing instances of "_0".                *)
(* ------------------------------------------------------------------------- *)

let NUMERAL =
  let num_ty = type_of(lhand(concl ZERO_DEF)) in
  let funn_ty = mk_fun_ty num_ty num_ty in
  let numeral_tm = mk_var("NUMERAL",funn_ty) in
  let n_tm = mk_var("n",num_ty) in
  new_definition(mk_eq(mk_comb(numeral_tm,n_tm),n_tm));;

let [NOT_SUC; num_INDUCTION; num_Axiom] =
  [(Miz3_inline.theorem "@binding:nums.ml:156:5:NOT_SUC:0" {miz|!(n:num). ~((SUC:num->num) (n:num) = 0) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (let th = prove ((parse_term \"_0 = 0\"), (REWRITE_TAC [NUMERAL])) in\n   map (GEN_REWRITE_RULE DEPTH_CONV [th])\n     [Miz3_import_facts.get \"@binding:nums.ml:75:4:NOT_SUC:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:96:4:num_INDUCTION:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:116:4:num_Axiom:0\"]) 0)";
|miz});(Miz3_inline.theorem "@binding:nums.ml:156:14:num_INDUCTION:0" {miz|!(P:num->bool).
    (P:num->bool) 0 /\
    (!(n:num).
         (P:num->bool) (n:num)
         ==> (P:num->bool) ((SUC:num->num) (n:num)))
    ==> (!(n:num). (P:num->bool) (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (let th = prove ((parse_term \"_0 = 0\"), (REWRITE_TAC [NUMERAL])) in\n   map (GEN_REWRITE_RULE DEPTH_CONV [th])\n     [Miz3_import_facts.get \"@binding:nums.ml:75:4:NOT_SUC:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:96:4:num_INDUCTION:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:116:4:num_Axiom:0\"]) 1)";
|miz});(Miz3_inline.theorem "@binding:nums.ml:156:29:num_Axiom:0" {miz|!(e:A) (f:A->num->A).
    ?!(fn:num->A).
        (fn:num->A) 0 = (e:A) /\
        (!(n:num).
             (fn:num->A) ((SUC:num->num) (n:num)) =
             (f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (let th = prove ((parse_term \"_0 = 0\"), (REWRITE_TAC [NUMERAL])) in\n   map (GEN_REWRITE_RULE DEPTH_CONV [th])\n     [Miz3_import_facts.get \"@binding:nums.ml:75:4:NOT_SUC:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:96:4:num_INDUCTION:0\";\n     Miz3_import_facts.get \"@binding:nums.ml:116:4:num_Axiom:0\"]) 2)";
|miz})];;

(* ------------------------------------------------------------------------- *)
(* Induction tactic.                                                         *)
(* ------------------------------------------------------------------------- *)

let (INDUCT_TAC:tactic) =
  MATCH_MP_TAC num_INDUCTION THEN
  CONJ_TAC THENL [ALL_TAC; GEN_TAC THEN DISCH_TAC];;

let num_RECURSION =
  (Miz3_inline.theorem "@binding:nums.ml:169:4:num_RECURSION:0" {miz|!(e:A) (f:A->num->A).
    ?(fn:num->A).
        (fn:num->A) 0 = (e:A) /\
        (!(n:num).
             (fn:num->A) ((SUC:num->num) (n:num)) =
             (f:A->num->A) ((fn:num->A) (n:num)) (n:num)) [1] by exec_tactic "ACCEPT_TAC (let avs = fst (strip_forall (concl num_Axiom)) in\nGENL avs (EXISTENCE (SPECL avs num_Axiom)))";
|miz});;

(* ------------------------------------------------------------------------- *)
(* Cases theorem.                                                            *)
(* ------------------------------------------------------------------------- *)

let num_CASES = Miz3_inline.prove
 (`!m. (m = 0) \/ (?n. m = SUC n)`,
  ("@binding:nums.ml:177:4:num_CASES:0", {miz|forall m. m = 0 \/ (exists n. m = SUC n)
proof
  0 = 0 \/ (exists n. 0 = SUC n) [base] by MESON_TAC [];
  now [step]
    let m be num;
    assume m = 0 \/ (exists n. m = SUC n) [hyp];
    thus SUC m = 0 \/ (exists n. SUC m = SUC n) by MESON_TAC [], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Augmenting inductive type store.                                          *)
(* ------------------------------------------------------------------------- *)

inductive_type_store :=
 ("num",(2,num_INDUCTION,num_RECURSION))::(!inductive_type_store);;

(* ------------------------------------------------------------------------- *)
(* "Bitwise" binary representation of numerals.                              *)
(* ------------------------------------------------------------------------- *)

let BIT0_DEF =
  let funn_ty = type_of(rator(lhand(snd(dest_forall(concl NUMERAL))))) in
  let bit0_tm = mk_var("BIT0",funn_ty) in
  let def = new_definition
   (mk_eq(bit0_tm,`@fn. fn 0 = 0 /\ (!n. fn (SUC n) = SUC (SUC(fn n)))`))
  and th = BETA_RULE(ISPECL [`0`; `\m n:num. SUC(SUC m)`] num_RECURSION) in
  REWRITE_RULE[GSYM def] (SELECT_RULE th);;

let BIT1_DEF =
  let funn_ty = type_of(rator(lhand(lhand(concl BIT0_DEF)))) in
  let num_ty = snd(dest_fun_ty funn_ty) in
  let n_tm = mk_var("n",num_ty) in
  let bit1_tm = mk_var("BIT1",funn_ty) in
  new_definition(mk_eq(mk_comb(bit1_tm,n_tm),`SUC (BIT0 n)`));;

(* ------------------------------------------------------------------------- *)
(* Syntax operations on numerals.                                            *)
(* ------------------------------------------------------------------------- *)

let mk_numeral =
  let pow24 = pow2 24 and num_0 = num 0
  and zero_tm = mk_const("_0",[])
  and BIT0_tm = mk_const("BIT0",[])
  and BIT1_tm = mk_const("BIT1",[])
  and NUMERAL_tm = mk_const("NUMERAL",[]) in
  let rec stripzeros l = match l with false::t -> stripzeros t | _ -> l in
  let rec raw_list_of_num l n =
    if n =/ num_0 then stripzeros l else
    let h = Num.int_of_num(mod_num n pow24) in
    raw_list_of_num
     ((h land 8388608 <> 0)::(h land 4194304 <> 0)::(h land 2097152 <> 0)::
      (h land 1048576 <> 0)::(h land 524288 <> 0)::(h land 262144 <> 0)::
      (h land 131072 <> 0)::(h land 65536 <> 0)::(h land 32768 <> 0)::
      (h land 16384 <> 0)::(h land 8192 <> 0)::(h land 4096 <> 0)::
      (h land 2048 <> 0)::(h land 1024 <> 0)::(h land 512 <> 0)::
      (h land 256 <> 0)::(h land 128 <> 0)::(h land 64 <> 0)::
      (h land 32 <> 0)::(h land 16 <> 0)::(h land 8 <> 0)::(h land 4 <> 0)::
      (h land 2 <> 0)::(h land 1 <> 0)::l) (quo_num n pow24) in
  let rec numeral_of_list t l =
    match l with
      [] -> t
    | b::r -> numeral_of_list(mk_comb((if b then BIT1_tm else BIT0_tm),t)) r in
  let mk_raw_numeral n = numeral_of_list zero_tm (raw_list_of_num [] n) in
  fun n -> if n </ num_0 then failwith "mk_numeral: negative argument" else
           mk_comb(NUMERAL_tm,mk_raw_numeral n);;

let mk_small_numeral n = mk_numeral(num n);;

let dest_small_numeral t = Num.int_of_num(dest_numeral t);;

let is_numeral = can dest_numeral;;

(* ------------------------------------------------------------------------- *)
(* Derived principles of definition based on existence.                      *)
(*                                                                           *)
(* This is put here because we use numerals as tags to force different       *)
(* constants specified with equivalent theorems to have different underlying *)
(* definitions, ensuring that there are no provable equalities between them  *)
(* and so in some sense the constants are "underspecified" as the user might *)
(* want for some applications.                                               *)
(* ------------------------------------------------------------------------- *)

let the_specifications = ref [];;

let new_specification =
  let code c = mk_small_numeral (Char.code (c.[0])) in
  let mk_code name =
      end_itlist (curry mk_pair) (map code (explode name)) in
  let check_distinct l =
    try itlist (fun t res -> if mem t res then fail() else t::res) l []; true
    with Failure _ -> false in
  let specify name th =
    let ntm = mk_code name in
    let gv = genvar(type_of ntm) in
    let th0 = CONV_RULE(REWR_CONV SKOLEM_THM) (GEN gv th) in
    let th1 = CONV_RULE(RATOR_CONV (REWR_CONV EXISTS_THM) THENC
                        BETA_CONV) th0 in
    let l,r = dest_comb(concl th1) in
    let rn = mk_comb(r,ntm) in
    let ty = type_of rn in
    let th2 = new_definition(mk_eq(mk_var(name,ty),rn)) in
    GEN_REWRITE_RULE ONCE_DEPTH_CONV [GSYM th2]
     (SPEC ntm (CONV_RULE BETA_CONV th1)) in
  let rec specifies names th =
    match names with
      [] -> th
    | name::onames -> let th' = specify name th in
                      specifies onames th' in
  fun names th ->
    let asl,c = dest_thm th in
    if not (asl = []) then
      failwith "new_specification: Assumptions not allowed in theorem" else
    if not (frees c = []) then
      failwith ("new_specification: Free variables in predicate: " ^
        (String.concat ", " (map (fun (Var (name,_)) -> name) (frees c)))) else
    let avs = fst(strip_exists c) in
    if length names = 0 || length names > length avs then
      failwith "new_specification: Unsuitable number of constant names" else
    if not (check_distinct names) then
      failwith "new_specification: Constant names not distinct"
    else
      try let sth = snd(find (fun ((names',th'),sth') ->
                               names' = names && aconv (concl th') (concl th))
                             (!the_specifications)) in
          warn true ("Benign respecification"); sth
      with Failure _ ->
          let sth = specifies names th in
          the_specifications := ((names,th),sth)::(!the_specifications);
          sth;;
